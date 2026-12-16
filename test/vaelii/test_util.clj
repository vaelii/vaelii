;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.test-util
  "Shared test scaffolding that keeps every test **net-neutral** to KB content.

  A test must leave the KB exactly as it found it.  Two mechanisms enforce that:

    * gensym'd temporary terms — a test that asserts invents its individuals,
      predicates, types, and contexts with `tmp-ind` / `tmp-pred` / `tmp-type` /
      `tmp-ctx`, so its content is provably disjoint from any baseline ontology
      and can never collide with a real term.
    * the neutral fixtures — after each test the fixture retracts everything the
      test added (dependency-directed, so derived consequences fall away too) and
      then asserts the live sentex/justification/premise sets are back to their
      baseline.  The assertion is a genuine invariant: it fails only when retraction
      leaves residue, i.e. a real teardown gap.

  Fixture recipes:

    ;; a shared KB loaded once (starter / upper ontology), neutral per test
    (use-fixtures :once (tu/loaded tu/load-starter!))
    (use-fixtures :each (tu/neutral))

    ;; a fresh KB rebuilt per test (interface-only or upper-loaded), neutral per test
    (use-fixtures :each (tu/neutral-fresh tu/fresh))

    ;; an inline KB inside one deftest (varied baselines in one file)
    (tu/with-neutral-kb [kb tu/fresh] ...)"
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [is]]
            [clojure.walk :as walk]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.host.core-context :as core-context]
            [vaelii.host.seed :as seed]
            [vaelii.host.starter :as starter]
            [vaelii.impl.argtype-pass :as argpass]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.config :as config]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.disk.backend :as disk]
            [vaelii.impl.disk.files :as dfiles]
            [vaelii.impl.disk.index-snapshot :as index-snapshot]
            [vaelii.impl.except :as exc]
            [vaelii.impl.io.import :as io-import]
            [vaelii.impl.io.text :as text]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.overlay.mount :as mount]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.rules :as vr]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.special :as special]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.ns-counts :as ns-counts])
  (:import [java.io File]
           [java.lang.management ManagementFactory ThreadInfo]
           [java.lang.ref SoftReference]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util.concurrent ExecutionException FutureTask]))

;; ---- the switches, and the fixture that hands their defaults back -------
;;
;; Every switch below installs its implementation by ALTERING A ROOT: a replacement no
;; `binding` sees and no test undoes, which is exactly what a whole-suite sweep wants,
;; since the claim it tests is that the alternative answers identically.
;;
;; A **counted** test wants the opposite.  A budget or a cost shape is a claim about one
;; configuration, so `assert_cost_test`, `lead_side_cost_test` and `join_lead_cost_test`
;; have to measure the shipped reader whichever sweep is running.  `chain/join-matches` is
;; the sharp edge: it takes its argument lead only under the reference matcher, so a
;; counted test inheriting `VAELII_RETE=1` measures a join nobody wrote it about — which is
;; what `join_lead_cost_test` did until its fixture bound the matcher back.
;;
;; So the roots are READ here, before a single switch installs itself, and handed back by
;; `with-shipped-config`.  Read rather than restated: a default written down a second time
;; is a default that drifts, and a captured one cannot.

(def sweeps
  "The seven configurations `scripts/test-sweeps.sh` runs, as data: the environment
  variable that selects each, and the vars whose root it replaces.  `test_util_test`
  holds the spellings against `scripts/lib/suite-configs.sh`, so a sweep added to that
  table without a row here fails — and the row is where its vars are named, which is what
  puts them in `shipped-defaults` for a counted test to bind back to the shipped value.

  `VAELII_TEST_TMS` names none, and that is not an omission: the TMS is a KB **option**,
  chosen per `open-kb` rather than installed over a var, so a counted test fixes it by
  naming it in its space (`assert_cost_test`'s `cost-space`) and no binding could.
  `VAELII_ASSERTIVE_ARG_TYPES` names none either: `vaelii.impl.checks` reads it into its
  own root before this namespace loads, so `shipped-defaults` would capture the sweep's
  value.  `with-entailing` forces its shipped value."
  [{:env "VAELII_TEST_TMS"       :vars []}
   {:env "VAELII_RETE"           :vars ['vaelii.impl.chain/*matcher*]}
   {:env "VAELII_HIER"           :vars ['vaelii.impl.resolution/*hierarchical-retrieval*]}
   {:env "VAELII_PLAN"           :vars ['vaelii.impl.plan/*enabled*]}
   {:env "VAELII_ASSERTIVE_ARG_TYPES" :vars []}
   {:env "VAELII_QUERY_ENGINE"   :vars ['vaelii.core/*query-engine*
                                        'vaelii.impl.inference/*max-depth*]}
   {:env "VAELII_QUERY_STRATEGY" :vars ['vaelii.core/*query-options*]}])

(def read-path-vars
  "The switches that decide **which reader answers**, short of replacing the matcher.  No
  sweep installs one — they are here because a counted test is measured under them just
  the same, and one shared binding replaces three per-file ones that drifted.

  `*lead-side*` is the one measured to carry weight: `:scoped` leads a join from one
  predicate-scoped bucket per spec, which takes `join_lead_cost_test`'s reading from flat
  (32 at either width) to 27 against 39 — the structure that file exists to hold, inverted by
  a var it does not name.  The rest are bound back because `assert_cost_test` prices exact
  per-family budgets and each of them moves which family answers; both counted tests check
  that claim rather than asserting it here."
  ['vaelii.impl.resolution/*arg-root-retrieval*
   'vaelii.impl.resolution/*structural-index*
   'vaelii.impl.resolution/*lead-side*
   'vaelii.impl.sentex/*min-indexed-depth*])

(def check-vars
  "The switches that check the engine rather than replace a reader.  The suite turns each
  on (`install-sweeps!`), and a counted test binds it back off, since a check runs work
  the shipped engine skips: `settle/*check-skip?*` runs the pass a skipped settle left
  out, and its region reads would count."
  ['vaelii.impl.settle/*check-skip?*])

(defn- naming-var
  "The var, other than the switch `vr`, whose root is the function `f`, or nil.  First the
  var `f`'s class names (`vaelii.impl.resolution$match_pattern` names
  `#'vaelii.impl.resolution/match-pattern`), then any non-dynamic `vaelii.*` var holding
  `f` itself."
  [vr f]
  (let [owner (some-> (class f) .getName clojure.lang.Compiler/demunge symbol)
        named (when (namespace owner) (find-var owner))]
    (if (and named (not= named vr) (identical? f (var-get named)))
      named
      (first (for [n     (all-ns)
                   :when (str/starts-with? (str (ns-name n)) "vaelii.")
                   [_ x] (ns-interns n)
                   :when (and (not= x vr) (not (:dynamic (meta x))) (identical? f (var-get x)))]
               x)))))

(def shipped-defaults
  "`{var -> default}` for every var the three lists name, read before the switches below
  install themselves — so this is what the engine ships and not a transcription of it.

  A default that is a function another var defines is held as that var: `*matcher*`'s is
  `#'vaelii.impl.resolution/match-pattern`, not the function value.  An engine reload
  (`vaelii.reload-test`, the development browser) redefines the function, and a captured
  value would bind the code from before the reload — `chain/join-matches` then fails its
  `identical?` test against the reloaded `res/match-pattern` and walks the trie.
  `shipped-value` reads a default back."
  (into {} (map (fn [sym] (let [vr (requiring-resolve sym) root (var-get vr)]
                            [vr (or (when (fn? root) (naming-var vr root)) root)])))
        (concat (mapcat :vars sweeps) read-path-vars check-vars)))

(defn shipped-value
  "The shipped default of the listed switch `vr` as it stands now: the root read at load,
  or the current root of the var `shipped-defaults` holds for a function-valued one."
  [vr]
  (let [d (get shipped-defaults vr)]
    (if (var? d) (var-get d) d)))

(defn- shipped-bindings
  "`{var -> shipped-value}` for the listed switches `vars`, read at the call."
  [vars]
  (into {} (map (fn [vr] [vr (shipped-value vr)])) vars))

(defn with-shipped-config*
  "Functional core of `with-shipped-config`."
  [f]
  (with-bindings* (shipped-bindings (keys shipped-defaults)) f))

(defmacro with-shipped-config
  "Run `body` with every implementation switch bound to its shipped default, whatever the
  run inherited.  A counted test measures inside it, and prefers it to standing aside
  under the sweep: a counted test that skips does not run on the configuration somebody
  is currently changing.

  It **binds**, so a counted test whose own axis is one of these binds it within and wins:
  `(with-shipped-config (binding [res/*lead-side* :scoped] …))`."
  [& body]
  `(with-shipped-config* (fn [] ~@body)))

(defn shipped-fixture
  "A `:each` fixture binding just the named vars back to the roots the engine SHIPS,
  whatever switch the run installed — the surgical half of `with-shipped-config`, for a
  file that answers FOR one implementation and so must keep answering for it under the
  sweep that replaces it.  `plan_test` measures which order the planner chooses, a
  question `VAELII_PLAN=0` deletes rather than reorders.

  One rather than all, deliberately: `with-shipped-config` would also take the file off
  the node engine, the alternative matcher and the reference retrieval, and a file that
  stops running under six sweeps to answer for one has traded a stand-aside for a
  larger one.  Forcing the shipped value is what a file does INSTEAD of standing aside —
  the assertion count is identical under every configuration, which is what
  `config_expected_delta` reads.

  Every var must be a key of `shipped-defaults`: a var outside it binds nil, which
  installs a third reader rather than the shipped one."
  [vars]
  (doseq [vr vars]
    (when-not (contains? shipped-defaults vr)
      (throw (ex-info (str vr " is not a switch `shipped-defaults` holds — name it in "
                           "`sweeps`, `read-path-vars` or `check-vars` before forcing it")
                      {:type :unknown-shipped-switch :var vr}))))
  ;; the bindings are read per call, so a function-valued default follows a reload
  (fn [f] (with-bindings* (shipped-bindings vars) f)))

(defmacro without-entailing
  "Run `body` with the argument declarations read as **constraints only** — the opt-out
  reading (`VAELII_ASSERTIVE_ARG_TYPES=0`), whatever the root is set to.  Entailing is on
  by default (docs/argtypes.md), so this is the reading a test forces when it asserts the
  constraint-only behavior rather than the shipped one.

  `with-shipped`'s job for the one switch it cannot do: `shipped-defaults` captures each
  root at *this* namespace's load, and this root is set at `vaelii.impl.decide.argument`'s, which
  is earlier — so a capture would record the sweep's value as the shipped one.  The
  default is written out here instead, in the one place that has to state it.

  A test wants this when what it asserts is the **refusal**: with the entailment on there
  is no `:arg-type` conviction of a symbol argument to assert, because the declaration
  mints the type it demands rather than testing for it (docs/argtypes.md)."
  [& body]
  `(binding [argument/*assertive-arg-types?* false] ~@body))

(defmacro with-entailing
  "Run `body` with the argument declarations read as **entailments** — the shipped
  default reading, forced regardless of the root so a run under
  `VAELII_ASSERTIVE_ARG_TYPES=0` still measures it.  The mirror of `without-entailing`,
  for a test whose subject is the entailment itself — what it mints, or what its
  per-assert read cost is."
  [& body]
  `(binding [argument/*assertive-arg-types?* true] ~@body))

(defn write-conviction
  "Write `sentence` in `context` with `assert` and answer the argument conviction it meets,
  as a violation map with `:type`: the `:conviction` `why-not` answers for a fact stored
  and held inert (docs/argtypes.md), or the `ex-data` of a refusal.  Nil for a fact stored
  and not held.  A fact this call stored is retracted; one stored before it stays."
  ([kb sentence context] (write-conviction kb sentence context nil))
  ([kb sentence context opts]
   (let [before (v/handle-of kb sentence context)]
     (try
       (let [h (v/assert kb sentence context opts)
             c (:conviction (v/why-not kb sentence context))]
         (when (and h (nil? before)) (v/retract! kb h))
         c)
       (catch clojure.lang.ExceptionInfo e (ex-data e))))))

(defn check-or-conviction
  "`check`'s problems for `sentence` in `context`, or, when it reports none, the argument
  conviction `assert` holds the fact inert under (`write-conviction`) as a one-element
  vector.  Empty for a write `assert` stores and does not hold."
  [kb sentence context]
  (or (not-empty (v/check kb sentence context))
      (into [] (keep identity) [(write-conviction kb sentence context)])))

(defn write-type
  "Run the write thunk `f` and answer the `:type` it meets: the `:type` of the ex-info it
  throws, or of the argument conviction `assert` holds the fact it returns inert under
  (`why-not`'s `:conviction`), else nil."
  [kb f]
  (try (let [h (f)] (when (integer? h) (-> (v/why-not kb h) :conviction :type)))
       (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))

(defn refusal-data
  "The `ex-data` of the `ExceptionInfo` `f` throws, or nil when it does not throw."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn assert-refusal-data
  "`refusal-data` of `(v/assert kb sentence context)`."
  [kb sentence context]
  (refusal-data #(v/assert kb sentence context)))

(defn refusal-type
  "The `:type` of the `ExceptionInfo` `f` throws, or `default` (nil unless given) when it
  does not throw.  A test names the expected `:type` and does not use a bare `thrown?`,
  which passes for every refusal alike: a check collapsing into a naming or arity refusal
  stays green under it."
  ([f] (refusal-type f nil))
  ([f default]
   (try (f) default (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))

(defn try-violation
  "The clash kind `try-assert` refuses `sentence` in `context` with: the `:violation` of a
  `:definitional-clash`, else the refusal's `:type`.  Nil when `try-assert` stores the
  sentence; a sentence this call stored is retracted."
  [kb sentence context]
  (let [before (v/handle-of kb sentence context)]
    (try (let [h (v/try-assert kb sentence context)]
           (when (and h (nil? before)) (v/retract! kb h))
           nil)
         (catch clojure.lang.ExceptionInfo e
           (let [d (ex-data e)] (or (:violation d) (:type d)))))))

(defmacro with-shipped
  "`shipped-fixture` around one test rather than a namespace's fixture, for a file the
  sweep should keep running everywhere else.  Prefer it: a fixture forces the shipped
  value on every test in the file, and a file loses a sweep it was passing under to answer
  for one test that was not.

    (tu/with-shipped [#'plan/*enabled*] …)"
  [vars & body]
  `((shipped-fixture ~vars) (fn [] ~@body)))

(def windows?
  "Is this JVM on Windows?  For a test that execs a `#!` stub, which Windows cannot.  Pair
  it with `with-requirement`, so the skip is printed rather than passed."
  (str/starts-with? (str/lower-case (str (System/getProperty "os.name"))) "windows"))

(def bash
  "The bash a test runs a script with: the one the `lein` aliases run (`bash` in
  project.clj, handed on by the `:test` profile), else `bash`."
  (or (not-empty (System/getProperty "vaelii.test.bash")) "bash"))

(def host-bash?
  "Does `bash` see this JVM's files and environment?  Everywhere but Windows, yes.  On
  Windows it is Git's (MSYS), which does given a `/`-separated path (`posix-path`), or
  WSL's, which does not: it runs in another filesystem and receives none of this JVM's
  environment.  Asked once, of `uname`."
  (delay (or (not windows?)
             (try (boolean (re-find #"(?i)mingw|msys|cygwin"
                                    (:out (shell/sh bash "-c" "uname -s"))))
                  (catch java.io.IOException _ false)))))

(defn posix-path
  "`f`'s absolute path with `/` separators — what a script under `host-bash?` takes on
  every OS, since MSYS reads `C:/x` and would read `C:\\x` as escapes."
  ^String [f]
  (str/replace (.getAbsolutePath (io/file f)) \\ \/))

(defmacro with-requirement
  "`body` when `ready?`; otherwise one `SKIP <test>: <why>` line on stdout, so a run that
  could not assert a claim says so rather than passing with nothing asserted, and the
  test's `TESTVERDICT` line reads `skip` (`vaelii.ns-counts/skip!`).

    (tu/with-requirement asp? \"no ASP solver on this box\" …)"
  [ready? why & body]
  `(if ~ready?
     (do ~@body)
     (let [v# (first clojure.test/*testing-vars*)]
       (ns-counts/skip! v#)
       (println (str "SKIP " (some-> v# symbol) ": " ~why)))))

(defmacro with-snapshot-platform
  "`body` where a `:snapshot` index can publish; otherwise a printed SKIP.  The platform
  question is the engine's own (`index-snapshot/publishable-platform?`, the check behind
  `enabled?`), so the skip follows the refusal.  For a test that opens a `:disk-snapshot`
  KB, or one built on it — the reasoning image, the oplog's seal, the background rebuild."
  [& body]
  `(with-requirement (#'index-snapshot/publishable-platform?)
     "the :snapshot index is refused on this platform (index-snapshot/enabled?)"
     ~@body))

;; Run the *whole* suite through the incremental forward-chaining matcher
;; (`vaelii.impl.rete`) rather than the reference `chain` when `VAELII_RETE` is set.
;; A regression harness only — the default (unset) leaves the reference matcher in
;; place, so ordinary runs are untouched.  Loaded before any test, since every test
;; namespace requires this one.
;;
;; Read through `config/prop-bool` and not for presence: a switch whose every value
;; means *on* answers `VAELII_RETE=0` with the sweep the operator just turned off, and
;; an exported-but-empty variable with a sweep they never asked for.  The harness
;; switches take the same vocabulary as the engine's, so a spelling learned once works
;; everywhere.
(defn- install-rete! []
  (when (config/prop-bool "VAELII_RETE" false)
    ((requiring-resolve 'vaelii.impl.rete/enable!))))

;; And the same shape for the backward half: `VAELII_QUERY_ENGINE=inference` runs every
;; test's `prove` on the node engine (`vaelii.impl.inference`) instead of the goal-stack
;; DFS.  That is the cross-engine parity sweep — the two executors must be
;; failing-set-identical, exactly as the storage backends must be — and it is a root
;; binding rather than a fixture because it has to cover a lazily realized seq that
;; outlives whatever thread frame set it up.
(defn instrumented?
  "True under `scripts/coverage.sh`.  Cloverage's `cover` call runs on every form, so a
  budget in allocated bytes measures the instrumentation and not the code."
  []
  (some? (find-ns 'cloverage.coverage)))

(defn load-budget-ms
  "How long a test waits on an asynchronous KB load, export or block tally: 600 s, and
  1200 s under `scripts/coverage.sh`, where 203 tests of `ontology-test` and
  `order-independence-test` take 1361 s against 133 s.  A wait ends when the work does, so
  a long budget costs a passing test nothing."
  []
  (if (instrumented?) 1200000 600000))

(defn query-engine-override
  "The engine `VAELII_QUERY_ENGINE` names, or nil.  Read by tests that assert a
  DFS-specific artifact and must stand aside when the sweep is running.

  The domain is `*query-engine*`'s own three, refused rather than passed through: a
  bare `(keyword …)` turns a typo into an engine `case` falls off the end of, so the
  sweep runs the default and reports a clean pass for a configuration nothing ran."
  []
  (config/prop-enum "VAELII_QUERY_ENGINE"
                    {"dfs" :dfs "inference" :inference "hybrid" :hybrid}
                    nil
                    "dfs, inference, or hybrid"))

(defn- install-query-engine! []
  (when-let [e (query-engine-override)]
    (alter-var-root #'v/*query-engine* (constantly e))
    ;; The node engine has no default depth bound and refuses to start without one — the
    ;; depth a query needs is a property of the data, so the *caller* chooses.  For a sweep
    ;; the caller is the suite, and 8 is what the fixtures' derivations reach.  `prove`
    ;; reads it and `query` does not, so a depthless `query` answers the same here as in
    ;; every other configuration.
    (alter-var-root (requiring-resolve 'vaelii.impl.inference/*max-depth*) (constantly 8))))

;; `VAELII_QUERY_STRATEGY=breadth-first` runs the whole suite under one of the node
;; engine's tacticians (`vaelii.impl.tactics`).  Ordering is a cost decision and never a
;; semantic one, so every tactician must be failing-set-identical with every other — and
;; the suite is a far larger completeness sweep than any test written for the purpose.
;; Only meaningful beside `VAELII_QUERY_ENGINE=inference`; the DFS has one order and ignores
;; it.
(defn query-strategy-override
  "The tactician `VAELII_QUERY_STRATEGY` names, or nil.

  The domain is `tactics/tacticians` itself and not a copy of its keys, so a tactician
  added there is spellable here the same day and one removed stops being accepted
  without a second edit.  A misspelt tactician is refused for the reason a misspelt
  engine is: every one of them is complete, so the wrong name is a sweep that runs the
  default order and passes, saying nothing about the tactician it named."
  []
  (let [tacticians @(requiring-resolve 'vaelii.impl.tactics/tacticians)
        spellings  (into {} (map (juxt name identity)) (keys tacticians))]
    (config/prop-enum "VAELII_QUERY_STRATEGY" spellings nil
                      (str "one of " (str/join ", " (sort (keys spellings)))))))

(defn- install-query-strategy! []
  (when-let [s (query-strategy-override)]
    (alter-var-root #'v/*query-options* (constantly s))))

;; The set-algebra retrieval (`res/matches-hierarchical`) is the default; set
;; `VAELII_HIER=0` to route every context-scoped match through the reference nested
;; fan-out instead, so the whole suite can be run against the fallback path.  Spelled
;; positively, so the value says what it selects: a switch whose name carries the
;; negation reads `=0` as *on*, which is the one thing a reader must not have to work
;; out at a glance.
(defn- install-hier! []
  (when-not (config/prop-bool "VAELII_HIER" true)
    (alter-var-root (requiring-resolve 'vaelii.impl.resolution/*hierarchical-retrieval*)
                    (constantly false))))

;; `VAELII_PLAN=0` runs a conjunction's generators in the order they were written — the
;; cost ranking off, the readiness discipline still on — which is the ranking's own claim
;; put to the whole suite: ranking is a cost decision and must never change the answer
;; *set* (`vaelii.impl.plan/*enabled*`).  `plan_test` makes that claim over every
;; permutation of one conjunction; this makes it over every conjunction the suite runs,
;; the same shape `VAELII_HIER` takes for retrieval.  docs/inference.md, "Tests that force
;; the ranking", names the tests that force it back on.
;;
;; Spelled positively for `VAELII_HIER`'s reason — the value says what it selects.
(defn- install-plan! []
  (when-not (config/prop-bool "VAELII_PLAN" true)
    (alter-var-root (requiring-resolve 'vaelii.impl.plan/*enabled*) (constantly false))))

(defn- install-skip-check!
  "Check every settle that skips its pass: the pass runs anyway, and a pass that owed
  anything throws (`vaelii.impl.settle/*check-skip?*`).  Not a sweep: no variable selects
  it, and the claim it holds is the skip's condition, under every sweep."
  []
  (alter-var-root (requiring-resolve 'vaelii.impl.settle/*check-skip?*) (constantly true)))

(defn install-sweeps!
  "Install the implementation each variable of `sweeps` names over its var's root, and the
  settle's skip check (`install-skip-check!`): at this namespace's load, and after an
  engine reload, which evaluates every `def` again and so resets those roots
  (`reload-test`).  A reload with no second call leaves each later test in the JVM on the
  shipped implementation, reporting a pass for the sweep."
  []
  (install-rete!)
  (install-query-engine!)
  (install-query-strategy!)
  (install-hier!)
  (install-plan!)
  (install-skip-check!))

(install-sweeps!)

;; ---- KBs on the scratch databases ---------------------------------------
;;
;; The suite owns a **block of two** db numbers, named by its top:
;;
;;   scratch   top     the shared db nearly every test runs on
;;   isolated  top-1   for a test that rebuilds a KB in a loop and so would
;;                     clear the scratch db out from under a `:once` fixture
;;
;; The number keys the store: the in-memory backend keys its process-global
;; registry by db number (so a KB rebuilt over the same number sees the same
;; records — the restart the recovery tests rely on), and the disk backend derives
;; its directory from it.  `VAELII_TEST_SPACE` moves the block, so two disk runs
;; can use distinct directories at once.

(def ^:private block-top
  ;; A blank value is unset, as for every switch (`vaelii.impl.config`), so the shell's
  ;; `VAR= cmd` runs on the default block.
  (if-let [s (some-> (System/getenv "VAELII_TEST_SPACE") str/trim not-empty)]
    (let [n (try (Long/parseLong s)
                 (catch NumberFormatException _
                   (throw (ex-info (str "VAELII_TEST_SPACE must be a space number, got " (pr-str s))
                                   {:value s}))))]
      ;; the block is [n-1, n], and 0 is the default KB's db number
      (when-not (<= 5 n 15)
        (throw (ex-info (str "VAELII_TEST_SPACE must be between 5 and 15 — it names the top of a "
                             "two-database block, and the block must clear db number 0 "
                             "(the default KB).  Got " n ".")
                        {:value n})))
      n)
    15))

;; The storage the whole suite runs on.  `:memory` (default) keeps everything in RAM
;; with no external dependency; `VAELII_TEST_BACKEND=disk-log` runs every test against the
;; on-disk stores (the durability parity run).  Either way the db number names a shared
;; store, so the block/isolated split and `fresh`'s clear behave identically.
;;
;; The value is a `:backend` name, `<records>-<index>` (`disk-memory`, `memory-columnar`)
;; — every legal record×index pair has one, so the env var needs no second spelling.
;; `scripts/test-backends.sh` runs every one of them.
;;
;; `overlay` is the odd one: it names a *decorator* rather than a store, so the opts it
;; expands to are built per KB by `slot-opts` below.
(def ^:dynamic *storage*
  "The storage the suite's KBs open on, as `{:backend …}` — `VAELII_TEST_BACKEND`, read
  here and nowhere else.  Dynamic so a test of the harness can build the overlay arm's KB
  in any run."
  (if-let [b (some-> (System/getenv "VAELII_TEST_BACKEND") str/trim str/lower-case not-empty)]
    {:backend (keyword b)}
    {:backend :memory}))

;; The truth-maintenance representation the whole suite runs on — `:dense` (default, the
;; engine default since the corpus-scale memory win) or `VAELII_TEST_TMS=reference` for
;; the persistent-map baseline.  The same parity run as the storage backend:
;; `jtms_dense_oracle_test` proves the two agree op-by-op, and running the suite through
;; the reference one proves the *engine* agrees on the baseline the default replaced.
(def ^:private tms-kind
  (if-let [t (some-> (System/getenv "VAELII_TEST_TMS") str/trim str/lower-case not-empty)]
    (keyword t)
    :dense))

;; :recover? false — a test KB is built over databases the *previous* test run may
;; have left populated, and `fresh` clears right after construction, so the
;; unrecovered-store warning would be noise on nearly every build.

(defn- overlay-base-space
  "The base the overlay arm's fork on slot `s` mounts: an in-RAM space beside the suite's
  block that the suite never writes, so a fork over it answers what a plain backend
  answers.  Each slot mounts its own base, as each slot opens its own store on a plain
  backend.  A fork mints its handles from its base's counter (docs/overlay.md), so two
  slots over one base give the same writes different handles."
  [s]
  {:backend :memory :space [::base s]})

(def ^:private fork-spaces
  "`{slot own-space}`: under the overlay arm, the `:space` of the fork each slot's store is
  now, so `test-kb` reopens the fork the last `fresh` on that slot opened."
  (atom {}))

(defn- overlay? [] (= :overlay (:backend *storage*)))

(defonce ^:private fork-seq (atom 0))

(defn- fork-space
  "A fresh own space for an overlay-arm fork.  The suite's own spelling rather than
  `mem/engine-space`: `close!` drops an engine space, and a test closing its KB must not
  drop the slot's store."
  []
  [::fork (swap! fork-seq inc)])

(defn- drop-fork-space!
  "Forget every RAM store a fork's own half held under `own`: its records, its index and
  its bookkeeping (`mount/meta-kv`)."
  [own]
  (mem/drop-record-space! own)
  (mem/drop-index-space! own)
  (mem/drop-index-space! (mount/meta-space own)))

(defn- slot-opts
  "The KB opts for the store slot `s` holds now.  Under the overlay arm that store is a
  fork over the slot's `overlay-base-space` whose own half is the slot's current fork
  space, taken on the first call; on every other storage it is space `s`."
  [s]
  ;; `:reasoners :stored`: a test that registered a reasoner left it recorded in the slot's
  ;; store, and `fresh` forgets it after the open (`forget-reasoners!`)
  (let [common {:recover? false :tms tms-kind :reasoners :stored}]
    (if (overlay?)
      (let [own (or (@fork-spaces s)
                    ((swap! fork-spaces update s #(or % (fork-space))) s))]
        (merge common {:backend :overlay
                       :base    (overlay-base-space s)
                       :overlay {:backend :memory :space own}}))
      (merge {:space s} common *storage*))))

(defn- plumbing-row?
  "Is `form`, under any strength wrapper, a `natFormula` row: the record of what a reified
  constant denotes, which the mint writes and no author does?"
  [form]
  (let [f (loop [f form]
            (if (and (seq? f) (symbol? (first f)) (= "set" (namespace (first f))))
              (recur (second f))
              f))]
    (and (seq? f) (= 'natFormula (first f)))))

(defn premise-wff-problems
  "The premises of `kb` that `v/check` refuses under the constraint-only reading of
  argument declarations, as `{:context c :form f :problems [problem …]}` in premise order.
  Each premise is read as a KB file writes it (`text/premise-entries`), with every reified
  constant expanded to the application it denotes.  The `natFormula` rows are skipped.
  That reading convicts an argument for a type the taxonomy separates from the declared
  one, or for a stored `(not (T x))`: a premise is reported when it contradicts its
  constraints.  Stores nothing and draws no entailment."
  [kb]
  (let [recs (:records kb)]
    (binding [argument/*assertive-arg-types?* false]
      (into [] (keep (fn [{:keys [context form]}]
                       (when-not (plumbing-row? form)
                         (let [form (nat/expand-expression kb form)]
                           (when-let [ps (seq (v/check kb form context))]
                             {:context context :form form :problems (vec ps)})))))
            (first (text/premise-entries
                    kb (into [] (keep #(p/get-sentex recs %)) (sort (p/premise-ids recs)))))))))

(defn clear-kb!
  "Wipe the stores under a KB the fixtures hand back over and over.  `v/clear!` without
  the durability daemon's flush, plus the in-memory state a wipe must take with it: the
  refusal record is keyed by rule handle and retired when the rule departs, so nothing
  else drops the entries of rules this call just deleted, the mint rules' table
  (`kb/mint-rule-table`) holds none, and the store holds no lazy-forward rule
  (`kb/stores-engine-rule?`)."
  [kb]
  (p/clear-records! (:records kb))
  (p/clear-index!   (:index kb))
  ;; the same release `v/clear!` makes, and for its reason: a write hazard is a claim
  ;; about the records that were here, and a wipe is the one moment that knows there are
  ;; none.  `kb/write-hazards` reads emptiness without retiring anything — an importer
  ;; declares its hazard while the store is still empty — so a fixture that wipes and
  ;; hands the KB back has to say so, or the next test's own asserts are refused against
  ;; a hazard declared for records it did not write.
  (kb/note-hazards! kb {:no-belief false :no-index false})
  (some-> (reasoning/refused kb) (reset! {}))
  ;; the owed record names a position among the deleted records, as `v/clear!` drops it
  (argpass/clear-owed! kb)
  ;; the mint rules' handles: the wipe deleted every one, as `v/clear!` records
  (kb/forget-mint-rules! kb true)
  (kb/forget-engine-rules! kb true))

(defn- forget-reasoners!
  "Unregister every prover from `kb` but the defaults, and record no reasoner in its store."
  [kb]
  (reset! (:provers kb) provers/default-provers)
  (kb/record-reasoners! kb #{}))

(defn drop-space!
  "Forget every RAM store held under `space`: its records, its index on any RAM backend and
  a fork's bookkeeping.  `close!` keeps a KB's named space, which is its store, so a test
  that opens one of its own drops it when it is done or holds it for the rest of the JVM."
  [space]
  (kb/release-engine-space! space))

(defn- fresh-slot
  "An empty KB on slot `s` with `opts` merged into its opts.  Under the overlay arm the slot
  moves to a new fork space and the one it held is dropped: clearing a fork hides its base
  for the rest of the process (docs/overlay.md), and a fork that hides its base never
  takes the merge read the arm exists to run.  On every other storage the slot's space is
  cleared, and a disk store a fault stopped (`:store-unusable`) is closed and opened again,
  so the test that latched it is the only one it fails."
  [s opts]
  (if (overlay?)
    (let [old  (get @fork-spaces s)
          base (mem/memory-record-store (overlay-base-space s))]
      ;; Mounting a fork allocates one handle from its base (docs/overlay.md), so each
      ;; fork would mint from one higher than the fork before it, and two KBs built by the
      ;; same writes would hold different handles.  Clearing an empty base restarts its
      ;; counter and re-issues no handle a record holds.
      (when (and (empty? (p/sentex-ids base)) (empty? (p/justification-ids base)))
        (p/clear-records! base))
      (swap! fork-spaces assoc s (fork-space))
      (some-> old drop-fork-space!)
      (v/open-kb (merge (slot-opts s) opts)))
    (let [opts (merge (slot-opts s) opts)
          open #(doto (v/open-kb opts) (clear-kb!) (forget-reasoners!))]
      (try (open)
           (catch clojure.lang.ExceptionInfo e
             (when-not (= :store-unusable (:type (ex-data e))) (throw e))
             ;; the store's own `::store-faulted` line marks where the fault happened;
             ;; this one marks that later tests ran on a reopened store
             (trove/log! {:level :warn :id ::reopened-faulted-store
                          :msg "reopening a disk store an earlier fault stopped"
                          :data (select-keys (ex-data e) [:reason :path])})
             (doseq [d (kb/durable-dirs opts)]
               (disk/close-dir! d {:images? false}))
             (open))))))

(defn scratch-space
  "The opts of the KB on the shared scratch space as it stands now — what `test-kb`
  opens.  A function because under the overlay arm each `fresh` moves the store."
  [] (slot-opts block-top))

(defn isolated-space
  "`scratch-space` for the isolated space."
  [] (slot-opts (dec block-top)))

(def plain-memory-space
  "A plain in-RAM KB beside `*kb*`, whatever storage the run selected — for a test
  that needs a second, backend-independent KB (an export parity source, a round-trip
  target).  Its own derived space, so it shares a store with nothing: not the process
  default, and not the fork's writable half under the overlay run.  `(assoc
  (scratch-space) :backend :memory)` is not this: under the overlay run that spelling
  drags the template's `:base`/`:overlay` halves along — a contradiction `open-kb`
  refuses — and, carrying no top-level space, would land on the process default."
  {:backend :memory
   :space [::plain block-top]
   :recover? false :tms tms-kind})

(defn test-kb
  "A KB on the shared scratch space, over the store the last `fresh` left there."
  []
  (v/open-kb (scratch-space)))

(defn isolated-test-kb
  "A KB on the isolated space, for a test that rebuilds a KB in a loop: `fresh`
  clears the scratch space every call, which would wipe a KB another namespace is
  holding open through a `:once` fixture.  Such tests pass alone and fail together
  — the worst way to find out."
  []
  (v/open-kb (isolated-space)))

;; ---- the supporter-visibility audit -----------------------------------------
;;
;; `VAELII_AUDIT_SUPPORT=<dir>` makes teardown write every stored justification whose
;; conclusion's context does not see the context of one of its supporters — an antecedent,
;; or the rule a firing names as its informant.  One EDN map per line, into a file per JVM
;; (`<dir>/<pid>.edn`), so parallel shards never interleave a line.  Unset, teardown reads
;; the environment once at load and does nothing else.

(def ^:private support-audit-dir (System/getenv "VAELII_AUDIT_SUPPORT"))

(defn- unseen-supporters
  "The supporters of justification `j` whose context `j`'s conclusion's context does not
  see, as `[{:sentence :context :rule?}]`.  A sentex with no context is seen from every
  context, so it is never one of them."
  [kb j]
  (let [recs (:records kb)
        cctx (:context (p/get-sentex recs (:consequence j)))
        inf  (:informant j)]
    (when cctx
      (into []
            (keep (fn [[h rule?]]
                    (when-let [s (p/get-sentex recs h)]
                      (when (and (:context s) (not (v/sees? kb cctx (:context s))))
                        {:sentence (:sentence s) :context (:context s) :rule? rule?}))))
            (cond-> (mapv #(vector % false) (:antecedents j))
              (integer? inf) (conj [inf true]))))))

(def ^:private ^java.util.Map support-audited
  "The justification ids already audited, per live KB.  Weak on the KB, so a KB a test
  drops takes its entry with it; a KB outlives the tests it serves, so its baseline is
  read once rather than once per test."
  (java.util.Collections/synchronizedMap (java.util.WeakHashMap.)))

(defn audit-support!
  "Write every justification stored in `kb` and not yet audited for it that rests on a
  supporter its conclusion's context does not see, when `VAELII_AUDIT_SUPPORT` names a
  directory.  Called on a live KB only, before teardown retracts or clears, so the
  records and the taxonomy the visibility is read from describe one state.  Never throws:
  a failure is written as an `:audit-error` line, so the audit cannot change a test's
  outcome."
  [kb]
  (when support-audit-dir
    (let [out  (File. ^String support-audit-dir
                      (str (.pid (java.lang.ProcessHandle/current)) ".edn"))
          test (some-> clojure.test/*testing-vars* first symbol)
          recs (:records kb)
          seen (or (.get support-audited kb) #{})
          jids (remove seen (p/justification-ids recs))]
      (.put support-audited kb (into seen jids))
      (try
        (doseq [jid jids
                :let [j (p/get-justification recs jid)]
                :when j
                :let [unseen (unseen-supporters kb j)]
                :when (seq unseen)
                :let [c (p/get-sentex recs (:consequence j))]]
          (spit out
                (str (pr-str {:test       test
                              :informant  (let [inf (:informant j)]
                                            (if (integer? inf)
                                              (let [r (p/get-sentex recs inf)]
                                                (or (:sentence r)
                                                    (list 'implies (:antecedent r) (:consequent r))))
                                              inf))
                              :conclusion {:sentence (:sentence c) :context (:context c)}
                              :believed?  (boolean (v/believed? kb (:consequence j)))
                              :unseen     unseen})
                     "\n")
                :append true))
        (catch Throwable e
          (spit out (str (pr-str {:test test :audit-error (str e)}) "\n") :append true))))))

(defn empty-kb
  "A cleared KB with no interface rules or ontology, for storage and synthetic-rule tests."
  ([] (empty-kb {}))
  ([opts] (fresh-slot block-top opts)))

(def ^:private interface-rules
  (seed/read-sentences "interface-rules" "upper"))

(defn load-interface!
  "Load the shared interface rules into `kb`, without the upper ontology.  Recovers first
  when `kb` carries `:no-belief`: an overlay-arm `fresh-slot` opens its fork over a
  populated base with `:recover? false` and no `clear-kb!`, so the write would be refused
  and the base unbelieved (`the-overlay-arms-fresh-kb-reads-through-its-base`)."
  [kb]
  (when (:no-belief (v/write-hazards kb))
    (v/recover kb))
  (seed/load-sentences kb interface-rules sx/root-context))

(defn fresh
  "A fresh KB holding the shared interface rules, with `opts` (`:naming`, `:tms`, …)
  merged into its opts. Use `empty-kb` when the absence of all rules is the subject."
  ([] (fresh {}))
  ([opts] (load-interface! (empty-kb opts))))

;; ---- the starter ontology, built once and copied ------------------------

(def starter-build-space
  "The space the starter dump is built on: a plain in-RAM KB of its own, never the
  shared scratch one.  A `:once` fixture in another namespace holds a KB open on
  `scratch-space` for the length of that namespace and `fresh` wipes what it finds, so
  building here would wipe it.  Plain memory whatever storage the run selected, for
  `plain-memory-space`'s reason and because a dump is backend-portable — what is
  exported is the record store, and every backend holds the same records."
  {:backend :memory
   :space [::starter block-top]
   :recover? false :tms tms-kind})

(defn permutations
  "Every ordering of `coll`, as a lazy seq of seqs, in index order: the first element
  takes each position in turn, then the rest are permuted.  Repeated elements are
  permuted by position, so n! results.  A test whose answer depends on which sentence of an
  incoherent set a refusal lands on sweeps all of them and not a hand-picked subset, which
  would choose the answer."
  [coll]
  (if (< (count coll) 2)
    (list coll)
    (for [i (range (count coll))
          p (permutations (concat (take i coll) (drop (inc i) coll)))]
      (cons (nth coll i) p))))

(defn orders
  "Every ordering of `coll` as a vector, built by taking each element in turn and ordering
  the rest with that element's value removed.  A repeated value therefore yields fewer
  than n! results, which `permutations` does not."
  [coll]
  (if (< (count coll) 2)
    [(vec coll)]
    (for [x coll, tail (orders (remove #{x} coll))]
      (into [x] tail))))

(defn pick
  "An element of `coll` chosen by `rng`, a `java.util.Random`."
  [^java.util.Random rng coll]
  (nth coll (.nextInt rng (count coll))))

(defn shuffled
  "The answer is `coll` permuted by `rng`, as a vector; `rng` is a `java.util.Random` or a
  seed.  One seed always gives one order, which lets a randomized test replay from its seed.
  `clojure.core/shuffle` reads a global source instead."
  [rng coll]
  (let [^java.util.Random r (if (instance? java.util.Random rng) rng (java.util.Random. (long rng)))
        a (java.util.ArrayList. ^java.util.Collection (vec coll))]
    (java.util.Collections/shuffle a r)
    (vec a)))

(defn temp-dir
  "A new, empty directory under `java.io.tmpdir`, as a `File`, whose name is `(apply str
  parts)`.  `Files/createTempDirectory` creates it atomically under a name no existing
  entry has, so two test JVMs get two directories."
  ^File [& parts]
  (.toFile (Files/createTempDirectory (apply str parts) (make-array FileAttribute 0))))

(defn tmpdir
  "`temp-dir` with `prefix`, as a path string."
  ^String [prefix]
  (str (temp-dir prefix)))

(defn rm-rf!
  "Delete `dir` (a path or a `File`) and everything under it, deepest entry first."
  [dir]
  (doseq [^File f (reverse (file-seq (io/file dir)))] (.delete f)))

(defn with-tmp
  "Call `(f dir)` on a fresh temp directory path, deleting it afterwards."
  [f]
  (let [dir (tmpdir "vaelii-test-")]
    (try (f dir) (finally (rm-rf! dir)))))

(defn- build-dump
  "Build a KB on `space` with `load`, export it into a new directory named from `prefix`,
  and answer that directory's path.

  The export is the `:records+index` variant with its reasoning image, so `import!`
  restores the records, the justifications and the premise marks, replays the index
  entries and installs the image.  The entries and the image are each a cache checked
  against the records they land beside — the index rebuilt, belief recovered, when they
  do not describe them — so an import produces what `load` produces.  Replaying the index
  rather than rebuilding it takes a warm starter import from 135 ms to 94 ms, and an upper
  ontology one from 57 ms to 44 ms.

  The space is cleared first, for `fresh`'s reason: it is opened `:recover? false` over
  databases a previous run may have populated, and a write into a KB whose belief was
  never built is refused (`:type :unrecovered-kb`).  The directory is deleted on JVM exit,
  deepest entry first, since `deleteOnExit` runs its queue in reverse insertion order and
  will not remove a directory holding files.

  `load` runs on a thread of its own, so it reads every dynamic var at its root: the
  dump is built once per JVM by whichever fixture asks first, and a binding that caller
  holds (`without-entailing` around a namespace) would otherwise reach every restore."
  [prefix space load]
  (let [dir (temp-dir prefix)
        kb  (doto (v/open-kb space) (clear-kb!))
        run (FutureTask. ^Callable (fn [] (load kb)))]
    (.start (Thread. run))
    (try (.get run) (catch ExecutionException e (throw (.getCause e))))
    (v/export! kb (.getPath dir) {:variant :records+index})
    (clear-kb! kb)
    (.deleteOnExit dir)
    (run! #(.deleteOnExit ^File %) (file-seq dir))
    (.getPath dir)))

(defn- dump-per-root
  "A fn of no arguments answering the dump `build` makes, built once per JVM for each root
  value of `argument/*assertive-arg-types?*`.  `build-dump`'s thread reads that root, and a
  namespace that alters it around its fixtures (`web_jobs_test`) builds a dump the other
  reading's restores must not receive."
  [build]
  (let [dumps (atom {})]
    (fn []
      (let [k (.getRawRoot #'argument/*assertive-arg-types?*)]
        @(get (swap! dumps update k #(or % (delay (build)))) k)))))

(def ^:private thawed-streams
  "Each dump stream file `restore!` has read, by path, as a `SoftReference` to its frames.
  The reference is soft, so the collector takes back a dump's ~36 MB under heap pressure
  rather than at exit.  `dump-per-root` builds one dump per root value of
  `argument/*assertive-arg-types?*`.  No restore writes a dump's files, so every restore of
  one dump shares its frames."
  (atom {}))

(defn- thawed-once
  "The stream reader `read` with each file's frames thawed on the first read and answered
  from `thawed-streams` after it, until the collector clears them."
  [read]
  (fn [file compression]
    (let [k (str file)]
      (or (some-> ^SoftReference (get @thawed-streams k) .get)
          (let [frames (into [] (read file compression))]
            (swap! thawed-streams assoc k (SoftReference. frames))
            frames)))))

(defn- restore!
  "Import the dump at `dir` into `kb` with belief, reading each stream file's frames from
  `thawed-streams` rather than thawing it again, and return `kb`."
  [kb dir]
  (binding [io-import/*wrap-reader* thawed-once]
    (v/import! kb dir {:belief? true}))
  kb)

(def ^:private starter-dump
  "Answers an export dump of the starter ontology, built **once per JVM** for each root
  argument-type reading (`dump-per-root`) and read back by `load-starter!`.

  `starter/load-into` re-asserts all 4,900+ sentexes through the full write path, and
  that path is not linear in the ontology's size.  64% of the load is its 28 `genlCx`
  edges: each one sweeps the facts its widened ancestor set newly exposes and re-derives
  the functional equalities over them (`special/equate-under-context-edge`), which for
  one edge over the loaded starter is 145 ms and ~5,100 index queries.  Measured on this
  tree: `load-into` 2,980 ms, `export!` 181 ms, `import!` 94 ms warm.

  A dump is a copy of the KB rather than a shortcut past building one (`build-dump`).
  `starter_copy_test` asserts that — same sentences, same contexts, same truth, same
  strength, same belief."
  (dump-per-root #(build-dump "vaelii-starter-" starter-build-space starter/load-into)))

(defn load-starter!
  "Load the starter ontology into `kb` and return `kb` — `starter/load-into`'s result,
  restored from the dump `starter-dump` builds once per JVM rather than re-asserted.

  A `:once` fixture calls this:

    (use-fixtures :once (tu/loaded tu/load-starter!))

  A test *about the load path itself* — what `load-into` asserts, in what order, or what
  it refuses — calls `starter/load-into` directly and pays for it, since a restored dump
  answers a different question."
  [kb]
  (restore! kb (starter-dump)))

;; ---- the upper ontology, built once and copied --------------------------

(def core-build-space
  "The space the upper-ontology dump is built on, `starter-build-space`'s counterpart: a plain
  in-RAM KB of its own, never the shared scratch one, for the same reason — a `:once`
  fixture in another namespace holds `scratch-space` open and `fresh` wipes what it
  finds, so building here would wipe it.  Plain memory whatever storage the run selected,
  since a dump is backend-portable."
  {:backend :memory
   :space [::core block-top]
   :recover? false :tms tms-kind})

(def ^:private core-context-dump
  "Answers an export dump of the upper ontology, built **once per JVM** for each root
  argument-type reading (`dump-per-root`) and read back by `load-core!`, mirroring
  `starter-dump`.

  `core-context/load-into` re-asserts every `kb/upper/` file through the full write path,
  and the `neutral-fresh` fixtures rebuild a fresh core KB per test, so that cost is paid
  once for every such test.  A restored dump reaches the same state (`build-dump`) —
  `core_copy_test` asserts that, because belief does not depend on the order the records
  were written."
  (dump-per-root #(build-dump "vaelii-core-" core-build-space core-context/load-into)))

(defn load-core!
  "Load the upper ontology into `kb` and return `kb` — `core-context/load-into`'s
  result, restored from the dump `core-context-dump` builds once per JVM rather than
  re-asserted, as `load-starter!` does for the starter.

  A test *about the load path itself* — what `load-into` asserts, or in what order —
  calls `core-context/load-into` directly and pays for it, since a restored dump answers a
  different question."
  [kb]
  (restore! kb (core-context-dump)))

;; ---- any fixture KB, built once per key and copied ---------------------

(def ^:private keyed-dumps
  "`load-dumped!`'s dumps, one `dump-per-root` per key, each built on its own space the
  first time a fixture asks for it."
  (atom {}))

(defn load-dumped!
  "Load into `kb` the KB `build` makes of an empty one, and return `kb` — restored from a
  dump built once per JVM for `key` rather than rebuilt, as `load-core!` does for the upper
  ontology.

    (defn- channel-kb []
      (tu/load-dumped! (tu/empty-kb) ::channel-kb
                       #(doto % (core-context/load-into) (sa/load-speech-acts))))

  `key` names what `build` makes, so two fixtures building different KBs must pass two
  keys; a namespaced keyword keeps them apart.  `build` may only assert: a dump carries
  the records, the index and belief, and nothing else the KB holds.  A prover is added
  after the restore, since provers are not KB content."
  [kb key build]
  (let [space {:backend :memory :space [::dump key block-top]
               :recover? false :tms tms-kind}
        dump  (get (swap! keyed-dumps update key
                          (fn [d] (or d (dump-per-root #(build-dump "vaelii-fixture-" space build)))))
                   key)]
    (restore! kb (dump))))

(defn load-core-with!
  "Load the upper ontology and then the middle files `theories` names into `kb`, and
  return `kb` — `core-context/load-into` followed by `seed/load-context` over each
  `[context dir]` pair in order, restored through `load-dumped!`, one dump per distinct
  `theories`.

    (use-fixtures :each (tu/neutral-fresh
                         #(doto (tu/empty-kb)
                            (tu/load-core-with! '[[CxChange \"middle\"]])
                            (v/add-prover (point/point-prover)))))

  A per-test fixture asserting the upper ontology and a theory file pays the whole load
  per test; the restore costs what `load-core!`'s does, plus the theory's records.  A
  test about loading a theory file calls `seed/load-context` directly."
  [kb theories]
  (let [theories (vec theories)]
    (load-dumped! kb [::theories theories]
                  (fn [kb]
                    (core-context/load-into kb)
                    (doseq [[context dir] theories] (seed/load-context kb context dir))))))

(defn isolated-fresh
  "`empty-kb` on the isolated space: no interface rules, no ontology.  See
  `isolated-test-kb`."
  ([] (isolated-fresh {}))
  ([opts] (fresh-slot (dec block-top) opts)))

(defn engine-space-kb
  "An empty in-RAM KB on a space of its own (`mem/engine-space`), which `v/close!` drops
  from every registry: a second KB a test may close, whatever storage the run selected,
  without touching the scratch or the isolated space."
  []
  (v/open-kb {:backend :memory :space (mem/engine-space :test) :recover? false}))

(defn vars-holding
  "The vars of namespace `ns-sym` whose atom, volatile or `AtomicReference` holds a part of
  `kb` by identity, as its value or as a key, value or element one level inside it.  The
  parts are `kb`'s stores, `:unrecovered` atom and `Reasoning` value, and its taxonomy and
  candidate atoms with the values they hold."
  [ns-sym kb]
  (let [tax   (reasoning/taxonomy kb)
        cands (reasoning/nogood-candidates kb)
        parts [(:records kb) (:index kb) (:unrecovered kb) (reasoning/of kb) tax @tax cands @cands]
        part? (fn [x] (some #(identical? % x) parts))
        held  (fn [r] (condp instance? r
                        clojure.lang.IAtom @r
                        clojure.lang.Volatile @r
                        java.util.concurrent.atomic.AtomicReference
                        (.get ^java.util.concurrent.atomic.AtomicReference r)
                        ::none))]
    (into (sorted-set)
          (keep (fn [[sym v]]
                  (let [x (held @v)]
                    (when (or (part? x)
                              (and (map? x) (some (fn [[k y]] (or (part? k) (part? y))) x))
                              (and (coll? x) (not (map? x)) (some part? x)))
                      sym))))
          (ns-interns ns-sym))))

;; ---- gensym'd temporary terms (naming-invariant by construction) --------
;; predicate  bare lowercase, uncommitted in arity -> tmppred1
;; individual CapitalCamelCase                -> Tmp2
;; type       lowercase, snake_case only when the base is  -> tmpdog3 / tmp_t3
;; context    CapitalCamelCase, Cx prefix    -> CxTmp4

(defn- alnum "Letters and digits only — a generated joint carries no punctuation."
  [s] (str/replace (str s) #"[^A-Za-z0-9]" ""))

(defn- snake "Lowercase, non-alphanumerics folded to _ — the form a type must have."
  [s] (str/lower-case (str/replace (str s) #"[^A-Za-z0-9]+" "_")))

(defn- cap [s] (if (seq s) (str (str/upper-case (subs s 0 1)) (subs s 1)) s))

(defn neighbours-built
  "Neighbour sets the transitive-closure walk **built** while `f` ran — the miss half of
  `observe/note-neighbours!`, one store retrieval each.  Answers the count; `f`'s own
  value is the caller's to capture.

  The engine counts these, so a test asking whether a walk happened reads a number rather
  than redefining `res/matches-visible` to tally calls.  That interception could not tell a
  walk's probe from a `FactProver` lookup of the same predicate except by the `?rv` the
  walk's patterns happen to carry, and it fixed the arity of a function whose shape is
  none of the asking test's business."
  [f]
  (let [before (:misses (observe/neighbour-counts))]
    (f)
    (- (:misses (observe/neighbour-counts)) before)))

(defn sole-answer
  "The one binding map `answers` holds, plus the assertion that there is exactly one.

  `ask`, `query` and `prove` promise a **set** of answers and no order, so
  `(first (v/ask …))` reads whichever answer the reader happened to produce first.  That
  is a claim about the KB when the set is a singleton and a claim about the executor's
  ordering when it is not, the two are indistinguishable at the call site, and the second
  passes right up until a tactician reorders it or the fixture grows a second witness.
  `VAELII_QUERY_STRATEGY` exists to reorder exactly this, and order independence is one
  of the five properties the engine holds everywhere — so a test that quietly depends on
  an order is worth failing where it is written rather than under a sweep.

  `what` names the goal for the failure message.  The first answer comes back whatever
  the count, so a fixture that grew a second one fails on this line rather than on a
  `nil` three lines further down."
  ([answers] (sole-answer answers nil))
  ([answers what]
   (let [as (vec answers)]
     (is (= 1 (count as))
         (str "expected exactly one answer"
              (when what (str " for " (pr-str what)))
              ", got " (count as) " — `first` on this would be an assertion about the "
              "reader's order: " (pr-str as)))
     (first as))))

(defn fresh-term
  "A gensym'd temporary term of `role`, naming it after `base` so a failure reads
  `tmpdog17` / `TmpMuffet17` rather than an anonymous `tmp_t17`.  The generated name
  satisfies the naming invariant for its role by construction.

  A `:type` temp keeps the base's own spelling (a base with an underscore becomes
  snake_case, a bare lowercase word stays bare), and a `:predicate` temp is bare
  lowercase with the base's capitals folded out (`wabPremise` ⇒ `tmpwabpremise17`).  Why:
  docs/naming.md, \"Temporaries in tests\"."
  [role base]
  (case role
    :type       (let [n (snake base)]
                  (if (str/includes? n "_")
                    (gensym (str "tmp_" n "_"))
                    (gensym (str "tmp" n))))
    :predicate  (gensym (str "tmp" (str/lower-case (alnum base))))
    :individual (gensym (str "Tmp" (cap (alnum base))))
    :function   (symbol (str (gensym (str "Tmp" (cap (alnum (str/replace (str base) #"Fn$" ""))))) "Fn"))
    :context    (symbol (str "Cx" (gensym (str "Tmp" (cap (alnum (str/replace (str base) #"^Cx" "")))))))))

(defn term-role
  "The role a symbol *looks* like, by the KB's own naming invariants — so a test
  writes the term the way the ontology would, and gets a matching temporary."
  [sym]
  (let [n (name sym)]
    (cond
      (re-matches #"Cx[A-Z][A-Za-z0-9_-]*" n)        :context
      (re-matches #"[A-Z][A-Za-z0-9_-]*Fn" n)        :function
      (and (re-matches #"[A-Z][A-Za-z0-9_-]*" n)
           (not (str/starts-with? n "Cx"))
           (not (str/ends-with? n "Fn")))           :individual
      (re-matches #"[a-z][a-z0-9_]*" n)          :type        ; all-lowercase => a type
      (and (re-matches #"[a-z][a-zA-Z0-9]*" n)
           (not (str/ends-with? n "Fn")))        :predicate   ; camelCase => a predicate
      :else (throw (ex-info (str "no naming role for " sym) {:symbol sym})))))

(defmacro with-terms
  "Bind each symbol to a gensym'd temporary term, hiding the gensym plumbing.  The
  *role* is inferred from the symbol's own shape, and the generated name embeds it:

    (with-terms [dog Muffet parentOf CxStory]
      (v/assert kb (list dog Muffet) CxStory))
    ;; dog -> tmpdog17   Muffet -> TmpMuffet18
    ;; parentOf -> tmpparentof19   CxStory -> CxTmpStory20
    ;; PairFn -> TmpPair21Fn

  So the test's terms keep the spelling of the ontology it is about, while every term stays unique and
  disposable (see the net-neutrality guarantee above).  A bare base like `dog` stays
  bare (`tmpdog17`) so the temp is not committed to arity 1; see `fresh-term`."
  [syms & body]
  (assert (and (vector? syms) (every? simple-symbol? syms))
          "with-terms takes a vector of plain symbols")
  `(let [~@(mapcat (fn [s] [s `(fresh-term ~(term-role s) '~s)]) syms)]
     ~@body))

;; the anonymous forms, kept for callers that don't care about the name
(defn tmp-ind  ([] (gensym "Tmp"))            ([base] (fresh-term :individual base)))
(defn tmp-pred ([] (gensym "tmppred"))        ([base] (fresh-term :predicate  base)))
(defn tmp-type ([] (gensym "tmp_t"))          ([base] (fresh-term :type       base)))
(defn tmp-ctx  ([] (symbol (str "Cx" (gensym "Tmp"))))
  ([base] (fresh-term :context base)))

;; ---- query helpers -------------------------------------------------------

(defn first-if-singleton
  "Returns the first element if `coll` has exactly one item, otherwise nil.
  Useful when a query must return *the* match, and zero or multiple is an error."
  [coll]
  (let [s (seq coll)]
    (when (and s (nil? (next s)))
      (first s))))

(defn sentex-matching
  "Returns the unique sentex matching `sentence` in `context`, or nil.
  Nil when zero or more than one match — ambiguity is not a match."
  [kb sentence context]
  (first-if-singleton (v/sentexes-matching kb sentence context)))

(defn stored-in-clash?
  "Assert `sentence` in `context` and answer whether the entry point stored it as a member
  of a definitional clash the settle decided: its handle is a member of a standing
  `contradictions` or `conflicts` nogood, or it was stored and is not believed.  A
  refusal answers false, as does a sentence stored and believed with no clash."
  ([kb sentence context] (stored-in-clash? kb sentence context {}))
  ([kb sentence context opts]
   (let [h (try (v/assert kb sentence context opts)
                (catch clojure.lang.ExceptionInfo _ nil))]
     (boolean
      (and (integer? h)
           (or (some #(contains? (:nogood %) h)
                     (concat (v/contradictions kb) (v/conflicts kb)))
               (not (v/ask? kb sentence context))))))))

(defn defeat-vantages
  "The contexts of the placed defeats of `h` in force at `ctx` (`exc/defeats-of`), sorted
  and distinct; empty for a variable `ctx`, which names no reader."
  [kb h ctx]
  (if (sx/variable? ctx)
    []
    (into [] (distinct) (sort (keep #(:context (p/get-sentex (:records kb) %))
                                    (exc/defeats-of kb h ctx))))))

(defn why-root
  "The root node of `v/why`'s graph `w`, each `:support` entry's `:because` handles
  replaced by the nodes they name, one level down.  `(why-root kb h)` asks `v/why` first."
  ([w]
   (let [nodes (:nodes w)
         node  (get nodes (:root w))]
     (cond-> node
       (:support node) (update :support (partial mapv #(update % :because (partial mapv nodes)))))))
  ([kb h] (why-root (v/why kb h))))

(defn verdict-violations
  "Where the justification verdicts and belief disagree over the handles `hs` and the
  readers `ctxs`, as `[handle context kind]` rows.  `:withdrawal`: the verdict reader's answer
  (`exc/verdict-reader`) is not `exc/withdrawn-fn`'s.  `:verdict`: a handle IN, named
  by no defeat in force at the reader (`exc/defeats-of`), is not believed exactly when it is a premise or a justification of it reads `:supports`.
  `:why`: `v/why` at the handle's own context carries other verdicts."
  [kb hs ctxs]
  (let [tms    (reasoning/tms kb)
        reader (exc/verdict-reader kb)
        hids   (volatile! {})
        hid    (fn [c] (if-let [e (find @hids c)]
                         (val e)
                         (let [f (exc/withdrawn-fn kb c)] (vswap! hids assoc c f) f)))
        live   (filterv #(jtms/in? tms %) hs)]
    (into (vec (for [h live, c ctxs
                     :let [{:keys [unwithdrawn? verdicts]} (reader h c)
                           f        (hid c)
                           network  (not (and f (f h)))
                           removed? (seq (exc/defeats-of kb h c))
                           expected (boolean (and (not removed?)
                                                  (or (jtms/premise? tms h)
                                                      (some #{:supports} (vals verdicts)))))
                           kind     (cond (not= network unwithdrawn?)  :withdrawal
                                          (not= expected unwithdrawn?) :verdict)]
                     :when kind]
                 [h c kind]))
          ;; one `why` graph answers for every handle it reaches, so a handle an earlier
          ;; graph holds is read off it
          (for [nodes [(volatile! {})]
                h     live
                :let [c (:context (p/get-sentex (:records kb) h))
                      t (or (get @nodes h)
                            (get (vswap! nodes merge (:nodes (v/why kb h))) h))]
                :when (and (:believed? t) (not (:premise? t))
                           (not= (into {} (map (juxt :justification :verdict)) (:support t))
                                 (:verdicts (reader h c))))]
            [h c :why]))))

(defn handle-free
  "`form` with each `(sentexHandle n)` term replaced by `[sentence context]` of the sentex
  at `n`, so two KBs holding the same content compare equal whatever handles they
  allocated.  A placed nogood's sentences name their members by handle."
  [kb form]
  (walk/postwalk #(if-let [h (v/handle-id %)]
                    (let [s (p/get-sentex (:records kb) h)] [(some-> s v/sentence-of) (:context s)])
                    %)
                 form))

(defn- content-key
  "`sentence` printed with each `(sentexHandle n)` term replaced by the sentence stored at
  `n`.  Two KBs holding the same content agree on the key whatever handles they allocated."
  [kb sentence]
  (pr-str (walk/postwalk #(if-let [h (v/handle-id %)] (:sentence (p/get-sentex (:records kb) h)) %)
                         sentence)))

(defn fact-sample
  "Up to `n` distinct ground-fact bodies of `kb` (no rules), spread evenly over the stored
  facts in content order (`content-key`), so two KBs holding the same facts give the same
  sample on every backend and in every configuration.  An even spread spans more functors
  than the first `n`, which cluster by predicate.  A record the argument entailment alone
  holds up is left out: the constraint-only reading stores none, and proves its sentence
  from the rest (`starter_test/the-constraint-only-reading-proves-every-sentence-the-entailment-derives`)."
  [kb n]
  (let [mint-only? #'special/mint-only?
        all (->> (p/sentex-ids (:records kb))
                 (remove #(mint-only? kb %))
                 (keep #(p/get-sentex (:records kb) %))
                 (remove #(some? (:antecedent %)))
                 (keep sx/body)
                 (filter #(and (sequential? %) (symbol? (nm/functor %))))
                 distinct
                 (sort-by #(content-key kb %))
                 vec)
        m   (count all)]
    (if (<= m n)
      all
      (mapv #(nth all (quot (* % m) n)) (range n)))))

;; ---- threads -----------------------------------------------------------

(defn blocked-on?
  "Is some thread blocked entering `monitor`?"
  [monitor]
  (let [mx (ManagementFactory/getThreadMXBean)]
    (boolean (some (fn [^ThreadInfo info]
                     (and info
                          (= Thread$State/BLOCKED (.getThreadState info))
                          (some-> (.getLockInfo info) .getIdentityHashCode
                                  (= (System/identityHashCode monitor)))))
                   (.getThreadInfo mx (.getAllThreadIds mx))))))

(defn await-blocked-on
  "Poll until some thread is blocked entering `monitor`, for at most `timeout-ms`, and
  answer whether one is.  A test holding `monitor` reads the answer once, so its
  assertion count does not depend on how long the wait took."
  [monitor timeout-ms]
  (let [deadline (+ (System/currentTimeMillis) timeout-ms)]
    (loop []
      (cond (blocked-on? monitor)                       true
            (> (System/currentTimeMillis) deadline)     false
            :else (do (Thread/sleep 5) (recur))))))

;; ---- content snapshots + auto-teardown ----------------------------------

(defn sentex-ids    [kb] (set (p/sentex-ids    (:records kb))))
(defn justification-ids [kb] (set (p/justification-ids (:records kb))))
(defn premise-ids   [kb] (set (p/premise-ids   (:records kb))))

(defn baseline
  "The three record sets teardown is judged against: what is stored, what justifies it,
  and which of it is *asserted* rather than derived.

  The third is the one a caller would not think to snapshot, and is the reason this is a
  map rather than three reads at each call site.  A premise mark is not visible in either
  of the other two — a test that asserts a sentence the baseline already holds as a
  derived conclusion adds no sentex and no justification, and leaves the handle marked a
  premise.  It then stands on its own for every test after it, believed with nothing
  supporting it, which is exactly the poisoning the neutrality contract exists to refuse."
  [kb]
  {:sentexes       (sentex-ids kb)
   :justifications (justification-ids kb)
   :premises       (premise-ids kb)})

(defn content-count [kb]
  {:sentexes   (count (p/sentex-ids    (:records kb)))
   :justifications (count (p/justification-ids (:records kb)))})

(defn- retract-added!
  "Retract every premise, non-datum record and inert sentex the test added since `before`
  (a `snapshot`).  A forced-monotonic declaration and an inert mint rule go past `retract!`'s
  refusals (`checks/forcing-retraction-problem`, `special/mint-rule-retraction-problem`),
  since a scratch KB owes the baseline.  Dependency-directed retraction sweeps the derived
  consequences.  A justification the test added on a baseline sentex is not one of them, so
  it is dropped too (`chain/drop-justifications!`).  Loops to a fixpoint in case teardown
  order matters."
  [kb before]
  (with-redefs [checks/forcing-retraction-problem    (constantly nil)
                special/mint-rule-retraction-problem (constantly nil)]
    (loop [guard 0]
      (let [prems (premise-ids kb)
            ;; An inert sentex restored by `import!` is a TMS datum held OUT with no
            ;; strength, so it is neither a premise nor an unknown datum, and it is
            ;; retracted by the third test.
            inert (fn [h] (and (nil? (:strength (v/sentex kb h))) (not (v/believed? kb h))))
            added (filter #(and (not (contains? (:sentexes before) %))
                                (or (prems %) (not (jtms/known-datum? (reasoning/tms kb) %))
                                    (inert %)))
                          (p/sentex-ids (:records kb)))
            extra (set/difference (justification-ids kb) (:justifications before))]
        (when (and (or (seq added) (seq extra)) (< guard 50))
          (doseq [h added] (try (v/retract! kb h) (catch Throwable _)))
          (when (seq extra) (chain/drop-justifications! kb (vec extra)))
          (recur (inc guard)))))))

(defn stored-terms
  "Every symbol term the *records* mention — the term-name set's oracle, computed the
  expensive way (a walk over every stored sentex)."
  [kb]
  (into #{}
        (comp (keep #(p/get-sentex (:records kb) %))
              (mapcat (fn [sx] (conj (v/indexable-terms sx) (:context sx))))
              (filter symbol?))
        (p/sentex-ids (:records kb))))

(defn- describe-justification
  "A leaked justification as the teardown report prints it: its consequence, informant and
  antecedents, each handle shown as its sentence when the KB still holds the sentex, so
  the reader can see which inference survived the retraction."
  [kb jid]
  (let [sentence (fn [h] (if-some [sx (and (integer? h) (v/sentex kb h))]
                           (v/sentence-of sx)
                           h))
        j        (v/justification kb jid)]
    {:id          jid
     :consequence (sentence (:consequence j))
     :informant   (sentence (:informant j))
     :antecedents (mapv sentence (:antecedents j))
     :strength    (:strength j)}))

(defn assert-neutral!
  "Retract the test's additions and assert the KB is restored to the `baseline` it was
  snapshotted at — **set equality on all three, so both directions are checked**.

  A leak is the obvious failure and the one retraction causes.  A *removal* is the one
  that hides: a test that retracts a sentex the baseline held leaves the shared `:once`
  KB short for every test after it in the namespace, and a difference computed only as
  `now - before` is empty in exactly that case.  So the message names which direction
  broke, since the two are repaired at opposite ends.

  The premise set is reported on its own line because it moves for its own reasons and
  is repaired at its own end.  A premise mark on a *baseline* handle is put there by an
  `assert` of a sentence the KB already derived and taken off by a `retract!` of one it
  had asserted, and neither of those moves a record count — so this is the only check
  that sees either."
  [kb before]
  (audit-support! kb)
  (retract-added! kb before)
  (let [{before-sx :sentexes before-dd :justifications before-pm :premises} before
        now-sx  (sentex-ids kb)
        now-dd  (justification-ids kb)
        leak-sx (set/difference now-sx before-sx)
        leak-dd (set/difference now-dd before-dd)
        lost-sx (set/difference before-sx now-sx)
        lost-dd (set/difference before-dd now-dd)]
    (is (and (= before-sx now-sx) (= before-dd now-dd))
        (str "KB not restored after teardown — leaked "
             (count leak-sx) " sentex(es), " (count leak-dd) " justification(s) "
             (pr-str (mapv #(v/sentence-of (v/sentex kb %)) (take 8 leak-sx)))
             " "
             (pr-str (mapv #(describe-justification kb %) (take 8 leak-dd)))
             "; lost " (count lost-sx) " sentex(es), " (count lost-dd) " justification(s) "
             ;; a lost sentex has no record left to print, so the handles are the report
             (pr-str (vec (take 8 lost-sx)))))
    ;; Premise identity, over the handles that survived: a premise on a sentex the
    ;; retraction already swept is the leak above and not a second one, and reporting it
    ;; twice would send the reader after two bugs.
    (let [now-pm  (premise-ids kb)
          leak-pm (set/intersection (set/difference now-pm before-pm) now-sx)
          lost-pm (set/intersection (set/difference before-pm now-pm) now-sx)]
      (is (empty? (set/union leak-pm lost-pm))
          (str "premise marks not restored after teardown — " (count leak-pm)
               " baseline sentex(es) left asserted "
               (pr-str (mapv #(v/sentence-of (v/sentex kb %)) (take 8 leak-pm)))
               ", " (count lost-pm) " left derived that were asserted "
               (pr-str (mapv #(v/sentence-of (v/sentex kb %)) (take 8 lost-pm)))))))
  ;; the index's term-name set is an absolute invariant, not a delta: it must equal the
  ;; names the surviving records mention.  A term left behind by an incomplete unindex
  ;; shows up here even when the record sets balance.
  (let [stored (stored-terms kb)
        listed (set (v/terms kb))]
    (is (= stored listed)
        (str "term-name set drifted from the records — "
             (count (set/difference listed stored)) " stale, "
             (count (set/difference stored listed)) " missing: "
             (pr-str (vec (take 8 (set/union (set/difference listed stored)
                                             (set/difference stored listed))))))))
  (let [tms  (reasoning/tms kb)
        dead (into (sorted-set) (remove #(jtms/justification tms %)) (jtms/blocked tms))]
    (is (empty? dead)
        (str "the blocked set names " (count dead) " justification(s) the network does not hold "
             (pr-str (vec (take 8 dead)))))))

;; ---- fixtures -----------------------------------------------------------

(def ^:dynamic *kb*
  "The KB under test, bound by the fixtures below.  Tests reach it through
  `with-kb` / `deftest-kb` rather than touching the var, so a test namespace needs
  no `*kb*` of its own."
  nil)

(defn kb-write-type
  "`write-type` of the write thunk `f` against `*kb*`."
  [f]
  (write-type *kb* f))

(defn fwd
  "The forward rule `antes => conseq`, as a sentence `assert` takes."
  [antes conseq]
  (list 'set/forwardRule (vr/rule-sentence antes conseq)))

(defn default-rule
  "`fwd` as a defeasible rule."
  [antes conseq]
  (list 'set/defaultRule (fwd antes conseq)))

(defn except-rule
  "`(exceptWhen exception <default-rule>)` over `antes => conseq`."
  [exception antes conseq]
  (list 'exceptWhen exception (default-rule antes conseq)))

(defn holds-genl
  "Is `sub` a `genl` of `super` in `ctx`, as a boolean."
  [sub super ctx]
  (boolean (v/genl? *kb* sub super ctx)))

(defn holds-sees
  "Does context `k` see context `y`, as a boolean."
  [k y]
  (boolean (v/sees? *kb* k y)))

(defn holds-ask
  "`(v/ask? *kb* s ctx)` as a boolean."
  [s ctx]
  (boolean (v/ask? *kb* s ctx)))

(defmacro with-kb
  "Bind `sym` to the KB under test:

    (with-kb [kb] (v/assert kb …))

  **The binding vector takes the symbol and nothing else**, and an init form is refused
  at macroexpansion rather than ignored.  The form that resembles a `let` and is not one
  is `(with-kb [k (fresh)] …)`: it binds the fixture's KB, and whatever the init says it
  never runs — so a helper called twice in one test runs its second arm over everything
  the first left, and a test comparing two arrangements compares the second against the
  first instead of against the same baseline.  Nothing in the reading says so, which is
  why this refuses the spelling instead of quietly honouring half of it.

  Evaluating the init is not the fix, which matters so nobody re-derives it: a
  `fresh` **mid-test** clears the store the `:each` fixture recorded its baseline against,
  and the net-neutrality check then reports a leak for content the clear removed.  A test
  wanting a genuinely separate KB gives each arm its own gensym'd terms (`with-terms`
  inside the arm), or builds over a cleared store with `with-cleared-kb`."
  [binding & body]
  (when-not (and (vector? binding) (= 1 (count binding)))
    (throw (ex-info (str "with-kb takes a one-symbol binding vector [sym], got "
                         (pr-str binding)
                         " — an init form here would never be evaluated; give each arm its"
                         " own with-terms, or use with-cleared-kb")
                    {:type :bad-binding :binding binding})))
  `(let [~(first binding) *kb*] ~@body))

(defmacro deftest-kb
  "A `deftest` whose body has **`kb`** already bound to the KB under test — the
  fixture plumbing stays out of the test:

    (deftest-kb a-dog-is-an-animal
      (with-terms [dog Muffet]
        (v/assert kb (list dog Muffet) 'CxUniverse)))"
  [name & body]
  `(clojure.test/deftest ~name (let [~'kb *kb*] ~@body)))

(defn loaded
  "A `:once` fixture: build a fresh KB, run `load-fn` on it, bind it for the whole
  namespace, and clear at the end.  Pair with `neutral`."
  [load-fn]
  (fn [f]
    (let [kb (empty-kb)]
      (load-fn kb)
      ;; `finally`, like every sibling fixture: an Error escaping the namespace's
      ;; tests would otherwise leave the shared scratch space populated for whatever
      ;; namespace runs next
      (try (binding [*kb* kb] (f))
           (finally (clear-kb! kb))))))

(defn- reasoner-state
  "`[names recorded]`: the reasoner names `kb` holds, and the set its store records, nil
  when the store records none."
  [kb]
  (let [{held :names at :at} (:reasoners kb)]
    [(some-> held deref) (#'kb/reasoners-at at)]))

(defn- restore-reasoner-state!
  "Put back the `reasoner-state` `saved`, a store that recorded no set included."
  [kb [names recorded :as saved]]
  (when (not= saved (reasoner-state kb))
    (let [{held :names {:keys [dir space] :as at} :at} (:reasoners kb)]
      (some-> held (reset! names))
      (cond (some? recorded) (#'kb/record-reasoners-at! at recorded)
            dir              (io/delete-file (io/file (str dir) @#'dfiles/reasoners-file) true)
            at               (swap! @#'mem/space-reasoners dissoc space)))))

(defn neutral
  "An `:each` fixture guarding net-neutrality of the KB bound by a `:once` fixture.
  Snapshots content, runs the test, retracts the additions and asserts the KB is back to
  baseline.  It puts back three things no record set holds, also when the check throws:
  the qualitative join baselines (docs/qcn.md), the registered provers, and the reasoner
  names the KB holds and its store records.  A later `fork`, `copy` or reasoning-image save
  registers every recorded name again.  A listener the test left registered fails the test
  and is dropped."
  []
  (fn [f]
    (let [kb        *kb*
          before    (baseline kb)
          joined    (some-> (reasoning/qcn-joined kb) deref)
          registry  @(:provers kb)
          reasoners (reasoner-state kb)
          listening (set (map :token (v/watchers kb)))]
      (try (f)
           (finally
             (try
               (let [left (remove (comp listening :token) (v/watchers kb))]
                 (is (empty? left) (str "listener(s) left registered after the test: "
                                        (pr-str left)))
                 (run! #(v/unwatch kb (:token %)) left))
               (assert-neutral! kb before)
               (finally
                 (some-> (reasoning/qcn-joined kb) (reset! joined))
                 (reset! (:provers kb) registry)
                 (restore-reasoner-state! kb reasoners))))))))

(defn neutral-fresh
  "An `:each` fixture that builds a KB with `build-fn` (e.g. `tu/fresh`, or
  `#(doto (tu/empty-kb) (tu/load-core!))` for one needing the upper ontology), binds it, and
  guards net-neutrality per test.  A test *about* the upper load path builds with
  `#(doto (tu/empty-kb) (core-context/load-into))` instead, paying the load rather than
  restoring the dump."
  [build-fn]
  (fn [f]
    (let [kb (build-fn)]
      (binding [*kb* kb]
        (let [before (baseline kb)]
          (try (f)
               (finally (assert-neutral! kb before))))))))

(defn neutral-kb*
  "Functional core of `with-neutral-kb`."
  [build-fn body]
  (let [kb     (build-fn)
        before (baseline kb)]
    (try (body kb)
         (finally (assert-neutral! kb before)))))

(defmacro with-neutral-kb
  "For a deftest that builds its own KB inline (a namespace whose tests need
  different baselines): build with `build-fn`, bind it to `sym`, run the body, then
  retract the additions and assert net-neutrality.

    (with-neutral-kb [kb tu/fresh] (v/assert kb …))"
  [[sym build-fn] & body]
  `(neutral-kb* ~build-fn (fn [~sym] ~@body)))

(defn cleared-kb*
  "Functional core of `with-cleared-kb`."
  [build-fn body]
  (let [kb (build-fn)]
    (try (body kb)
         (finally
           (audit-support! kb)
           (clear-kb! kb)
           (is (= {:sentexes 0 :justifications 0} (content-count kb))
               "durable store not empty after clear teardown")))))

(defmacro with-cleared-kb
  "For a persistence test that intentionally mutates the durable store across a restart (a
  second KB over the same scratch dbs): build, run the body, then FLUSH and assert the
  store is empty.  Flushing is the teardown that leaves nothing behind when the durable
  store itself is the subject under test.

    (with-cleared-kb [kb starter-kb] …)"
  [[sym build-fn] & body]
  `(cleared-kb* ~build-fn (fn [~sym] ~@body)))

(defn recovered-copy*
  "`(f target)`, `target` a KB on the isolated space holding `kb`'s dump imported
  records-only (`{:belief? false}`, a store written with no belief) and recovered, so it
  holds none of `kb`'s in-memory state.  The recover runs in place, or, with `reopen?`, as
  the `:recover? :auto` open of a second KB over the store once the first is closed.  The
  open rebuilds a derived index before it recovers, which `recover` alone does not do.
  The isolated space is cleared after `f`."
  [kb reopen? f]
  (let [dir (temp-dir "vaelii-recovered-")]
    (try
      (.delete dir)
      (v/export! kb (.getPath dir) {:compression :none})
      (cleared-kb* (fn []
                     (let [k (isolated-fresh)]
                       (v/import! k (.getPath dir) {:belief? false})
                       (if reopen?
                         (do (v/close! k) (v/open-kb (assoc (isolated-space) :recover? :auto)))
                         k)))
                   (fn [target]
                     (when-not reopen? (v/recover target))
                     (f target)))
      (finally (run! #(.delete ^File %) (reverse (file-seq dir)))))))

(defn contradictions-naming
  "The believed `(contradicts …)` sentences that name one of `handles` as a member."
  [kb handles]
  (let [named (set (map #(list 'sentexHandle %) handles))]
    (into #{} (comp (filter #(v/believed? kb (:id %)))
                    (map :sentence)
                    (filter #(some named (rest %))))
          (v/sentexes-with-functor kb 'contradicts))))

(defn recovered-readings
  "`[source recovered written]`, each `{:placed :loser}`: the believed `contradicts` and
  `defeat` sentexes as `[sentence context]` with their handles resolved (`handle-free`),
  and the belief of `[s ctx]` at `ctx`.  `source` reads `kb`; the others read
  `recovered-copy*`'s target before any write and after `(write! target)`."
  [kb reopen? [s ctx] write!]
  (let [read (fn [k] {:placed (into #{} (comp (mapcat #(v/sentexes-with-functor k %))
                                              (filter #(v/believed? k (:id %)))
                                              (map #(handle-free k [(:sentence %) (:context %)])))
                                    '[contradicts defeat])
                      :loser  (v/believed? k (v/handle-of k s ctx) ctx)})]
    (into [(read kb)]
          (recovered-copy* kb reopen? (fn [target]
                                        (let [r (read target)]
                                          (write! target)
                                          [r (read target)]))))))
