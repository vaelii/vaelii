;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.asserted-derived-predicates-test
  "A believed sentence is treated the same whether it was asserted or derived (#372), for
  every predicate the engine supports.

  Each case of `asserted-derived-cases` runs on forks of one KB: the witness asserted, then
  derived in each way the case lists.  Every run must prove the witness, have an all-open
  forward rule emit it whichever arrives first, and show the case's effects.  A part the
  engine fails is a `^:red` test of its own."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [vaelii.asserted-derived-cases :refer [cases]]
            [vaelii.core :as v]
            [vaelii.host.core-context :as core-context]
            [vaelii.host.seed :as seed]
            [vaelii.impl.predicates :as pr]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.special :as special]
            [vaelii.test-util :as tu]))

;; The population is the engine's own tables (`registries`), less the inert terms and the
;; terms the upper ontology proves no `predicate`.  Outside it: the heads of the optional
;; reasoners, other than the predicates a default table names too, and the predicates of a
;; custom prover that does not declare its heads.

(def ^:private C 'CxUniverse)

(def ^:dynamic ^:private *run*
  "`{:base kb :outcomes atom}`: the KB every run forks, and the outcomes already read, by
  `[predicate how]`."
  nil)

;; ---- the KB a case runs on -----------------------------------------------
;; A fork per run, of a KB holding the upper ontology's rules and the declarations its own
;; vocabulary is wired with.  It leaves out what the ontology says of each single relation
;; (its comments, argument types and arities): an all-open rule fires once per tuple
;; stored, and those extents make a run on the whole ontology ten seconds for `arity`.

(def ^:private wiring
  "The predicates whose upper-ontology facts the base KB holds."
  '#{genl disjoint disjoint_metatype sibling_disjoint separating partition covering
     separatedByType partitionedByType relation_kind
     forced_monotonic_predicate forced_monotonic_between_predicates not_assertible
     decontextualized_predicate forced_decontextualized_predicate modal_predicate
     relationTypeByArity predicateTypeByArity functionTypeByArity
     result genlResult reifiable_function unreifiable_function meetFunctionOf
     functional contextArgSubrelation contextArgGenlCx contextArgFold contextArgCalendarSpelling
     genlInverse inverse transitive dimensionOf conversionFactor})

(defn- wired? [sentence]
  (let [s (if (= 'set/monotonic (first sentence)) (second sentence) sentence)]
    (or (contains? wiring (first s))
        (contains? #{'implies 'exceptWhen} (first s))
        (contains? sx/rule-direction-wrappers (first s))
        (= sx/default-rule-wrapper (first s)))))

(defn- base-kb []
  (doto (tu/engine-space-kb)
    (as-> kb (v/with-deferred-settle kb
               (seed/load-sentences kb (into [] (comp (mapcat #(seed/read-sentences % "upper"))
                                                      (filter wired?))
                                             (core-context/upper-files))
                                    C)))))

(use-fixtures :once
  (fn [f]
    (let [base (base-kb)]
      (try (binding [*run* {:base base :outcomes (atom {})}] (f))
           (finally (v/close! base))))))

(defn- entry-kb
  "A fork of the base KB with `entry`'s reasoner registered."
  [{:keys [reasoner]}]
  (let [kb (v/fork (:base *run*))]
    (when reasoner (v/add-reasoner kb reasoner))
    kb))

;; ---- running one side ----------------------------------------------------

(defn- template? [x]
  (and (symbol? x) (re-matches #"Cx[A-Z]|[A-Z]|t_[a-z]|rel[A-Z]|[A-Z]Fn|CxFn|CxAgent[A-Z]" (name x))))

(defn- fresh-names
  "`{template fresh}` for every template term `form` names.  `CxAgentA` is the context
  `believes` reads for the agent `A`."
  [form]
  (let [ts     (set (filter template? (tree-seq coll? seq form)))
        agent? #(str/starts-with? (name %) "CxAgent")
        names  (into {} (map (fn [t] [t (if (= 'CxFn t)
                                          (symbol (str (gensym "CxTmp") "Fn"))
                                          (tu/fresh-term (tu/term-role t) t))]))
                     (remove agent? ts))]
    (into names (for [t (filter agent? ts)]
                  [t (symbol (str "CxAgent" (names (symbol (subs (name t) 7)))))]))))

(defn- resolved
  "`form` with each `(sentexHandle S)` naming the handle of the stored sentence `S`, and
  each `(contextOf N)` replaced by the constant the application `N` reified to, or left as
  written while nothing has named `N`."
  [kb form]
  (walk/postwalk
   (fn [x]
     (cond (and (seq? x) (= 'sentexHandle (first x)) (seq? (second x)))
           (list 'sentexHandle (v/handle-of kb (second x) C))
           (and (seq? x) (= 'contextOf (first x)))
           (get (first (v/ask kb (list 'natFormula '?c (second x)) C)) '?c x)
           :else x))
   form))

(defn- believed-as-stored? [kb s]
  (let [h (v/handle-of kb s C)] (boolean (and h (v/believed? kb h C)))))

(defn- mentions? [x form] (boolean (some #{x} (tree-seq coll? seq form))))

(defn- while-stored
  "`(f handle)` with `s` stored in `context`, which is retracted after."
  [kb s context f]
  (let [h (v/assert kb s context)]
    (try (f h) (finally (tu/refusal-data #(v/retract! kb h))))))

(defn- observe
  "Whether the KB shows one `:effect` entry: a sentence is asked, a vector names another
  reading.  `:refused` is `try-assert`'s refusal; `assert` stores the same sentence and
  reports the clash."
  [kb witness e]
  (if-not (vector? e)
    (boolean (v/ask? kb e C))
    (let [[op a b] e]
      (case op
        :refused       (some? (tu/try-violation kb a C))
        :withheld      (while-stored kb a C #(not (v/believed? kb %)))
        :unproved      (not (v/ask? kb a C))
        :stored        (believed-as-stored? kb a)
        :same          (let [h (v/handle-of kb a C)] (boolean (and h (= h (v/handle-of kb b C)))))
        :clash         (boolean (seq (tu/contradictions-naming kb [(v/handle-of kb a C)])))
        :merges        (while-stored kb a C (fn [_] (boolean (v/ask? kb b C))))
        :stored-from   (while-stored kb b a (fn [h] (= C (:context (v/sentex kb h)))))
        :reified       (boolean (seq (v/ask kb (list 'natFormula '?c a) C)))
        :follows       (while-stored kb (list a 'Meta 'Meta) C
                                     (fn [target]
                                       (let [m (v/assert kb (list a 'Note (list 'sentexHandle target)) C)]
                                         (v/retract! kb target)
                                         (nil? (v/sentex kb m)))))
        :abduces       (mentions? a (map :sentence (:hypotheses (v/abduce kb a C))))
        :described     (mentions? b (v/describe kb a))
        :display-order (contains? (#'v/display-order kb C) a)
        :unclassified  (mentions? a (:unclassified (v/vocabulary-audit kb)))
        :audited       (mentions? a (filter #(mentions? (second witness) (key %))
                                            (v/all-specified-violations kb C)))
        :integrity     (mentions? a (v/kb-integrity kb #{a} C
                                                    {:categories #{:type-specified-violations}}))))))

(defn- probe
  "Forward rules that read `witness` and conclude fresh predicates over its arguments:
  `:open` leaves every argument a variable, `:bound` binds them from a stored fact first.
  `read` is `[antecedent variables arguments]` for a witness holding a sentence, whose
  own arguments are the ones to leave open."
  [witness read]
  (let [[ante vars args] (or read
                             (let [vars (mapv #(symbol (str "?v" %)) (range (count (rest witness))))]
                               [(cons (first witness) vars) vars (rest witness)]))
        [o b src] (map #(tu/fresh-term :predicate %) ["open" "bound" "source"])]
    {:open  {:stores [(tu/fwd [ante] (cons o vars))] :emits (cons o args)}
     :bound {:stores [(cons src args) (tu/fwd [(cons src vars) ante] (cons b vars))]
             :emits  (cons b args)}}))

(defn- store-probe!
  "Store a fresh probe of the witness: `{kind emits}`, without a kind whose rule or source
  fact is refused."
  [kb witness read]
  (into {} (for [[k {:keys [stores emits]}] (probe witness read)
                 :when (nil? (tu/refusal-type #(doseq [s stores] (v/assert kb s C))))]
             [k emits])))

(defn- reach
  "`:open` when the all-open rule emitted the witness, `:bound` when only the rule given
  its arguments did, else `:none`.  Asked as well as looked up, since a merge rewrites the
  arguments of what a rule concludes."
  [kb stored]
  (or (first (filter #(when-let [s (some->> (stored %) (resolved kb))]
                        (or (believed-as-stored? kb s) (v/ask? kb s C))) [:open :bound])) :none))

(defn- derive!
  "Store what derives `witness`: a one-off forward rule for `:rule`, else the facts `how`
  the engine derives it from."
  [kb witness how]
  (if (= :rule how)
    (let [t (tu/fresh-term :predicate "trigger")
          a (tu/fresh-term :individual "Token")]
      ;; a rule concludes a forced-monotonic literal only from antecedents that are
      ;; forced-monotonic too
      (when (v/ask? kb (list 'forced_monotonic_predicate (first witness)) C)
        (v/assert kb (list 'forced_monotonic_predicate t) C))
      (v/assert kb (tu/fwd [(list t a)] witness) C)
      (v/assert kb (list t a) C))
    (doseq [s how] (v/assert kb s C))))

(defn- run-side
  "What `kb` does with `entry`'s witness reached by `how`: `:assert`, `:absent`, or
  `derive!`'s.  With `probed?`, one probe is stored before the facts and one after."
  [kb entry how probed?]
  (let [names (fresh-names [entry how])
        {:keys [setup witness given effect read]} (walk/postwalk-replace names entry)
        how     (walk/postwalk-replace names how)
        put!    #(doseq [s %] (v/assert kb s C))
        _       (put! setup)
        written witness
        witness (resolved kb witness)
        shown   #(mapv (partial observe kb witness) effect)]
    (if (= :absent how)
      (do (put! given)
          {:proved (boolean (v/ask? kb witness C)) :effect (shown)})
      (let [before (when probed? (store-probe! kb witness read))
            _      (if (= :assert how) (v/assert kb witness C) (derive! kb witness how))
            witness (resolved kb written)
            h      (v/handle-of kb witness C)
            head   {:asserted (boolean (and h (v/premise? kb h)))
                    :proved   (boolean (v/ask? kb witness C))
                    :reach    (when probed?
                                {:rules-first (reach kb before)
                                 :rules-last  (reach kb (store-probe! kb witness read))})}]
        (put! given)
        (assoc head :effect (shown))))))

(defn- outcome
  "`run-side` of `pred`'s entry on a KB of its own, read once per namespace run.  A map
  for `how` replaces the entry's keys it names, its `:from` the facts to derive from."
  ([pred how] (outcome pred how (not (:unprobed (cases pred)))))
  ([pred how probed?]
   (or (get @(:outcomes *run*) [pred how probed?])
       (let [entry (merge (cases pred) (when (map? how) how))
             kb    (entry-kb entry)]
         (try (let [r (run-side kb entry (if (map? how) (:from how) how) probed?)]
                (swap! (:outcomes *run*) assoc [pred how probed?] r)
                r)
              (finally (v/close! kb)))))))

;; ---- the tests -----------------------------------------------------------

(def ^:private orders [:rules-first :rules-last])

(defn- check-parts!
  "Assert that `got` reads as `want` at each key of `want` in `parts`."
  [want got parts]
  (doseq [k (filter parts (keys want))]
    (testing (name k) (is (= (want k) (got k))))))

(defn- want
  "What every way of reaching `entry`'s witness owes: the KB proves it, a rule reads it
  whichever arrives first, and each effect shows."
  [{:keys [effect] :as entry} asserted?]
  {:asserted asserted? :proved true
   :reach    (zipmap orders (repeat (:reach entry :open)))
   :effect   (mapv (constantly true) effect)})

(defn- check-side!
  "Assert `parts` of what `pred`'s witness reached by `how` reads as.  The want is stated
  and not read off the asserted side, so two sides that are both empty fail."
  [pred how parts]
  (let [entry (merge (cases pred) (when (map? how) how))]
    (check-parts! (want entry (= :assert how))
                  (outcome pred how (or (= #{:reach} parts) (not (:unprobed entry))))
                  parts)))

(defn- check-control!
  "Without the witness the KB proves it only where a prover computes it, and shows none of
  the effects."
  [pred]
  (let [{:keys [computed effect]} (cases pred)]
    (is (= {:proved (boolean computed) :effect (mapv (constantly false) effect)}
           (outcome pred :absent)))))

(defn- refusal-of
  "The type of the refusal `store!` meets with `pred`'s witness, or nil."
  [pred store!]
  (let [entry (cases pred)
        kb    (entry-kb entry)
        {:keys [setup witness]} (walk/postwalk-replace (fresh-names entry) entry)]
    (try (doseq [s setup] (v/assert kb s C))
         (tu/refusal-type #(store! kb (resolved kb witness)))
         (finally (v/close! kb)))))

(defn- assert-refusal [pred] (refusal-of pred #(v/assert %1 %2 C)))
(defn- rule-refusal [pred] (refusal-of pred #(derive! %1 %2 :rule)))

(defn- derivations
  "`{label how}` of the derived cases of an entry."
  [{:keys [via computed query-only underivable not-stored]}]
  (cond-> (or via {})
    computed                                    (assoc :computed [])
    (not (or query-only underivable not-stored)) (assoc :rule :rule)))

(def ^:private all-parts #{:asserted :proved :reach :effect})

(defn- check-query-only! [pred]
  (let [{:keys [refusal] :as entry} (cases pred)
        {:keys [proved reach]}      (outcome pred [])]
    (is (= (or refusal :not-well-formed) (assert-refusal pred)))
    (is (true? proved) "the prover answers")
    (is (= (:reach (want entry false)) reach))))

(defn- check-not-stored! [pred]
  (let [{:keys [not-stored] :as entry} (cases pred)
        kb (entry-kb entry)]
    (try (let [w (walk/postwalk-replace (fresh-names entry) (:witness entry))]
           (is (not= w (v/sentence-of (v/sentex kb (v/assert kb w C)))) not-stored))
         (finally (v/close! kb)))))

(defn- split-red
  "The tests of the witness reached by `how`: a green one, and one `^:red` test per part
  the entry's `:red` names under `label`, which the green one leaves out."
  [pred label how]
  (let [red (get-in cases [pred :red label] #{})]
    (cons [label {} #(check-side! pred how (set/difference all-parts red))]
          (for [part red]
            [(str (name label) "--" (name part)) {:red true} #(check-side! pred how #{part})]))))

(defn- tests-of
  "`[label metadata body]` for each test of `pred`."
  [pred {:keys [query-only unassertable underivable not-stored] :as entry}]
  (concat
   (cond
     query-only   [[:query-only {} #(check-query-only! pred)]]
     not-stored   [[:not-stored {} #(check-not-stored! pred)]]
     unassertable [[:unassertable {} #(is (= (first unassertable) (assert-refusal pred))
                                          (second unassertable))]]
     :else        (cons [:absent {} #(check-control! pred)] (split-red pred :asserted :assert)))
   (when underivable
     [[:underivable {} #(is (= (first underivable) (rule-refusal pred)) (second underivable))]])
   (when-not query-only
     (mapcat (fn [[label how]] (split-red pred label how)) (derivations entry)))))

;; One var per case and not one `deftest` over the table, so a known-failing part carries
;; `^:red` by itself and every other case still runs by default.
(doseq [[pred entry]      cases
        [label meta body] (tests-of pred entry)]
  (let [nm (str (str/replace (str pred) "/" "-") "--" (name label))]
    (intern *ns* (with-meta (symbol nm) (assoc meta :test body)) (fn [] (body)))))

;; ---- coverage ------------------------------------------------------------

(defn- registries
  "`{source terms}`: each table the engine keeps of the functors it reads by name on a KB
  with no optional reasoner, less the terms `predicates/entries` records as inert."
  []
  (update-vals {:predicate-table (map first pr/entries)
                :default-provers (mapcat val provers/default-prover-functors)
                :special-table   (map first special/entries)
                :deferred        sx/deferred-predicates
                :formula-heads   provers/formula-heads
                :rule-wrappers   (keys sx/rule-direction-wrappers)
                :unit-table      provers/unit-table-predicates
                :existence       (concat pr/existence-bound-predicates pr/existence-marks)}
               #(set (remove (pr/by-facet :inert) %))))

(defn- kinds
  "`{term #{kind}}` of `terms`: which of `predicate`, `function`, `syncategorematic` and
  `logical_constant` the upper ontology's own memberships prove of each."
  [terms]
  (let [kb (v/fork (:base *run*))]
    (try
      (v/with-deferred-settle kb
        (seed/load-sentences
         kb (for [f (core-context/upper-files), s (seed/read-sentences f "upper")
                  :let  [[_ x & more :as m] (if (= 'set/monotonic (first s)) (second s) s)]
                  :when (and (nil? more) (contains? terms x) (not= 'not (first m)))]
              s)
         C))
      (into {} (for [t terms]
                 [t (set (filter #(v/ask? kb (list % t) C)
                                 '[predicate function syncategorematic logical_constant]))]))
      (finally (v/close! kb)))))

(defn- uncovered
  "`{:no-case :no-predicate :unclassified}` of `case-keys` against the supported
  predicates: a supported term the ontology proves a `predicate`, or one the engine marks
  query-only.  The rest are functions, syntax and connectives."
  [case-keys]
  (let [terms     (reduce into #{} (vals (registries)))
        kind      @(get (swap! (:outcomes *run*) update ::kinds #(or % (delay (kinds terms))))
                        ::kinds)
        predicate (set (filter #(or (contains? (kind %) 'predicate) (contains? pr/query-only %))
                               terms))]
    {:no-case      (sort-by str (set/difference predicate case-keys))
     :no-predicate (sort-by str (set/difference case-keys predicate))
     :unclassified (sort-by str (filter #(empty? (kind %)) terms))}))

(deftest every-supported-predicate-has-a-case
  (is (= {:no-case [] :no-predicate [] :unclassified []} (uncovered (set (keys cases))))))

(deftest a-supported-predicate-without-a-case-is-named
  (is (= '[genlCx] (:no-case (uncovered (disj (set (keys cases)) 'genlCx))))))

;; ---- the optional reasoners ----------------------------------------------

(def ^:private undeclared-heads
  "The predicates of the reasoners that declare none."
  '{:tightest-start-bound #{tightestStartBoundOf}
    :brave-cautious       #{bravely cautiously}})

(defn- declared-heads [reasoner]
  (let [p (v/reasoner reasoner)]
    (or (some-> p :calculus :predicates set not-empty)
        (not-empty (set (#'provers/claimed-functors p))))))

(deftest a-reasoner-declaring-no-head-is-listed
  (is (= (set (keys undeclared-heads)) (set (remove declared-heads (v/reasoners))))))

(deftest ^:red every-reasoner-declares-its-heads
  (is (empty? (remove declared-heads (v/reasoners)))))
