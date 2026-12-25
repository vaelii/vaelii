;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.checks
  "The definitional checks — arg argument types, disjointness, functionality —
  plus ground-ness and the stratification glue over the rule index.

  Second layer of the engine stack (kb <- checks <- special <- integrate <- chain
  <- settle):
  every check reads the KB (taxonomy, index, believed matches) and returns a value
  or throws — nothing here writes.  Both mutation paths consume these: `assert`
  (vaelii.core) throws the value, the derivation path (vaelii.impl.chain) records
  it in the violations ledger."
  (:require [clojure.string :as str]
            [taoensso.nippy :as nippy]
            [vaelii.impl.budget :as budget]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.clashes :as clashes]
            [vaelii.impl.config :as config]
            [vaelii.impl.datetime :as datetime]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.argument :as argument :refer [*assertive-arg-types?*]]
            [vaelii.impl.decide.arity :as arity :refer [mintable-type?]]
            [vaelii.impl.decide.membership :as membership]
            [vaelii.impl.decide.related :as related]
            [vaelii.impl.decide.tuple :as tuple]
            [vaelii.impl.disk.durability :as dur]
            [vaelii.impl.except :as exc]
            [vaelii.impl.existence :as existence]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.io.thaw :as safe]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.predicates :as pr]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.rewrite :as rewrite]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.strength :as strength]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.wff :as wff]))

;; ---- invariants: naming + argument type declarations --------------------

;; The definitional checks below are value-first: each returns the first violation as a map
;; `{:type ... :message ...}` (or nil), like the wff arms and `rules/range-problems`.
;; `constraint-checks` throws by wrapping the value on the assert path and
;; `constraint-violation` records it on the derivation path, so no check throws inside the
;; chaining fixpoint.

(defn- checkable-term?
  "Is `x` a term the definitional checks can say anything about — any name the KB
  can hold a type membership for?

  Every non-variable symbol qualifies, whatever role its spelling reads as.  A
  predicate is as much a thing as `Muffet` is: the meta-ontology types predicates
  (`unary_predicate`, `instance_relation_predicate`, …), separates those types with
  `disjoint_metatype`, and constrains predicate-valued argument positions with
  `arg` — so restricting the checks to CapitalCamelCase individuals would leave
  the whole meta-level declared and unenforced.  Numbers, strings and compounds are
  excluded because a type membership cannot be asserted of one (a NAT reifies to its
  constant first, so a reified term is checked under that constant)."
  [x]
  (sx/plain-symbol? x))

(def ^:private syntactic-roots
  "The syntactic types a value is classified into — the roots of the kind lattice
  `quotedArg` types against.  A `quotedArg` whose declared type is neither one of these
  nor below one is out of the feature's domain (an imported constraint typing an argument
  as some domain collection), and the check reads it open-world rather than convicting.

  One per leaf kind a sentence can carry, and complete on purpose: a kind with no root
  here is one both argument checks have to wave through, which is a hole rather than a
  policy.  A compound is the exception `value-kind` states."
  '#{string number integer symbol keyword boolean character})

(defn- value-kind
  "The syntactic type of an argument taken as a **term**: its EDN kind, mapped to the type the
  argument checks compare it against.  A string is `string`, an integer `integer`, any other
  number `number`, a keyword `keyword`, a boolean `boolean`, a character `character`, a
  non-variable symbol `symbol`.  `nil` for a variable and for a compound, whose kind is not
  the question (`convicting-result-type` reads an application's function).  A literal's kind
  is `provers/literal-value-kind`'s, so the argument checks and `EvaluableProver` share one
  classification."
  [x]
  (or (provers/literal-value-kind x)
      (when (sx/plain-symbol? x) 'symbol)))

(defn- value-kinds
  "The most specific built-in types known from a value: its EDN kind, and for an integer the
  sign-refined types declared in core.txt.  Zero belongs to both non-negative and
  non-positive, so the result is a set.  Both `arg` and `quotedArg` read it, since a value
  denotes itself.  Reading `value-kind` alone convicts every integer of failing
  `(quotedArg P n positive_integer)`, because the declared type is below the kind."
  [x]
  (if (integer? x)
    (cond
      (pos? x) '#{positive_integer non_negative_integer}
      (neg? x) '#{negative_integer non_positive_integer}
      :else    '#{non_negative_integer non_positive_integer})
    (if-some [t (value-kind x)] #{t} #{})))

(def ^:dynamic *pass-reads*
  "A volatile map bound by a pass that decides many convictions (`refresh-argument-holds!`,
  `held-argument-entries`), holding what the pass reads once: each predicate's
  declarations per context (`literal-reader`), the declaring super-predicates' memos
  (`declaration-reader`), the reads no value enters (`value-outside?`), the reads
  `clash-possible?` makes over every context, and the candidate tests and reads every
  declaration shares (`held-demand-test`, `declaration-candidates`).  The pass
  gathers every candidate before it writes a hold.  Nil reads them afresh and asks no
  `clash-possible?`."
  nil)

(defn- pass-read
  "The value `*pass-reads*` holds at `k`, computed by `f` on a miss, or `(f)` when no pass
  is bound."
  [k f]
  (if-let [m *pass-reads*]
    (caches/get-or! m k f)
    (f)))

(defn- value-outside?
  "Is the value or symbol `arg`, of kinds `ks` (`value-kinds`), provably outside the type
  `t` as seen from `context`?  False when a kind is at or below `t`.  Otherwise the
  `:monotonic` definitions decide a literal value first (`provers/value-definition`): a
  sufficient condition true on it admits it, and a necessary condition false on it
  convicts it.  With neither, true when `t` lies below no syntactic root the value's kind
  is under, or when the taxonomy separates `t` from one of the kinds.  A `t` below the value's own root and separated from none of its
  kinds refines the kind (`(genl ip_address string)`, a subtype of `integer`), so the
  value may be a `t` and nothing convicts it.  Under a pass (`*pass-reads*`), each read
  no value enters is held per kind, type and context."
  [kb tax arg ks t context]
  (let [k (value-kind arg)]
    (and (not (pass-read [::kinds-at ks t context] #(boolean (some (fn [kt] (tax/genl? tax kt t context)) ks))))
         (case (provers/value-definition kb arg t context
                                         #(pass-read [::value-frame t context]
                                                     (fn [] (provers/value-definition-frame kb t context))))
           :member  false
           :outside true
           (pass-read [::kinds-outside k ks t context]
                      #(or (not-any? (fn [r] (and (tax/genl? tax k r context) (tax/genl? tax t r context)))
                                     syntactic-roots)
                           (boolean (some (tax/disjointness-test tax t context) ks))))))))

(defn- syntactic-type?
  "Is `t` a type `quotedArg` can judge a value against — a syntactic root or a subtype
  of one, or a kind of `expression` (reflection.txt), which every value kind and
  `symbol` sit below?  `(quotedArgAndRest contradicts 1 sentex_handle_term)` so refuses
  `(contradicts 212)`, an integer being no `sentex_handle_term`, and `denotational_term`
  admits a symbol or a value.  A declared type outside this lattice leaves the constraint
  open-world."
  [tax t context]
  (or (contains? syntactic-roots t)
      (some #(tax/genl? tax t % context) syntactic-roots)
      (tax/genl? tax t 'expression context)))

(def ^:private declaration-queries
  "Per declaration kind, the sentence `declaration-reader` queries: the functor, then the
  argument tail that follows the predicate being asked about.  A table rather than a cond
  chain, because the kinds differ in *arity* as well as in functor — `interArg` names
  two positions and two types — and a chain would put that difference in the caller."
  '{arg      (arg ?n ?type)
    genlArg     (genlArg ?n ?type)
    quotedArg   (quotedArg ?n ?type)
    interArg (interArg ?n ?type ?m ?utype)
    argArg   (argArg ?n ?m)
    interArgEqual (interArgEqual ?n ?value ?m ?type)
    argsGenl        (argsGenl ?type)
    argAndRest      (argAndRest ?start ?type)
    argAndRestGenl  (argAndRestGenl ?start ?type)
    quotedArgAndRest (quotedArgAndRest ?start ?type)
    interArgs       (interArgs ?type)
    interArgAndRest (interArgAndRest ?start ?type)})

(def ^:private sugar-spellings
  "The argument-constraint spellings the entry point never queries, each with the
  declaration its shared interface rule stores in its place: `(args P T)` stores
  `(argAndRest P 1 T)`, and every instance-level read here is of `arg` and `argAndRest`.
  The stored twin carries its own handle, justified by the sugar, so a refusal or an
  entailment names the twin and retracting the sugar takes both with it.  A KB that does
  not load interface-rules.txt has no such rule, and its sugar types nothing at the entry point."
  '{args argAndRest})

(def constraint-declaration-functors
  "The argument constraints this namespace answers for at the entry point, as a set —
  `declaration-queries`' keys, which it queries, and the `sugar-spellings` it reads
  through the declaration their forward rules store.

  Public because it is one of the tables that reads the `:argument-constraint` family
  **as a family**, and `predicates/check-facets` holds those to enumerating exactly it.
  A spelling in the family and not here is one the entry point cannot query for and so never
  convicts; a spelling here and not in the family is one nothing declares."
  (into (set (keys declaration-queries)) (keys sugar-spellings)))

(defn- declaration-reader
  "A `kind -> [[handle bindings sentex] …]` reader for the argument constraints binding
  one predicate's tuples, memoized for the life of one caller.  `args-problem`,
  `genls-problem` and the entailments share it, so the declaration read, the dominant
  per-assert cost, happens once.  The result is realized, not lazy, because
  `in-content-order` sorts before the first-violation walk.

  The read is the union over the predicate's `genl` closure (`res/constraining-predicates`):
  a super-predicate's declaration binds the sub-predicate's tuples.  One site feeds the
  refusal, both `genl`-level checks and the minting.

  `(decls kind)` is that read.  `(decls ::stored? functor)` is the O(1) presence check
  (`kind-stored?`) that the conditional arms stand behind, memoized in `counts`, which a
  reader for a nested application shares with the sentence's reader (`(decls ::counts nil)`)."
  ([kb pred context] (declaration-reader kb pred context (volatile! {})))
  ([kb pred context counts]
   (let [cache (volatile! {})]
     (fn
       ([kind]
        (if-some [ds (get @cache kind)]
          ds
          (let [[f & tail] (declaration-queries kind)
                ds         (cond
                             (not (symbol? pred)) nil
                             ;; written of a function, a `resultArg` binds the
                             ;; `natFormula` facts naming its applications
                             ;; (`result-arg-rows`)
                             (= 'resultArg kind)
                             (when (and (= 'natFormula pred)
                                        (pos? (reads/stored-count-with-functor (:index kb) 'resultArg)))
                               (into [] (res/matches-visible kb '(resultArg ?f ?n) context)))
                             :else
                             (into []
                                   (mapcat #(res/matches-visible kb (list* f % tail) context))
                                   (res/constraining-predicates
                                    kb kind pred context
                                    (when *pass-reads* (pass-read ::declaring-memos #(volatile! {}))))))]
            (vswap! cache assoc kind ds)
            ds)))
       ([op functor]
        (case op
          ::counts  counts
          ::stored? (if-some [b (get @counts functor)]
                      b
                      (let [b (pos? (reads/stored-count-with-functor (:index kb) functor))]
                        (vswap! counts assoc functor b)
                        b))))))))

(defn- kind-stored?
  "Is any `functor` sentex stored — the O(1) presence check, asked through `decls` so a
  check pays it once (`declaration-reader`)."
  [decls functor]
  (decls ::stored? functor))

(defn- arg-at
  "The argument sitting at one-based `position` of the argument vector `as`, or nil when
  the position is not one the sentence has.  The bounds test the argument constraints all
  need before they can say anything about a position a declaration names."
  [as position]
  (when (and (integer? position) (<= 1 position (count as)))
    (nth as (dec position))))

(defn- arg-arg-rows
  "The `(argArg pred n m)` declarations `decls` reads, as `arg` rows over the argument
  vector `as` of one sentence: `[handle {?n n ?type t ?m m} sentex]`, `t` being the
  sentence's argument `m`.  The shape `(decls 'arg)` yields, so the conviction, the
  entailment and the late sweep read an `argArg` exactly as the `arg` it amounts to for
  that sentence, and its support is the `argArg` declaration.  A position the sentence
  lacks, or a non-symbol there, names no type and yields no row.  Read like `arg`, with no
  functor-count check: `(decls 'argArg)` reads only the predicates the taxonomy marks as
  declaring one (`res/constraining-predicates`), which costs no index read on a predicate
  no `argArg` names."
  [decls as]
  (for [[h b sx] (decls 'argArg)
        :let  [m (get b '?m)
               t (arg-at as m)]
        :when (and (symbol? t) (not (sx/variable? t)))]
    [h {'?n (get b '?n) '?type t '?m m} sx]))

(defn- inter-arg-equal-rows
  "The `(interArgEqual pred n v m U)` declarations `decls` reads, as `arg` rows over the
  argument vector `as` of one sentence: `[handle {?n m ?type U ?trigger n ?value v}
  sentex]` for each declaration whose argument `n` is `v`, compared by `=`.  The shape
  `(decls 'arg)` yields, so the conviction, the entailment and the late sweep read the
  declaration as the `arg` it amounts to for that sentence, and its support is the
  `interArgEqual` declaration.  A sentence whose argument `n` is another term, or that has
  no argument `n`, yields no row.  `(decls 'interArgEqual)` reads only the predicates the
  taxonomy marks as declaring one, as `(decls 'arg)` does.  See docs/argtypes.md."
  [decls as]
  (for [[h b sx] (decls 'interArgEqual)
        :let  [n (get b '?n)
               v (get b '?value)]
        :when (= v (arg-at as n))]
    [h {'?n (get b '?m) '?type (get b '?type) '?trigger n '?value v} sx]))

(defn- result-arg-rows
  "The `(resultArg F n)` declarations `decls` reads, as `arg` rows over the `natFormula`
  fact `sentence`, `(natFormula K E)` with `E` an application of `F`: `[handle {?n 1
  ?type t} sentex]`, `t` being `E`'s argument `n`, so the rows type the constant `K` as an
  `arg` at position 1 types it.  A position `E` lacks, or a non-symbol there, names no
  type and yields no row."
  [decls sentence]
  (let [e (nth sentence 2 nil)]
    (when (and (= 'natFormula (nm/functor sentence)) (sequential? e) (symbol? (first e)))
      (let [as (vec (rest e))]
        (for [[h b sx] (decls 'resultArg)
              :when (= (first e) (get b '?f))
              :let  [t (arg-at as (get b '?n))]
              :when (and (symbol? t) (not (sx/variable? t)))]
          [h {'?n 1 '?type t} sx])))))

(defn- arg-rows
  "Every `arg` row binding one sentence with argument vector `as`: the `arg`
  declarations, then the `argArg` ones read over `as` (`arg-arg-rows`), then the
  `interArgEqual` ones it triggers (`inter-arg-equal-rows`)."
  [decls as]
  (-> (vec (decls 'arg))
      (into (arg-arg-rows decls as))
      (into (inter-arg-equal-rows decls as))))

(defn- declared-of
  "The predicate a declaration match is *about* — its first argument, which is `pred`
  itself for a declaration written on the predicate under test and a super-predicate of
  it for one that descends.  Named in a refusal message so an author told a `fatherOf`
  claim is ill-typed can find the `parentOf` declaration that says so."
  [match]
  (second (:sentence (nth match 2))))

(defn- via-clause
  "The refusal's `, declared of P` clause, or the empty string when the declaration is
  the sentence's own predicate's."
  [via pred]
  (if (= via pred) "" (str ", declared of " via)))

(defn arity-binding-clause
  "How a message says what length binds a predicate: **is declared with 2 arguments** for
  one carrying its own declaration, **takes 2 arguments through parentOf** for one whose
  length descends from a super-predicate.

  Public and spelled once: `arg-position-problem` words a declaration naming a position
  the length denies with it, and a caller describing a binding reads the same clause.
  \"is declared with\" is false of a predicate that declared nothing and took its length
  off a super, so the split is a claim about the KB rather than a phrasing."
  [pred via n]
  (str (if (= via pred) "is declared with " "takes ")
       n " argument" (when (not= 1 n) "s")
       (when-not (= via pred) (str " through " via))))

(defn- in-content-order
  "Declaration matches sorted by the stored declaration's own sentence, the order every
  first-violation walk reads them in.  `res/matches-visible` promises the set and not an
  order, so sorting on content keys which declaration a refusal names on what the KB says
  (the rule `handle-namings` states).  Every declaration is still read.

  The key is built once per match and compared as a string (`nm/sort-by-content-key`), and a
  run of one sorts nothing.  It is printed through `nm/print-key`, so an ambient
  `*print-length*` cannot collapse two short declarations to one prefix."
  [ds]
  (nm/sort-by-content-key #(nm/print-key (:sentence (nth % 2))) compare ds))

;; ---- what both readings of an argument declaration need ------------------
;; The two conditions an entailment is drawn under, beside the toggle
;; (`argument/*assertive-arg-types?*`, below `provers`, which reads it).  They sit above
;; the constraint arms rather than beside the entailment arms below because
;; `args-problem` reads them too: under the toggle its symbol arm yields to the
;; entailment, and what it yields to is exactly these conditions.

(def ^:dynamic *refuse-clashes?*
  "Does the write entry point refuse an arbitrable clash as well?  False by default, where
  `refuses-assert?` decides.  `vaelii.core/try-assert` binds it true, and
  `constraint-checks` then refuses every violation the sentence or one of its
  argument-type mints forms (docs/api.md, \"Refusing a clash\")."
  false)

(defn- convicts-symbols?
  "Are a symbol argument's memberships read against its declared type?  Under the
  constraint-only reading, and under `*refuse-clashes?*`.  Under the entailing reading
  `assert` stores the sentence whatever the symbol holds and the settle weighs the
  derived membership, so the read is skipped there."
  []
  (or (not *assertive-arg-types?*) *refuse-clashes?*))

(def ^:dynamic *entry-mints?*
  "Is the sentence being checked one the entry point will reify before storing it?

  True while `vaelii.core/check` reads a fact the way `assert` would store it, and while
  the forward chainer asks whether a conclusion naming an application with no constant
  yet is admissible before it mints one (`chain/reify-conclusion`).  `assert` mints
  every ground application of a reifiable function to a constant before its checks run,
  so an argument that is such an application is read there as that constant; neither
  of the two callers has minted it yet, and under this binding the argument arm reads
  the application as the constant would be read (`minted-application-clash`).  False
  everywhere else, where every reifiable application has already been replaced by its
  constant."
  false)

(def ^:dynamic *report-denied-input?*
  "Does the pre-reify input check throw a conviction a stored denial draws (`:denied?`)?
  True while `vaelii.core/check` runs it, so the premise sweep reports a premise whose
  function input a believed `(not (T x))` refutes.  False at `assert`, which stores the
  sentence: the denial can arrive after the premise, and the sweep reports the pair either
  way.  `try-assert` and a context application's check refuse it whatever the binding says."
  false)

(defn visibility-support
  "The `genlCx` edge supporters along one visible path from `context` to the context the
  sentex stored at `dh` is written in, or empty when it is written in `context`.  A
  derivation drawn in `context` from a declaration or a fact it inherits rests on that path
  as it rests on the `genl` edges `edge-support` names, so retracting an edge on the path
  takes the derivation back and a surviving route draws it again
  (`special/rederive-descended`)."
  [kb dh context]
  (let [dc (:context (p/get-sentex (:records kb) dh))]
    (if (or (nil? dc) (= dc context))
      []
      (mapv first (tax/reach-support (reasoning/taxonomy kb) :genlCx context dc context)))))

(defn- trigger-supports
  "One support per believed membership `(T' x)` that makes `x` a `t` from `context`: the
  membership's handle, the `genl` edges from `T'` to `t` (`tax/reach-support`), and the
  `genlCx` edges `context` sees the membership through (`visibility-support`).  In content
  order; empty when no membership reaches `t`.  A derivation an `interArg` or a
  homogeneity declaration draws from a trigger names one of these, so retracting the
  membership or an edge on its route takes the derivation back."
  [kb x t context]
  (let [tax (reasoning/taxonomy kb)]
    (into []
          (keep (fn [m]
                  (let [t' (nm/functor (:sentence m))]
                    (when (tax/genl? tax t' t context)
                      (into [(:id m)]
                            (concat (mapv first (tax/reach-support tax :genl t' t context))
                                    (visibility-support kb (:id m) context)))))))
          (sort-by (juxt #(nm/name-key (nm/functor (:sentence %))) #(nm/name-key (:context %)))
                   (res/type-memberships kb x context)))))

(defn- held-separation
  "The content-least of the types `ts` that `dj?`, `tax/separation-test` of `t` at
  `context`, separates from `t` over a route whose climbs `context` sees over `:monotonic`
  edges (`clashes/strict-separating-keys`), or nil.  A climb over a `:default` edge is an
  edge reading the membership `(t x)` undercuts, so its route places no nogood
  (docs/inference.md, \"An edge's reading\")."
  [kb tax dj? ts t context]
  (when-let [cs (seq (filterv dj? ts))]
    (let [ok? (clashes/monotonic-climb-test tax (res/holding-class kb) context)]
      (nm/min-by-content-key identity
                             (filterv #(seq (clashes/strict-separating-keys tax % t context ok?)) cs)))))

(defn- separated-type
  "The content-least type the symbol `x` believes, visible from `context`, that the
  taxonomy separates from `t` (`held-separation`), or nil.  The test is
  `tax/separation-test`, the one `disjoint-problems` asks of a membership, so an argument
  conflict is the clash the membership `(t x)` would form.  A type the taxonomy does not
  separate from `t` leaves `x` possibly a `t`, so an argument whose types miss `t` and are
  not separated from it convicts nothing."
  [kb tax types x t context]
  (when-let [dj? (and (symbol? t) (tax/separation-test tax t context))]
    (held-separation kb tax dj? (:types (types x)) t context)))

(defn- negation-exists?
  "Does a reader at `context` believe a sentex that says or entails `(not (t x))`?  Read
  through the matcher, so a stored denial of a supertype of `t` answers too, and a closed
  extent's negation as failure does not: this reads stored sentexes, not the provers."
  [kb t x context]
  (binding [res/*cut-every-fan?* true]
    (boolean (seq (res/matches-visible kb (list 'not (list t x)) context)))))

(defn- outside-declared-type?
  "Does `arg` fail the `(arg P n t)` demand, as seen from `context`?  The separated type
  for a symbol, true for a value provably outside `t` (`value-outside?`), else nil.

  A symbol is read open-world: it violates the demand when it believes a type the taxonomy
  separates from `t` (`separated-type`), or, under the constraint-only reading, when a
  stored sentex denies `(t arg)` (`negation-exists?`, `::denied`).  A value is typed by its
  EDN kind, which sits in core.txt's `genl` lattice.  A `t` that refines the value's kind
  (`(genl ip_address string)`) convicts only where `t` is separated from one of its kinds;
  a `t` outside the hierarchy is not judged, as in `args-quoted-problem`.  A compound is
  answered by `convicting-result-type` and `nested-input-problem`, not here."
  [kb tax types arg t context]
  (if (checkable-term? arg)
    (when (convicts-symbols?)
      (or (separated-type kb tax types arg t context)
          (when (and (not *assertive-arg-types?*)
                     (symbol? t)
                     (negation-exists? kb t arg context))
            ::denied)))
    (let [ks (value-kinds arg)]
      (when (seq ks)
        (and (symbol? t)
             (tax/genl? tax t 'thing context)
             (value-outside? kb tax arg ks t context))))))

(defn- application-term?
  "Is `x` a function **application** — a compound whose head is a name?

  The one argument shape neither `checkable-term?` nor `value-kind` answers for: a type
  membership cannot be asserted of it, and its EDN kind is not the question its declared
  position asks.  A **vector** fails the head test rather than being excluded by name — a
  vector in a sentence is a list of forms (an `exceptWhen`'s conjuncts, a `thereExists`'s
  binders), so its first element is a form and not a function."
  [x]
  (and (sequential? x)
       (symbol? (first x))
       (not (sx/variable? (first x)))))

(defn- convicting-result-type
  "The declared result type that convicts the application `x` of failing a demand for
  type `t`, seen from `context`, or nil.  `declared` is the reader for the demand's
  reading: `nat/result-types` for `arg`'s instance demand, `nat/genl-result-types` for
  `genlArg`'s subtype one.  The two readings are never crossed.

  A head that declares no result exempts every application of it.  Only a declared result
  the taxonomy separates from `t`, with none reaching `t`, convicts (`separated-type`'s
  test), and the content-least one is named.  An application at a quoting predicate's
  argument position is a mention and is left alone (`res/nat-quoting-predicates`).  Behind
  `nat/any-result-declarations?`, so a KB with no result declaration pays nothing.  See
  docs/nat.md, \"It is a claim about the function\", and docs/argtypes.md."
  [kb declared pred x t context]
  (when (and (symbol? t) (application-term? x)
             (not (contains? res/nat-quoting-predicates pred))
             (nat/any-result-declarations? kb))
    (let [tax (reasoning/taxonomy kb)
          rs  (vec (declared kb x context))]
      (when (and (not (sx/quoting-functor? pred))
                 (not-any? #(tax/genl? tax % t context) rs))
        (nm/min-by-content-key identity (filterv (tax/disjointness-test tax t context) rs))))))

(defn- entailment-covers?
  "Does the entailing reading answer for the argument `arg` of an argument constraint?

  Under `*assertive-arg-types?*` an argument constraint derives the membership it names
  over a symbol argument (`constraint-entailments`), from a declaration written in the
  asking context or inherited by it.  A symbol believing a type separated from the
  declared one is then a clash between that derived membership and the held one, so its
  conviction is marked `:weighed?`: `assert` stores the sentence and the settle weighs the
  derived membership (docs/argtypes.md), and `try-assert` refuses it (`refuses-assert?`).

  Only the symbol arm is weighed.  A **value** carries its type in its syntax and an
  **application** is typed by its function's `result`; no membership can be derived of
  either, so for both the constraint reading is the only one there is."
  [arg]
  (and *assertive-arg-types?* (checkable-term? arg)))

(defn- minted-application-clash
  "How `assert` reads the argument `x`, a ground application of a reifiable function, where
  the `arg` declaration `d` demands `t` of it: nil when the reading does not apply,
  `::admitted` when `assert` admits the argument, or the result type the demand clashes with.
  Asked only under `*entry-mints?*`, the binding `check` reads a sentence under.

  `assert` mints the application before the checks run, and the constant holds the function's
  result types as memberships.  `check` does not mint, so it reads the result types in the
  constant's place: one that reaches `t` admits, one the taxonomy separates from `t` is the
  clash, any other admits (the entailment would mint `t`).  Applies under
  `*assertive-arg-types?*` where the declared type is in the hierarchy.  The consequences of
  minting `(t K)` beyond that one membership are not read.  A quoting predicate's or
  function's argument is a mention and returns nil."
  [kb tax pred x t context]
  (when (and *entry-mints?*
             *assertive-arg-types?*
             (not (contains? res/nat-quoting-predicates pred))
             (not (sx/quoting-functor? pred))
             (nat-read/reifiable-ground-nat? kb x)
             (mintable-type? kb t))
    (let [rs (vec (nat/result-types kb x))]
      (if (some #(tax/genl? tax % t context) rs)
        ::admitted
        (let [dj? (tax/disjointness-test tax t context)]
          (or (nm/min-by-content-key identity (filterv dj? rs))
              ::admitted))))))

(defn- arg-type-violation
  "The `:arg-type` violation of `arg` at position `n` under a demand for `t`, its message
  ending in `clause`.  `out` is `outside-declared-type?`'s answer: a separated type names
  the held type in `:disjoint-with`, `::denied` names the believed denial and marks the
  conviction `:denied?`, and under the entailing reading a separated type marks the
  conviction `:weighed?` (`entailment-covers?`)."
  [sentence arg t n out clause]
  (cond-> {:type :arg-type :sentence sentence :arg arg :expected t :position n
           ;; `pr-str`, so a convicted string reads as one — it prints the same as `str`
           ;; for every term that could already be convicted here
           :message (str "arg constraint: " (pr-str arg) " must be a " t
                         (cond
                           (= ::denied out)
                           (str " — " (pr-str (list 'not (list t arg))) " is believed")
                           (symbol? out) (str " — " arg " is a " out ", disjoint from " t))
                         clause)}
    (= ::denied out)          (assoc :denied? true)
    (symbol? out)             (assoc :disjoint-with out)
    (and (symbol? out) (entailment-covers? arg)) (assoc :weighed? true)))

(defn- first-refusing
  "The first violation of `vs` that is not `:weighed?`, else the first one: a weighed
  conviction that `assert` stores does not hide a later one that it refuses."
  [vs]
  (or (first (remove :weighed? vs)) (first vs)))

(defn- args-problem
  "First (arg pred n type) violation for a sentence, or nil, a `:weighed?` one only when
  no other convicts (`first-refusing`).  Uses genl transitivity; only constraints and type
  memberships visible from `context` count.  A **symbol** is convicted only by a type it
  believes that the taxonomy separates from the declared one.  A **value** is checked
  against the type in its syntax (`outside-declared-type?`).

  `decls` reads the declarations on `pred` and on every super-predicate `context` can see
  (`res/constraining-predicates`), since a stored sub-predicate fact answers every
  super-predicate query through the matcher.  An application is typed by its function's `result`
  (`convicting-result-type`); its inputs are checked by `application-input-problem`.  Under
  `*assertive-arg-types?*` the symbol arm is weighed (`entailment-covers?`).  Under
  `*entry-mints?*` a ground application of a reifiable function is read as the constant
  `assert` would mint (`minted-application-clash`).  `types` is the shared per-assert
  membership reader (`kb/membership-reader`), `decls` the shared declaration reader.  See
  docs/argtypes.md."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (symbol? pred)
      (first-refusing
       (for [m     (in-content-order (arg-rows decls as))
             :let  [b     (nth m 1)
                    n     (get b '?n)
                    t     (get b '?type)
                    arg   (arg-at as n)
                    ;; a reifiable application, read as the constant `assert` mints
                    clash (when arg (minted-application-clash kb tax pred arg t context))
                    ;; the application arm — nil for every argument that is not one
                    r     (when-not clash
                            (convicting-result-type kb nat/result-types pred arg t context))
                    out   (when (and arg (not clash) (not r))
                            (outside-declared-type? kb tax types arg t context))]
             :when (and arg (not= ::admitted clash) (or clash r out))]
         (if clash
           (let [minted (list t arg)]
             {:type :disjoint :sentence minted :types [t clash] :entailed-from sentence
              :message (str "arg constraint: " (pr-str sentence) " entails " (pr-str minted)
                            ", which cannot be admitted — disjointness violated: "
                            (pr-str arg) " cannot be both " t " and " clash)})
           (arg-type-violation sentence arg t n out
                               (str (when r (str " — " (first arg) " results in a " r))
                                    " (arg " n " of " pred
                                    (when-let [tp (get b '?m)] (str ", the type its arg " tp " names"))
                                    (when-let [tp (get b '?trigger)]
                                      (str ", because arg " tp " is " (pr-str (get b '?value))))
                                    (via-clause (declared-of m) pred) ")"))))))))

(defn- inter-args-problem
  "First `(interArg pred n T m U)` violation for a sentence, or nil.

  If argument `n` is a `T`, argument `m` must be a `U`.  The trigger side must be positively
  established: silence about argument `n`'s type is not evidence of a `T`, so an unknown
  trigger leaves the constraint dormant.  The target side is
  convicted as `args-problem` convicts a symbol: argument `m` believes a type the taxonomy
  separates from `U` (`separated-type`).  `decls` and `types` read what `context` sees, and
  the declaration descends the predicate hierarchy as `args-problem`'s does.

  One `count-with-functor` guards the declaration read, so a KB with no `interArg`
  declaration pays one count per assert.  Under `*assertive-arg-types?*` the conviction is
  `:weighed?` (`inter-arg-entailments`, `entailment-covers?`).  See docs/argtypes.md."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (and (symbol? pred)
               (convicts-symbols?)
               (kind-stored? decls 'interArg))
      (first
       (for [d       (in-content-order (decls 'interArg))
             :let  [b       (nth d 1)
                    n       (get b '?n)
                    t       (get b '?type)
                    m       (get b '?m)
                    u       (get b '?utype)
                    trigger (arg-at as n)
                    target  (arg-at as m)
                    sep     (when (and trigger target
                                       (checkable-term? trigger) (checkable-term? target)
                                       (symbol? t) (symbol? u)
                                       ;; the antecedent, established rather than merely unrefuted
                                       (kb/isa-among? (types trigger) t))
                              (separated-type kb tax types target u context))]
             :when sep]
         (cond-> {:type :inter-arg-type :sentence sentence :arg target :expected u :position m
                  :trigger trigger :trigger-type t :trigger-position n :disjoint-with sep
                  :message (str "arg constraint: " target " must be a " u " — " target " is a "
                                sep ", disjoint from " u " (arg " m " of " pred
                                (via-clause (declared-of d) pred)
                                ", because arg " n " is a " t ")")}
           *assertive-arg-types?* (assoc :weighed? true)))))))

(defn- separated-subtype
  "The reason a type `arg` the taxonomy separates from `t` fails a demand for a subtype of
  `t`, as `{:separated reason}` so `genl-violation` can weigh it."
  [arg t]
  {:separated (str arg " must be a subtype of " t " — " arg " is disjoint from " t)})

(defn- genl-violation
  "The `:arg-genl` violation of `arg` at position `n` under a demand for a subtype of `t`.
  `why` is the reason, a string or `separated-subtype`'s map; a separated one is
  `:weighed?` under the entailing reading, as `args-problem`'s symbol arm is
  (`entailment-covers?`)."
  [sentence arg t n why clause]
  (cond-> {:type :arg-genl :sentence sentence :arg arg :expected t :position n
           :message (str "arg constraint: " (if (map? why) (:separated why) why) clause)}
    (and (map? why) *assertive-arg-types?*) (assoc :weighed? true)))

(defn- genls-problem
  "First `(genlArg pred n type)` violation for a sentence, or nil.

  `genlArg` constrains the argument to be a **subtype** of the named type.  Constraints
  and the subtype test are context-scoped and descend the predicate hierarchy as `arg`'s
  do.  An application is typed by its function's `genlResult`, never by its `result`
  (`convicting-result-type`).

  Two floors precede the separation test.  The **global** floor convicts an individual (an
  argument outside the hierarchy that is not a reified NAT), because an individual can
  never acquire `genl` edges.  The floor is global because a reified NAT's minting edges
  land in `CxUniverse`, which a context wired outside the shipped topology cannot see.  The
  **scoped** floor excuses an argument with no visible path into the hierarchy.  Past both,
  only a type the taxonomy separates from the declared one convicts (`tax/disjointness-test`,
  scoped).  Under `*assertive-arg-types?*` the conviction is `:weighed?` (`genl-violation`;
  `constraint-entailments`)."
  [kb sentence context decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (symbol? pred)
      (first-refusing
       (for [d     (in-content-order (decls 'genlArg))
             :let  [b   (nth d 1)
                    n   (get b '?n)
                    t   (get b '?type)
                    arg (arg-at as n)
                    ;; the application arm — nil for every argument that is not one
                    r   (convicting-result-type kb nat/genl-result-types pred arg t context)
                    why (if r
                          (str (pr-str arg) " must be a subtype of " t " — "
                               (first arg) " results in a subtype of " r)
                          (when (and arg (checkable-term? arg) (symbol? t))
                            (cond
                              (not (tax/genl?-global tax arg 'thing))          ; global: the individual floor
                              (when (nm/individual? arg)
                                (str arg " is an individual, so it can never be a subtype of " t))

                              (not (tax/genl? tax arg 'thing context))  ; scoped: no visible evidence
                              nil                                       ; — open world excuses

                              ;; scoped: the writer's vantage
                              (and (convicts-symbols?) ((tax/disjointness-test tax t context) arg))
                              (separated-subtype arg t))))]
             :when why]
         (genl-violation sentence arg t n why
                         (str " (arg " n " of " pred (via-clause (declared-of d) pred) ")")))))))

;; ---- the covering argument constraints -----------------------------------
;; `argsGenl` types every accepted position, and `argAndRest` / `argAndRestGenl` every
;; position from a start onward (`args` is the `(argAndRest P 1 T)` its forward rule stores,
;; `sugar-spellings`): the tail of an unbounded-arity relation, where naming a largest finite
;; `arg` would make an unbounded relation look finite and leaving the later positions
;; undeclared would drop the contract silently.  Each form reuses its singular
;; twin's per-argument conviction.  Every position the sentence has is walked, including one
;; past a length its relation is bound to, which is held inert in `:out`
;; (`vaelii.impl.decide.arity`).  The declarations come through the same `decls` reader as
;; the singular forms.
;; declaration binds a sub-predicate's tuples for `args-problem`'s reason.

(defn- covering-declared?
  "Is any covering declaration of one of the `:props` `kinds` marked in the taxonomy?
  A `:props` map lookup per kind, not a predicate-extent read — so a KB with no covering
  declaration adds nothing to the firing read budget, where a per-functor
  `stored-count-with-functor` presence check would cost one predicate-extent read per
  assert for a feature the KB does not use.  Over-approximates like
  `inter-args-problem`'s index presence check:
  the mark is global, so a covering constraint on any predicate runs the scoped check for
  every assert, and the scoped `decls` read decides whose tuples it actually binds."
  [kb kinds]
  (let [tax (reasoning/taxonomy kb)]
    (boolean (some #(seq (tax/props tax %)) kinds))))

(defn- covering-triples
  "The covering declarations of the every-position kind `ek` (nil for none — the instance
  level has no every-position kind it queries, `sugar-spellings`) and the tail kind `rk`,
  read through the shared `decls` reader and merged into `[start type kind match]`
  entries in content order — start 1 for `ek`, the declared start for `rk`.  A tail
  declaration whose start is not a positive integer is dropped here rather than convicting
  from an ill-formed position; its own `(arg <rk> 2 positive_integer)` refuses it at the
  entry point, so a stored one is a torn record, not a live constraint.  Sorting keys the
  refusal on what the KB says, exactly as `in-content-order` does for the singular forms."
  [decls ek rk]
  (nm/sort-by-content-key
   #(nm/print-key (:sentence (nth (nth % 3) 2))) compare
   (concat (when ek (for [m (decls ek)] [1 (get (nth m 1) '?type) ek m]))
           (for [m     (decls rk)
                 :let  [b (nth m 1) s (get b '?start)]
                 :when (and (integer? s) (pos? s))]
             [s (get b '?type) rk m]))))

(defn- suffix-positions
  "The one-based positions from `start` to the last argument of the argument vector `as`
  — the walk every tail constraint makes, the covering forms and the homogeneity forms
  alike.  Bounded by the arguments the sentence has."
  [as start]
  (range start (inc (count as))))

(defn- covering-clause
  "How a covering refusal names the position it convicts: `argsGenl, position N` for the
  every-position form, `argAndRest from M, position N` for a tail form — an `args`
  declaration's refusal among them, naming the twin its forward rule stores."
  [kind start pos]
  (if (= 'argsGenl kind)
    (str kind ", position " pos)
    (str kind " from " start ", position " pos)))

(defn- covering-args-problem
  "First `(argAndRest R n T)` violation for a sentence, or nil.  Types every position
  from `n` onward as an **instance** of `T`,
  reusing `args-problem`'s per-argument conviction — `convicting-result-type` for an
  application, `outside-declared-type?` for a symbol or value, and weighing the symbol arm
  under the toggle.  Conjunctive with a singular `(arg R n T)`:
  both are read, neither overrides.  An `(args R T)` is read as the `(argAndRest R 1 T)`
  its forward rule stores (`sugar-spellings`), and the refusal names that twin.

  Behind the O(1) presence check `inter-args-problem` is, and for the same reason:
  nothing declares a covering constraint yet and this runs on every assert."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (and (symbol? pred)
               (covering-declared? kb [:declares-arg-and-rest-isa]))
      (first-refusing
       (for [[start t kind decl] (covering-triples decls nil 'argAndRest)
             pos   (suffix-positions as start)
             :let  [arg (arg-at as pos)
                    r   (convicting-result-type kb nat/result-types pred arg t context)
                    out (when (and arg (not r)) (outside-declared-type? kb tax types arg t context))]
             :when (and arg (or r out))]
         (arg-type-violation sentence arg t pos out
                             (str (when r (str " — " (first arg) " results in a " r))
                                  " (" (covering-clause kind start pos) " of " pred
                                  (via-clause (declared-of decl) pred) ")")))))))

(defn- covering-genls-problem
  "First `(argsGenl R T)` / `(argAndRestGenl R n T)` violation for a sentence, or nil.  The
  subtype twin of `covering-args-problem`: every admitted position (or every one from `n`
  onward) must name a subtype of `T`, with `genls-problem`'s per-argument reading
  (`genlResult` for an application; the global individual floor, the scoped excuse and the
  scoped separation test for a symbol).  Conjunctive with a singular `(genlArg R n T)`.  The
  individual floor is global (`tax/genl?-global`, E17_ALLOW) and the separation test is
  weighed under the entailing reading."
  [kb sentence context decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (and (symbol? pred)
               (covering-declared? kb [:declares-args-genl :declares-arg-and-rest-genl]))
      (first-refusing
       (for [[start t kind decl] (covering-triples decls 'argsGenl 'argAndRestGenl)
             pos   (suffix-positions as start)
             :let  [arg (arg-at as pos)
                    r   (convicting-result-type kb nat/genl-result-types pred arg t context)
                    why (if r
                          (str (pr-str arg) " must be a subtype of " t " — "
                               (first arg) " results in a subtype of " r)
                          (when (and arg (checkable-term? arg) (symbol? t))
                            (cond
                              (not (tax/genl?-global tax arg 'thing))
                              (when (nm/individual? arg)
                                (str arg " is an individual, so it can never be a subtype of " t))

                              (not (tax/genl? tax arg 'thing context)) nil

                              (and (convicts-symbols?) ((tax/disjointness-test tax t context) arg))
                              (separated-subtype arg t))))]
             :when why]
         (genl-violation sentence arg t pos why
                         (str " (" (covering-clause kind start pos)
                              " of " pred (via-clause (declared-of decl) pred) ")")))))))

;; ---- the homogeneity constraints -----------------------------------------
;; `interArg` demands a type at one position once another position holds a type.
;; `interArgs` / `interArgAndRest` demand ONE type of a whole suffix — every position, or
;; every position from a start onward — once any argument in that suffix holds it.  The
;; type is the trigger and the target at once, and the reading of each side is
;; `inter-args-problem`'s: the trigger must be positively established, the target is
;; convicted by a separated type.  The walk is over the positions the sentence has, for the reason
;; the covering constraints give above.

(defn- homogeneity-declarations
  "The `interArgs` / `interArgAndRest` declarations binding a sentence's tuples, as
  `[start type via]` entries in content order — start 1 for `interArgs`, the declared
  start for `interArgAndRest` — with `via` the predicate the declaration is written of.

  **One entry per constraint, whichever spelling states it.**  core.txt's two forward rules
  derive `(interArgAndRest R 1 T)` from `(interArgs R T)` and `(interArgs R T)` from
  `(interArgAndRest R 1 T)`, so a KB that states either spelling holds both, and a KB
  without those rules holds the one it was told.  The entries are deduplicated on
  `[start type via]` and sorted on a key that spells each of them as `interArgAndRest`, so
  a sentence draws the same refusal whichever spelling arrived, and a stated declaration
  with its derived twin convicts once.  A start that is not a positive integer is dropped,
  as `covering-triples` drops one: `(arg interArgAndRest 2 positive_integer)` refuses it at
  the entry point, so a stored one is a torn record rather than a live constraint."
  [decls]
  (->> (concat (for [m (decls 'interArgs)]
                 [1 (get (nth m 1) '?type) (declared-of m)])
               (for [m     (decls 'interArgAndRest)
                     :let  [b (nth m 1) s (get b '?start)]
                     :when (and (integer? s) (pos? s))]
                 [s (get b '?type) (declared-of m)]))
       distinct
       (nm/sort-by-content-key (fn [[s t via]] (nm/print-key (list 'interArgAndRest via s t)))
                               compare)))

(defn- homogeneity-clause
  "How a homogeneity refusal names the declaration: `interArgs` for start 1, which is
  what both spellings state there, and `interArgAndRest from N` for a later start."
  [start]
  (if (= 1 start) "interArgs" (str "interArgAndRest from " start)))

(defn- inter-args-homogeneity-problem
  "First `(interArgs R T)` / `(interArgAndRest R n T)` violation for a sentence, or nil.

  Per declaration, one pass over the suffix: the first position whose argument is positively
  established as a `T` is the trigger, and the first position whose argument believes a type
  the taxonomy separates from `T` is the target.  A suffix with no trigger is unconstrained.
  Positions below the start are never read.  A symbol is typed by `types`; a value or a
  compound is neither trigger nor target.

  Under `*assertive-arg-types?*` the conviction is `:weighed?` once a trigger holds
  (`homogeneity-entailments`, `entailment-covers?`).  The taxonomy `:props` presence check
  `covering-declared?` guards it, so a KB with no homogeneity constraint pays two map
  lookups per assert."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (and (symbol? pred)
               (convicts-symbols?)
               (covering-declared? kb [:declares-inter-args-isa
                                       :declares-inter-arg-and-rest-isa]))
      (let [holds? (fn [t p] (let [x (arg-at as p)]
                               (and (checkable-term? x)
                                    (kb/isa-among? (types x) t))))
            fails  (fn [t p] (let [x (arg-at as p)]
                               (when (checkable-term? x)
                                 (separated-type kb tax types x t context))))]
        (first
         (for [[start t via] (homogeneity-declarations decls)
               :when (symbol? t)
               :let  [suffix (suffix-positions as start)
                      n      (first (filter #(holds? t %) suffix))]
               :when n
               :let  [m (first (filter #(fails t %) suffix))]
               :when m
               :let  [target (arg-at as m)
                      sep    (fails t m)]]
           (cond-> {:type :inter-arg-type :sentence sentence :arg target :expected t :position m
                    :trigger (arg-at as n) :trigger-type t :trigger-position n :disjoint-with sep
                    :message (str "arg constraint: " target " must be a " t " — " target " is a "
                                  sep ", disjoint from " t " ("
                                  (homogeneity-clause start) ", position " m " of " pred
                                  (via-clause via pred)
                                  ", because position " n " is a " t ")")}
             *assertive-arg-types?* (assoc :weighed? true))))))))

(defn- compound-kind-against
  "The expression kind of the compound `arg` (`provers/shape-kinds`) that the taxonomy
  separates from `t` as seen from `context`, or nil.  Only a separation convicts: the
  spelling leaves `(R a)` at `non_atomic_expression`, which reaches neither
  `non_atomic_term` nor `formula`, so a kind failing to reach `t` is no conviction."
  [tax arg t context]
  (when (and (sequential? arg) (symbol? t) (not (sx/variable? t)))
    (let [sep? (tax/disjointness-test tax t context)]
      (first (filter sep? (sort-by nm/name-key (provers/shape-kinds arg)))))))

(defn- quoted-outside?
  "Does the argument `arg`, taken as a term, fail the `(quotedArg P n t)` demand, as seen
  from `context`: a value or a symbol provably outside `t` (`value-outside?`), a
  syntactic type (`syntactic-type?`), or a compound one of whose expression kinds the
  taxonomy separates from `t` (`compound-kind-against`)?"
  [kb tax arg t context]
  (let [ks (value-kinds arg)]
    (boolean (and (some? arg) (symbol? t)
                  (if (value-kind arg)
                    (and (not (contains? ks t))
                         (syntactic-type? tax t context)
                         (value-outside? kb tax arg ks t context))
                    (compound-kind-against tax arg t context))))))

(defn- quoted-declarations
  "The `quotedArg` and `quotedArgAndRest` declarations `decls` reads, merged into
  `[start tail? type match]` entries in content order, as `covering-triples` merges the
  covering forms: a `quotedArg` types its one position, a `quotedArgAndRest` its start
  and every later one.  A tail declaration whose start is not a positive integer is
  dropped, its own `(arg quotedArgAndRest 2 positive_integer)` refusing it at the entry
  point."
  [decls]
  (nm/sort-by-content-key
   #(nm/print-key (:sentence (nth (nth % 3) 2))) compare
   (concat (for [m (decls 'quotedArg)]
             [(get (nth m 1) '?n) false (get (nth m 1) '?type) m])
           (for [m     (decls 'quotedArgAndRest)
                 :let  [b (nth m 1) s (get b '?start)]
                 :when (and (integer? s) (pos? s))]
             [s true (get b '?type) m]))))

(defn- quoted-declared?
  "Is any `quotedArg` or `quotedArgAndRest` declaration stored — the presence check the
  mention arms stand behind.  `quotedArg` by the O(1) count `kind-stored?` reads, and
  `quotedArgAndRest` by its `:declares-quoted-arg-and-rest` mark (`covering-declared?`), a
  `:props` lookup the declaration's own arms keep as it arrives and leaves: a second
  count read here would cost every assert of every KB one predicate-extent read for a
  form the KB does not use.  Global, as both presence checks are; the scoped `decls`
  read decides whose tuples a declaration binds and whether the context sees it."
  [kb decls]
  (or (kind-stored? decls 'quotedArg)
      (covering-declared? kb [:declares-quoted-arg-and-rest])))

(defn- args-quoted-problem
  "First `(quotedArg pred n type)` or `(quotedArgAndRest pred n type)` violation for a
  sentence, or nil.  The tail form reads every position from `n` to the last.

  The mention twin of `args-problem`: it types the argument as a term, by what the value
  decides (`value-kinds`), through genl against the declared syntactic type.
  `(quotedArg name_of_guy 1 string)` refuses `(name_of_guy 5)`.  A compound is convicted
  only where its expression kind (`compound-kind-against`) is separated from the declared
  type.  `value-kinds` and not `value-kind`, so a sign-refined integer such as
  `positive_integer` compares the right way round.  One `count-with-functor` guards the
  scoped read, as in `inter-args-problem`.  See docs/argtypes.md, \"The quoted twin\"."
  [kb sentence context _types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        tax  (reasoning/taxonomy kb)]
    (when (and (symbol? pred)
               (quoted-declared? kb decls))
      (first
       (for [[start tail? t d] (quoted-declarations decls)
             n     (if tail? (suffix-positions as start) [start])
             :let  [arg (arg-at as n)
                    lit (value-kind arg)
                    ks  (if lit (value-kinds arg) (provers/shape-kinds arg))]
             :when (quoted-outside? kb tax arg t context)]
         {:type :quoted-arg-type :sentence sentence :arg arg :expected t :position n
          ;; the value types when the refinement is what failed, the bare EDN kind
          ;; otherwise: "it is a integer" says nothing useful about -5 refused a
          ;; positive_integer, where the kind alone is the whole answer for "Bob"
          ;; refused a number
          :message (str "quoted-arg constraint: " arg " must be a " t " as a term — it is a "
                        (if (= ks #{lit}) (str lit) (str/join " / " (sort ks)))
                        (when-not lit
                          (str ", and " (compound-kind-against tax arg t context)
                               " is disjoint from " t))
                        " (" (when tail? (str "quotedArgAndRest from " start ", "))
                        "arg " n " of " pred (via-clause (declared-of d) pred) ")")})))))

;; ---- the inputs of a function application ---------------------------------
;; The arms above read the declarations of the sentence's own relation, and an
;; application sitting in one of its positions is typed there by its function's
;; `result` — what the application *denotes*.  That says nothing about what is written
;; *inside* it: `(arg InputGapFn 1 integer)` constrains the input of every application
;; of `InputGapFn`, and `(observes (InputGapFn "x"))` violates it whatever the result
;; reading concludes.  So the argument arms run a second time, one level in, with the
;; function standing where the predicate stood.  Both readings run; neither replaces
;; the other.

(defn- mentioned-position
  "A test of the positions of the relation `decls` reads that a visible `quotedArg` or
  `quotedArgAndRest` declaration types — the positions holding a **mention** of the term
  written there rather than a use of it.  Through `decls` with no count check of its own:
  the reader memoizes the kind, so `args-quoted-problem`'s read of it over the same
  relation is the one read."
  [decls]
  (let [at   (into #{} (map #(get (nth % 1) '?n)) (decls 'quotedArg))
        from (some->> (decls 'quotedArgAndRest)
                      (keep #(let [s (get (nth % 1) '?start)] (when (and (integer? s) (pos? s)) s)))
                      seq (apply min))]
    (fn [n] (or (contains? at n) (and from (>= n from))))))

(defn quoted-positions
  "A test of the positions of `pred` a `quotedArg` or `quotedArgAndRest` declaration
  visible from `context` types (`mentioned-position`), behind `quoted-declared?`: false
  of every position where neither is stored."
  [kb pred context]
  (let [decls (declaration-reader kb pred context)]
    (if (and (symbol? pred) (not (sx/variable? pred))
             (quoted-declared? kb decls))
      (mentioned-position decls)
      (constantly false))))

(defn- formula-head?
  "Does the compound `x`, written in an argument position, have a head the KB knows as a
  predicate — is it a `predication`, the other half of `non_atomic_expression`
  (core.txt), rather than a function applied to terms?  A formula written as an argument is
  a sentence about its predicate's tuples, which that predicate's declarations do not
  type from here.  A head the KB has not classified is read as a function: its
  declarations are what it has, and a head with none convicts nothing.

  A membership read, so `nested-input-problem` asks it only of an application something
  inside convicted: the common application convicts nothing, and asking first would put
  a read on every assert that carries a compound (`assert_cost_test`'s compound
  workload)."
  [types x]
  (kb/isa-among? (types (first x)) 'predicate))

(defn- nested-input-problem
  "The first violation of a function's own argument declarations by an input written
  inside `sentence`'s head application or used arguments, at any depth, or nil.  The
  violation is the arm's own, so its `:sentence` is the innermost application whose input
  failed.

  No membership is derived from a nested input: no index finds the applications of a
  function inside stored facts, so a derivation would depend on arrival order.  Under the
  entailing reading a nested symbol's conviction is `:weighed?` (`entailment-covers?`).  A
  connective's argument and a compound with a known predicate head are formulas
  (`formula-head?`) and convict nothing.  A position typed by `quotedArg`, a quoting
  predicate's argument (`res/nat-quoting-predicates`) and a quoting function's argument
  (`sx/quoting-functors`) are mentions and are not descended into, though a quoting
  function's own declarations are still read over its application.  A sentence with no
  compound argument or head reads nothing."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (nm/args sentence)
        hd   (when (application-term? pred) [[0 pred]])]
    (when (and (or hd (symbol? pred))
               (not (contains? provers/formula-heads pred))
               (or hd (some application-term? as))
               (not (contains? res/nat-quoting-predicates pred))
               (not (sx/quoting-functor? pred)))
      (let [mentioned? (mentioned-position decls)]
        (first-refusing
         (for [[n x] (concat hd (map-indexed (fn [i a] [(inc i) a]) as))
               :when (and (application-term? x)
                          (not (contains? provers/formula-heads (first x)))
                          (not (mentioned? n)))
               :let  [ds (declaration-reader kb (first x) context (decls ::counts nil))
                      p  (first-refusing
                          (keep #(%)
                                [#(args-problem kb x context types ds)
                                 #(inter-args-problem kb x context types ds)
                                 #(inter-args-homogeneity-problem kb x context types ds)
                                 #(genls-problem kb x context ds)
                                 #(covering-args-problem kb x context types ds)
                                 #(covering-genls-problem kb x context ds)
                                 #(args-quoted-problem kb x context types ds)
                                 #(nested-input-problem kb x context types ds)]))]
               :when (and p (not (formula-head? types x)))]
           p))))))

(defn- application-input-problem
  "First violation of a function's argument declarations inside `sentence`'s arguments,
  or nil — `nested-input-problem` reported against the sentence being checked.

  The arm's `:type`, `:arg`, `:expected` and `:position` are kept, so a caller reads a
  nested `:arg-type` exactly as it reads a top-level one.  `:position` is the position in the application's function, and
  `:application` names that application; the message says where it sits."
  [kb sentence context types decls]
  (when-let [p (nested-input-problem kb sentence context types decls)]
    (assoc p
           :sentence sentence
           :application (:sentence p)
           :message (str (:message p) ", inside " (pr-str (:sentence p))))))

;; ---- the argument constraints, checked against each other ----------------

(def ^:private arg-constraint-kinds
  "The two **unconditional** argument constraints, the ones `declaration-problem` reads
  as `(kind P n T)`.

  `interArg` is not here and has its own arm.  It is written at a different arity and
  names two positions, so it fits neither the `(= 3 (nm/arity …))` test — forcing it in
  would put that difference inside every reader of this set."
  '#{arg genlArg})

(defn- unbounded-arity?
  "Is `pred` declared `unbounded_arity`, from the vantage `types` reads with?

  The escape the whole arity family turns on, spelled once so every arm reads it the same
  way: off the predicate's own memberships, so a mark reached through a `genl` edge
  between collections releases exactly as a directly asserted one does."
  [types pred]
  (kb/isa-among? (types pred) 'unbounded_arity))

(defn- handle-namings
  "The handles of the matches that literally *say* `target`, in content order, else a
  content-ordered choice among the matches that merely entail it.

  `res/matches-visible` is type-aware and promises the answer set, not an order.  Taking the
  first match would let retrieval order decide which pair `contradictions` reports
  (`clash_oracle_test` under `VAELII_HIER=0`).  Both arms are therefore content-ordered,
  exact matches first.  The key is the sentence and its context, since one sentence stated
  in two visible contexts is two exact matches.  Never the handle.

  Every exact match is named, because each is its own stored claim and forms its own pair
  with whatever contradicts it.  The entailing arm names one."
  [matches target]
  (let [sen   (fn [m] (:sentence (nth m 2)))
        ;; `nm/print-key`, and built once per match rather than once per comparison: the
        ;; second arm names ONE handle out of a `res/matches-visible` answer *set*, so a
        ;; key an ambient `*print-length*` collapsed would decide the refusal on
        ;; enumeration order — which is the handle order this key exists to keep out
        order (fn [m] (nm/print-key [(sen m) (:context (nth m 2))]))
        named (fn [ms] (map first (nm/sort-by-content-key order compare ms)))
        exact (seq (filter #(= target (sen %)) matches))]
    (if exact
      (named exact)
      (take 1 (named matches)))))

(defn- clash-members
  "The stored sentexes of `handles` as `{:handle :sentence :context}`, in content order:
  the members a declaration clash names in `:clashes-with`."
  [kb handles]
  (->> handles
       (keep #(when-let [s (p/get-sentex (:records kb) %)]
                {:handle % :sentence (sx/sentence-of s) :context (:context s)}))
       (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)]) compare)
       vec))

(defn- arg-position-problem
  "A declaration constraining a position `pred` does not have — `(arg parentOf 5
  animal)` where `parentOf` is declared binary — or nil.  The length is
  `arity/relation-length`'s, own or inherited, and a predicate with no bound length is
  unconstrained.  An `unbounded_arity` mark on `pred`'s own memberships
  (`unbounded-arity?`) releases every position: its tuples reach any length from its
  declared one upward.  `:via` names the predicate the length was read off, and
  `:clashes-with` the bindings stating it.  `assert` stores such a declaration and the
  length strands it; `try-assert` refuses it (docs/taxonomy.md, \"A declaration the arity
  strands\")."
  [kb f pred n types]
  (when (and (integer? n) (pos? n))
    (when-let [{declared :exact via :via grounds :grounds} (arity/relation-length kb pred true)]
      ;; the position the predicate does not have is the one the shared decision reads as
      ;; certainly-not-admitted — the same function `provers/AdmitsArgnumProver` answers, so
      ;; a position this arm convicts is one `(admitsArgnum pred n)` does not prove
      (when (false? (provers/admits-position? (unbounded-arity? types pred) declared n))
        {:type :arg-position :predicate pred
         :position n :arity declared :via via
         :clashes-with (clash-members kb grounds)
         :message (str f " constrains argument " n " of " pred ", which "
                       (arity-binding-clause pred via declared))}))))

(defn- declared-positions
  "The positions the declaration `chk` names on its predicate, or nil when `chk` is not
  one: one for `arg` and `genlArg`, two for `interArg`, `interArgEqual` and `argArg`,
  and the projected one for `arg1` through `arg5`."
  [chk]
  (let [[f pred n _ m] chk
        k (nm/arity chk)]
    (when (symbol? pred)
      (cond
        (and (sx/arg-projections f) (= 2 k))              [(sx/arg-projections f)]
        (and (= 'interArg f) (= 5 k))                     [n m]
        (and (= 'interArgEqual f) (= 5 k))                [n (nth chk 4)]
        (and (= 'argArg f) (= 3 k))                       [n (nth chk 3)]
        (and (contains? arg-constraint-kinds f) (= 3 k)) [n]))))

(defn- position-problem
  "The first `arg-position-problem` among the positions the declaration `chk` names
  (`declared-positions`), carrying `chk` as `:sentence`, or nil."
  [kb chk types]
  (let [[f pred] chk]
    (some-> (some #(arg-position-problem kb f pred % types) (declared-positions chk))
            (assoc :sentence chk))))

(defn- declaration-problem
  "A problem an `arg` / `genlArg` / `interArg` / `interArgEqual` / `argArg` declaration,
  or an `arg1`…`arg5` projection, forms with what the KB says about its predicate, or nil:

  * a position the predicate does not have (`position-problem`);
  * a `genlArg` on an `instance_relation_predicate` (`:arg-constraint-kind`), whose
    arguments are individuals and never subtypes, naming the memberships in
    `:clashes-with`.

  Both read stored content, so `assert` stores the declaration and `try-assert` refuses
  it (`declaration-kinds`).  `arg` on a `type_relation_predicate` is not a problem, and
  neither is `arg` beside `genlArg` on one position (docs/taxonomy.md, \"The declarations
  are checked against each other\")."
  [kb sentence context types]
  (or (position-problem kb sentence types)
      (let [[f pred n] sentence]
        (when (and (= 'genlArg f) (= 3 (nm/arity sentence)) (symbol? pred) (integer? n) (pos? n))
          (when-let [ms (seq (res/matches-visible kb (list 'instance_relation_predicate pred) context))]
            {:type :arg-constraint-kind :sentence sentence :predicate pred
             :clashes-with (clash-members kb (map first ms))
             :message (str pred " is declared instance_relation_predicate, so its arguments are"
                           " constrained with arg, not genlArg")})))))

;; ---- the three violations that name an opposing sentex -------------------
;; Disjointness, functionality and asymmetry each convict by pointing at another believed
;; sentex the incoming one cannot coexist with, a pair that `settle` arbitrates.  Each
;; carries the opposing handle and the entry point stores the sentence (docs/nmtms.md).
;; An argument constraint is convicted by the absence of a path, an open-world judgement
;; with no second member to weigh, so it stays a refusal.  `arity` is a nogood the settle
;; places (`vaelii.impl.decide`).

(def arbitrable-kinds
  "The definitional violations that name **other believed sentexes** rather than a
  malformed sentence, so `settle` can arbitrate them like any other contradiction."
  #{:disjoint :diachronic :functional :asymmetric :anti-transitive :cover})

(defn opposing-handles
  "The believed sentexes a violation is *against*, as a vector of handles — empty when
  it names none.

  Two spellings, one reading.  The pairwise kinds name a single opposing sentex in
  `:opposing-handle` and always did; `:anti-transitive` convicts a two-step chain and the
  direct step **together**, so it names both other members in `:opposing-handles` (the
  nogood is a triple, not a pair — docs/nmtms.md).  Every consumer that weighs a
  violation against what it opposes reads this rather than either key, so a kind naming
  two is weighed exactly as one naming one is, and the published `:opposing-handle` on
  the three older kinds is left where callers already read it."
  [v]
  (cond
    (seq (:opposing-handles v)) (filterv integer? (:opposing-handles v))
    (integer? (:opposing-handle v)) [(:opposing-handle v)]
    :else []))

(defn arbitrable?
  "Can `settle` arbitrate this violation instead of the caller refusing it — does it
  name opposing believed sentexes to form a nogood with?"
  [v]
  (boolean (and v (contains? arbitrable-kinds (:type v))
                (seq (opposing-handles v)))))

(def ^:private declaration-kinds
  "The violations `declaration-problem` convicts a declaration of by reading stored
  content.  `assert` stores the declaration in every arrival order, and `try-assert`
  refuses it."
  #{:arg-position :arg-constraint-kind})

(defn refuses-assert?
  "Does violation `v` refuse its sentence at the write entry point?  True unless `v` is
  arbitrable (`arbitrable?`), `:weighed?` or one of `declaration-kinds`.  A clash naming
  the other believed members of its nogood is stored, and `settle` decides it and reports
  it when every member is `:monotonic`.  An argument conviction the entailing reading
  draws a membership for is stored, and the settle weighs that membership
  (`entailment-covers?`).  A declaration a stored length strands is stored and constrains
  nothing.  A malformed sentence, any other argument conviction and a clash naming no
  stored member refuse (docs/nmtms.md, \"What a refusal may rest on\").  A fact's own
  argument conviction does not refuse at `assert`: `constraint-checks` stores the fact and
  holds it inert (`fact-refuses?`)."
  [v]
  (boolean (and v (not (arbitrable? v)) (not (:weighed? v))
                (not (contains? declaration-kinds (:type v))))))

(defn- entry-refuses?
  "Does violation `v` refuse its sentence at the write entry point under
  `*refuse-clashes?*`?"
  [v]
  (if *refuse-clashes?* (some? v) (refuses-assert? v)))

(def ^:private argument-conviction-kinds
  "The violations that convict an argument of its declared type: under `*refuse-clashes?*`
  each is a definitional clash (`refusal`), and under `assert` the fact is stored and held
  inert unless the entailing reading weighs it (`held-inert?`)."
  #{:arg-type :arg-genl :inter-arg-type :quoted-arg-type})

(defn- held-inert?
  "Is `v` an argument conviction `assert` stores and holds inert: one of
  `argument-conviction-kinds` that the entailing reading does not weigh?"
  [v]
  (boolean (and v (contains? argument-conviction-kinds (:type v)) (not (:weighed? v)))))

(defn- fact-refuses?
  "Does violation `v` refuse a fact at `assert`: `entry-refuses?`, less the argument
  convictions `assert` holds inert (`held-inert?`).  Under `*refuse-clashes?*` every
  violation refuses."
  [v]
  (and (entry-refuses? v) (or *refuse-clashes?* (not (held-inert? v)))))

(defn- membership-handles-led
  "`membership-handles`' small side: lead from `x`'s own argument-1 postings and test each
  up via `genl?` (t'' ⊑ t ⟺ t'' ∈ specs(t), see `kb/memberships`), where `matches-visible`
  walks `specs(t)` down, which is unbounded for a broad t.  The candidate set, the filters
  (IN, stored in a context `context` sees, `exc/without-excepted`, `res/without-retired`) and `handle-namings` equal what
  `matches-visible` feeds, so the answer set is identical.  `res/*lead-side*` can force the
  `matches-visible` reference that the two oracles compare against.

  The exact postings are read first, by their own trie path under every context, and the
  term's postings only when none survives the filters, since `handle-namings` names the
  entailing matches only when no exact one survives."
  [kb t x context]
  (let [recs   (:records kb)
        tms    (reasoning/tms kb)
        tax    (reasoning/taxonomy kb)
        target (list t x)
        up     (when-not (sx/variable? context) (tax/context-up tax context))
        vis?   (if up #(contains? up %) (constantly true))
        cand   (fn [h]
                 (when-let [s (p/get-sentex recs h)]
                   (when (and (jtms/in? tms (:id s)) (vis? (:context s)))
                     (let [sen (:sentence s)]
                       (when (and (= 1 (nm/arity sen))
                                  (= x (first (nm/args sen)))
                                  (not (sx/exceptWhen-meta? sen)))
                         s)))))
        kept   #(->> % (exc/without-excepted kb context) (res/without-retired kb context))
        said   (keep #(when (= target (:sentence %)) [(:id %) nil %]))
        ;; the exact memberships by their own path, then by the postings when none
        ;; survives, which is when the postings are read anyway
        by-path (when (sx/plain-symbol? x)
                  (kept (sequence (comp (distinct) (keep cand) said)
                                  (reads/as-stored-at-path (:index kb)
                                                           (sx/path (sx/sentex target '?c))))))
        cands  (delay (into [] (keep cand) (reads/as-stored-with-arg-global (:index kb) 1 x)))
        exact  (if (seq by-path) by-path (kept (sequence said @cands)))]
    (handle-namings
     (if (seq exact)
       exact
       (kept (keep (fn [s]
                     (let [t'' (nm/functor (:sentence s))]
                       ;; a walk, not the closure: every type `x` holds is tested, and a
                       ;; closure read builds the supertype closure of each
                       (when (or (= t'' t) (tax/genl? tax t'' t context))
                         [(:id s) nil s])))
                   @cands)))
     target)))

(defn- membership-handles
  "The handles of the `(t x)` sentexes believed at `context`, the sentexes a
  disjointness clash is *with*.  Asked only once a clash has been found.

  Every exact membership when one is stored, and a content-ordered choice among the
  entailing ones when none is.  `matches-visible` is type-aware and unordered, so taking its
  first match would let `VAELII_HIER` change which pair is reported (`clash_oracle_test`).
  `handle-namings` states the rule.  `res/*lead-side*` picks the route to the same set:
  `:scoped` runs the `matches-visible` reference, anything else leads from the term's own
  postings (`membership-handles-led`)."
  [kb t x context]
  (if (= :scoped res/*lead-side*)
    (handle-namings (res/matches-visible kb (list t x) context) (list t x))
    (membership-handles-led kb t x context)))

(defn- disjoint-problems
  "A type membership (T X) where X already holds a type the taxonomy proves disjoint
  from T, as a violation map, or nil.  Fully scoped to the asserting context: the
  memberships, the declaration and the genl edges it closes under must be visible from
  `context`.  X is any term, so a `disjoint_metatype` separates predicates.  A `diachronicallyDisjoint` pair convicts only where the two contexts cover times that meet (`nat/times-meet?`).

  `:opposing-handle` is the conflicting membership's handle, which `settle` weighs against.
  Every clash is returned, one pair per opposing sentex and not per opposing type, since the
  same membership stated in two visible contexts is two claims.  `disjoint-problem` takes the
  first, for the refusal path.  Taking the first here would key the reported pair on handle
  order."
  [kb sentence context types]
  (when (= 1 (nm/arity sentence))
    (let [t       (nm/functor sentence)
          x       (first (nm/args sentence))
          tax     (reasoning/taxonomy kb)
          cls     (res/holding-class kb)
          ok?     (clashes/monotonic-climb-test tax cls context)
          sep     (and (checkable-term? x) (tax/separation-test tax t context))
          dtest   (and (checkable-term? x) (tax/diachronic-test tax t context))
          plain   (when sep
                    (fn [t'] (and (sep t')
                                  (seq (clashes/strict-separating-keys tax t t' context ok?)))))
          dia     (when dtest
                    (fn [t'] (and (dtest t')
                                  (not (and plain (plain t')))
                                  (seq (clashes/strict-diachronic-keys tax t t' context ok?)))))]
      ;; one question, asked of each type the term holds, with `t` and the context fixed.
      ;; A `t` no declaration reaches reads none of the term's types, and neither does a
      ;; kept term none of whose separated types answers (`membership/reached-types`).
      (seq
       (concat
        (when (and plain (not (some->> (membership/reached-types kb x) (not-any? plain))))
          (for [t' (:types (types x))
                :when (plain t')
                h    (membership-handles kb t' x context)]
            {:type :disjoint :sentence sentence :types [t t']
             :opposing-handle h
             :message (str "disjointness violated: " x " cannot be both "
                           t " and " t')}))
        (when dia
          (let [recs (:records kb)]
            (for [t' (:types (types x))
                  :when (and (dia t') (not (and plain (plain t'))))
                  h    (membership-handles kb t' x context)
                  :let [sx (p/get-sentex recs h)]
                  :when (and sx (nat/times-meet? kb context (:context sx) context))]
              {:type :diachronic :sentence sentence :types [t t']
               :opposing-handle h
               :message (str "diachronic disjointness violated: " x " cannot be both "
                             t " and " t' " at once")}))))))))

(defn- literal-derivable?
  "Does the level-6 prover registry answer `lit` in `context`?  `conjunction-derivable?`
  for one conjunct with no bindings, without the conjunction planner: the same canonized
  literal through `solve-goal`."
  [kb lit context]
  (boolean (seq (provers/solve-goal kb (sx/canon lit) context))))

(defn- unary-membership
  "`[x t positive?]` for a unary membership or its denial of plain symbols, else nil."
  [sentence]
  (let [neg? (sx/negation? sentence)
        b    (if neg? (second sentence) sentence)]
    (when (and (seq? b) (= 2 (count b))
               (sx/plain-symbol? (first b)) (not= 'not (first b))
               (sx/plain-symbol? (second b)))
      [(second b) (first b) (not neg?)])))

(defn- believed-membership-entries
  "The believed memberships and denials of `x` at `context`, as
  `{:pos [[handle type sentence context] …] :neg [[handle type sentence context] …]}`,
  each in content order and neither spelling `context` has retired."
  [kb x context]
  (let [recs (:records kb)
        tax  (reasoning/taxonomy kb)
        up   (tax/context-up tax context)
        hs   (->> (reads/as-stored-unary-with-arg-global (:index kb) x)
                  (keep (fn [h] (when-let [sx (p/get-sentex recs h)] [h nil sx])))
                  (res/without-retired kb context)
                  (nm/sort-by-content-key
                   (fn [[_ _ sx]] (nm/print-key [(:sentence sx) (:context sx)]))
                   nm/compare-form))]
    (reduce (fn [acc [h _ sx]]
              (if (and (res/believed-at? kb h context) (contains? up (:context sx)))
                (if-let [[x' t pos] (unary-membership (:sentence sx))]
                  (if (= x x')
                    (update acc (if pos :pos :neg) conj
                            [h t (:sentence sx) (:context sx)])
                    acc)
                  acc)
                acc))
            {:pos [] :neg []}
            hs)))

(defn- cover-problem
  "The first refuted cover, as a violation map, when `keep?` accepts it, else nil: a cover
  every one of whose parts is denied of a term the whole holds.  The check is asked of the
  membership `(W X)` or a negation `(not (A X))`; `:opposing-handles` names every other
  stored member of the nogood except the declaration, in content order.  The sentence under
  assertion is one of the term's entries.  `membership/cover-deniers` reads each part's
  deniers under the monotonic soundness rule, the climb to the whole included; a member
  set a `:disjoint` or `:supertype` nogood already holds is that nogood.  Parts are proved
  in order, only up to the first refuted kept cover; a refusal path keeps only a cover
  naming no opposing handle (`refuses-assert?`).  The declaration, the membership and each
  negation must be visible from `context`."
  [kb sentence context keep?]
  (let [tax (reasoning/taxonomy kb)]
    (when (seq (tax/coverings tax))
      (when-let [[x t pos?] (unary-membership sentence)]
        (when (checkable-term? x)
          (let [recs   (:records kb)
                cls    (res/holding-class kb)
                ok?    (clashes/monotonic-climb-test tax cls context)
                reach? (memoize (fn [p q] (or (= p q) (boolean (ok? [p q])))))
                apart? (memoize
                        (fn [s' p]
                          (and (not= s' p)
                               (tax/pair-separated? tax s' p)
                               (some #(tax/monotonic-route-witness tax % context cls)
                                     (tax/separation-routes-held tax s' p)))))
                t-separable? (tax/separable? tax t)
                entry-key (fn [[_ _ s c]] (nm/print-key [s c]))
                stored (believed-membership-entries kb x context)
                new-e  [::new t sentence context]
                pos    (vec (sort-by entry-key nm/compare-form
                                     (cond-> (:pos stored) pos? (conj new-e))))
                neg    (vec (sort-by entry-key nm/compare-form
                                     (cond-> (:neg stored) (not pos?) (conj new-e))))
                pos-pairs (map (fn [[h ty]] [h ty]) pos)
                neg-pairs (map (fn [[h ty]] [h ty]) neg)
                content-key (fn [h]
                              (if-let [sx (p/get-sentex recs h)]
                                (nm/print-key [(:sentence sx) (:context sx)])
                                (nm/print-key [nil h])))
                content-sort (fn [hs]
                               (vec (sort-by content-key nm/compare-form (distinct hs))))
                covers (->> (concat
                             (when pos? (tax/covers-over tax t context))
                             (for [s (distinct (map second pos))
                                   :when (not (and pos? (or (= s t) (tax/genl? tax t s context))))
                                   [whole parts] (tax/covers-over tax s context)
                                   :when (if pos?
                                           (and t-separable?
                                                (some #(tax/pair-separated? tax t %) parts))
                                           (some #(reach? % t) parts))]
                               [whole parts])
                             (when-not pos?
                               (map (fn [[whole parts _]] [whole parts])
                                    (tax/covers-naming-visible tax t context))))
                            distinct
                            (sort-by (fn [[whole parts]] (nm/print-key [whole parts]))
                                     nm/compare-form))
                naf?   (memoize
                        (fn [p]
                          (and (not (and pos? (or (= p t) (tax/genl? tax t p context))))
                               (literal-derivable? kb (list 'not (list p x)) context)
                               (or (not (res/separation-denied? kb p x context))
                                   (and (provers/closed-extent-for? kb (list p x) context)
                                        (not (seq (provers/solve-goal-with
                                                   kb (provers/registry kb)
                                                   (sx/canon (list p x)) context))))))))
                type-of (fn [h]
                          (if (= h ::new)
                            [t pos?]
                            (or (some (fn [[hh ty]] (when (= hh h) [ty true])) pos)
                                (some (fn [[hh ty]] (when (= hh h) [ty false])) neg))))
                held-by-other? (fn [hs]
                                 (let [es (map type-of hs)]
                                   (or (and (= 2 (count es))
                                            (every? second es)
                                            (let [[[a _] [b _]] es
                                                  st (tax/separation-test tax a context)]
                                              (and (not= a b) st (st b)
                                                   (seq (clashes/strict-separating-keys
                                                         tax a b context ok?)))))
                                       (and (= 2 (count es))
                                            (= 1 (count (filter second es)))
                                            (let [[[s _] [q _]] (if (second (first es)) es (reverse es))]
                                              (and (not= s q) (reach? s q)))))))
                stored-only? (fn [p]
                               (and pos? (or (= p t) (tax/genl? tax t p context))))
                refute (fn [[whole parts]]
                         (let [parts (vec (distinct parts))
                               eval-parts (concat (filter stored-only? parts)
                                                  (remove stored-only? parts))]
                           (some (fn [[h s]]
                                   (when (reach? s whole)
                                     (let [per (for [p eval-parts]
                                                 (let [ds (content-sort
                                                           (membership/cover-deniers
                                                            neg-pairs pos-pairs s p reach? apart?))]
                                                   (if (seq ds)
                                                     ds
                                                     (when (naf? p) [::naf]))))]
                                       (when (every? seq per)
                                         (let [combo (first (remove (fn [cs]
                                                                      (or (not (or (and pos? (= h ::new))
                                                                                   (some #{::new} cs)))
                                                                          (held-by-other?
                                                                           (into #{h} (remove #{::naf} cs)))))
                                                                    (membership/combinations per)))]
                                           (when combo
                                             (let [all-deniers (mapcat
                                                                (fn [p]
                                                                  (membership/cover-deniers
                                                                   neg-pairs pos-pairs s p reach? apart?))
                                                                parts)
                                                   opp (content-sort
                                                        (concat
                                                         (when-not pos?
                                                           (membership-handles kb whole x context))
                                                         (remove #{::new}
                                                                 (cons h all-deniers))))]
                                               {:type :cover
                                                :sentence sentence
                                                :types (vec (cons whole parts))
                                                :opposing-handles opp
                                                :message (str "coverage violated: " x " is a "
                                                              whole
                                                              ", which every part of the declared cover "
                                                              (str/join ", " parts)
                                                              " is now denied of")})))))))
                                 pos)))]
            (loop [[c & more] covers]
              (when c
                (if-let [v (refute c)]
                  (if (keep? v) v nil)
                  (recur more))))))))))

(defn- disjoint-problem
  "The first disjointness clash, for the refusal paths."
  [kb sentence context types]
  (first (disjoint-problems kb sentence context types)))

(defn- first-per-slot
  "`[handle value via …]` rows with the content-first `via` kept per key, `[handle value]`
  by default.  A super's probe fans down over its specs, so one stored filler comes back
  under every mark above it, and that is one clash.  Lazy, so `functional-problem` reads
  only the first.  `functional-clashes` widens the key to `[handle value position]`,
  since two positions of one sentex are two slots."
  ([triples] (first-per-slot triples (fn [t] [(nth t 0) (nth t 1)])))
  ([triples key-fn] (nm/distinct-by key-fn triples)))

(defn- functional-clashes-marked
  "`functional-clashes` in a KB where some predicate is marked."
  [kb tax sentence context]
  (let [pred (nm/functor sentence)
        args (vec (nm/args sentence))
        k    (count args)
        ;; `[via position]` pairs constraining this sentence.  The arity-2 mark speaks
        ;; only for arity-2 sentences, exactly as before.  `functionalInArg` speaks
        ;; wherever the declared position is a position this sentence actually has — a
        ;; declaration past the end matches no tuple, which is `arity`'s open-worldness
        ;; and the reason `wff` does not refuse it either.
        marks (into (if (= 2 k)
                      (into #{} (map (fn [q] [q 2]))
                            (tax/props-over tax :functional pred context))
                      #{})
                    (filter (fn [[_ n]] (<= n k)))
                    (tax/functional-in-arg-over tax pred context))]
    (when (seq marks)
      (first-per-slot
       (for [[q n] (sort marks)
             :let [b (nth args (dec n))]
             [h [v _]] (tuple/determinant-fillers
                        q args n
                        (fn [q d]
                          ;; `(q a1 … ?fv … ak)` — the sentence's own arguments with
                          ;; position `n` opened up.  At arity 2 with n=2 this is
                          ;; `(q a ?fv)`, the probe the arity-2 path built by hand, so the
                          ;; generalization reproduces it rather than replacing it.
                          (let [probe (apply list q (assoc (vec d) (dec n) '?fv))]
                            (for [[h bnd sx] (res/matches-visible kb probe context)
                                  :let [v (get bnd '?fv)]
                                  :when v]
                              [h v (:context sx)]))))
             :when (not= v b)]
         [h v q n])
       (fn [t] [(nth t 0) (nth t 1) (nth t 3)])))))

(defn functional-clashes
  "The believed `[handle value via n]` rows that fill a functional slot of `sentence` with
  a value other than its own argument `n` (docs/equality.md, \"`functional` infers
  equality instead of throwing\").  `via` is the marked predicate, the sentence's own or a
  super-predicate the mark descends from (`tax/props-over`), and the slot is probed at
  `via`, so a filler written at either spelling is found.  `(functional P)` constrains
  position 2 of an arity-2 sentence and `(functionalInArg P n)` position `n`; both are
  read and their clashes unioned and deduped (`first-per-slot`).  Empty, on two map reads,
  when nothing in the KB is marked, and on one more when nothing above the predicate is."
  [kb sentence context]
  (let [tax (reasoning/taxonomy kb)
        t   @tax]
    (when (or (seq (get-in t [:props :functional])) (seq (:functional-in-arg t)))
      (functional-clashes-marked kb tax sentence context))))

(defn functional-filler
  "The incoming filler a clash row is about: argument `n` of `sentence`."
  [sentence [_ _ _ n]]
  (nth (vec (nm/args sentence)) (dec n)))

(defn- seen-together?
  "Does some context see both `m` and `s`, over the unscoped `genlCx` closure?  Unscoped
  on purpose: the context that sees both is a descendant of `m`, and a read scoped to `m`
  does not answer for it."
  [tax m s]
  (or (= m s) (tax/root-context? m) (tax/root-context? s)
      (let [down (tax/context-down-global tax s)]
        (boolean (some #(contains? down %) (tax/context-down-global tax m))))))

(defn- slot-candidates
  "The determinate fillers of the slot `via` at position `n` under `args` that a merge
  stored at `context` reaches.  They are the fillers of the stored facts visible at
  `context` (`res/matches-visible`), and of those stored in a context some context sees
  together with `context` (`seen-together?`), since a merge is read wherever `context` is.
  The `genlCx` closures are read unscoped, since a descendant of `context` reads the merge.
  A filler stands for every member of its class as `context` sees the merges, since a
  merge electing a reified constant spells its members' facts with it.  A term counts
  when `provers/determinateness` reads it `:determinate`."
  [kb via n args context]
  (let [tax   (reasoning/taxonomy kb)
        vis   (res/visible-supporter-fn kb context)
        probe (apply list via (assoc (vec args) (dec n) '?fv))
        up    (tax/context-up-global tax context)
        far   (fn [[h _]] (let [s (:context (p/get-sentex (:records kb) h))]
                            (and s (not= s context) (not (contains? up s)) (seen-together? tax context s))))
        names (fn [v] (if (and (symbol? v) (tax/merged? tax v)) (first (tax/scoped-class tax v vis)) [v]))]
    (into #{} (comp cat
                    (keep (fn [[_ b]] (get b '?fv)))
                    (mapcat names)
                    (filter #(= :determinate (provers/determinateness kb % context))))
          [(res/matches-visible kb probe context)
           (filter far (res/match-pattern kb probe '?ctx))])))

(defn- names-determinate-terms-only?
  "Does the equality supporter `h` name only terms `provers/determinateness` reads as
  `:determinate` at `context`?  `sole-constant?` reads two constants as one only through
  such a merge, so a proxy filler's own merges never make two rivals one."
  [kb context h]
  (every? #(= :determinate (provers/determinateness kb % context))
          (some-> (p/get-sentex (:records kb) h) :sentence nm/args)))

(defn sole-constant?
  "Is no determinate filler of the functional slot `via` at position `n` under `args`
  that `context` reaches outside the class of the constant `c` (`slot-candidates`)?  The
  class is read over the merges `context` sees that name determinate terms only
  (`names-determinate-terms-only?`).  The guard on a proxy filler's merge
  (`functional-merges?`): with Mary and Jane in the slot, neither merges with it."
  [kb c via n args context]
  (let [admit? #(names-determinate-terms-only? kb context %)]
    (every? #(or (= c %) (and (symbol? %) (res/same-class-in? kb c % context admit?)))
            (slot-candidates kb via n args context))))

(defn- stored-expression
  "The expression a stored `natFormula` map gives the reified constant `k`, believed or
  not, since a merge electing another spelling supersedes `k`'s own map."
  [kb k]
  (or (nat/nat-expression kb k)
      (some #(let [s (:sentence %)]
               (when (and (= 'natFormula (nm/functor s)) (= k (second s))) (nth s 2 nil)))
            (kb/find-sentexes-all kb ['natFormula k]))))

(defn- corresponding-default-pair?
  "Is the collision between the fillers `a` and `b` of the members `h` and `o` a reified
  constant `K` of `(F x…)` against a `:default` value of its own correspondence?  A
  declaration `(functionCorrespondingPredicate F P n)` `context` sees, one member stating
  `(P x… K …)`, and the other not `:monotonic`.  The value's copies carry such a pair
  (docs/nat.md, \"The corresponding predicate\"), so no merge joins the two."
  [kb a b h o context]
  (let [recs (:records kb)
        tms  (reasoning/tms kb)
        decl (delay (res/correspondence-declarations kb context))]
    (boolean
     (some (fn [k]
             (when-let [e (and (nat-read/reified-nat-symbol? k) (stored-expression kb k))]
               (when (seq? e)
                 (some (fn [[f pr pos]]
                         (when (= f (first e))
                           (let [proj (apply list pr (res/insert-at (rest e) pos k))
                                 [mk mv] (cond (= proj (:sentence (p/get-sentex recs h))) [h o]
                                               (= proj (:sentence (p/get-sentex recs o))) [o h])]
                             (and mk (not (tuple/monotonic-member? tms mv))))))
                       @decl))))
           [a b]))))

(defn functional-merges?
  "Does a functional collision between the symbols `a` and `b` of the members `h` and `o`,
  in the slot `via` at `n` under `args`, merge them at `context` (docs/equality.md)?  Yes
  when both members are `:monotonic`.  Else one filler must not be `:determinate`
  (`provers/determinateness`), and the other a constant that is the slot's one candidate
  (`sole-constant?`).  No pair `corresponding-default-pair?` names merges that way."
  [kb a b h o context via n args]
  (and (tuple/mergeable-values? a b)
       (let [tms (reasoning/tms kb)]
         (or (and (tuple/monotonic-member? tms h) (tuple/monotonic-member? tms o))
             (let [da (provers/determinateness kb a context)
                   db (provers/determinateness kb b context)
                   c  (cond (and (not= :determinate da) (= :determinate db)) b
                            (and (not= :determinate db) (= :determinate da)) a)]
               (boolean (and c
                             (not (corresponding-default-pair? kb a b h o context))
                             (sole-constant? kb c via n args context))))))))

(defn collision-merges?
  "Does a collision of `kind` merge its sides instead of forming a nogood?  `:converse`
  is a converse pair between the mergeable symbols `a` and `b`, the members `h` and `o`
  (each `tuple/monotonic-member?` unless `:h-mono?`/`:o-mono?` give its class): it merges
  when both members are `:monotonic` (docs/reference.md, decision 7).  `:functional` is
  a functional slot collision of the fillers `a` and `b` of the members `h` and `o` in
  the slot `via` at `n` under `args` at `context`: `functional-merges?`."
  [kb kind {:keys [a b h o h-mono? o-mono? context via n args]}]
  (case kind
    :converse (let [tms (reasoning/tms kb)]
                (and (tuple/mergeable-values? a b)
                     (if (some? h-mono?) h-mono? (tuple/monotonic-member? tms h))
                     (if (some? o-mono?) o-mono? (tuple/monotonic-member? tms o))))
    :functional (functional-merges? kb a b h o context via n args)))

(defn functional-declaration-supporters
  "The handles of every declaration constraining `via` at position `n`: the
  `(functional via)` sentexes when `n` is 2 and the `(functionalInArg via n)` sentexes,
  unioned, so a merge survives retracting either spelling."
  [tax via n]
  (into (if (= 2 n) (tax/prop-supporters tax :functional via) #{})
        (tax/functional-in-arg-supporters tax via n)))

(defn- functional-problems
  "The irreconcilable functional clashes of `(P a b)` visible from `context`, as violation
  maps, every one of them, so which pair is reported does not depend on extent order.  A
  symbol clash is left out: it merges or forms a nogood by the members' classes
  (`special/derive-functional-equalities`, `vaelii.impl.decide`).  So are two measures
  that can denote one magnitude at `context` (`provers/measures-agree?`).  The message
  names the marked predicate, and the position when it is not 2."
  [kb sentence context]
  (for [[h v via n :as clash] (functional-clashes kb sentence context)
        :let [b (functional-filler sentence clash)]
        :when (not (or (tuple/mergeable-values? v b) (provers/measures-agree? kb v b context)))]
    {:type :functional :sentence sentence :existing v :new b :opposing-handle h
     :pred via :position n
     :message (if (= 2 n)
                (str "functional violation: " via " of "
                     (first (nm/args sentence)) " is already " v ", not " b)
                (str "functional violation: argument " n " of " via " under "
                     (pr-str (vec (keep-indexed (fn [i a] (when (not= i (dec n)) a))
                                                (nm/args sentence))))
                     " is already " v ", not " b))}))

(defn- functional-problem
  "The first functional clash, for the refusal paths."
  [kb sentence context]
  (first (functional-problems kb sentence context)))

(defn- spelled-class-conflict
  "The disjointness clash of the exact length binding `chk`, `(arity P n)`, read as the
  membership `(C P)` it spells for each class `C` with a visible `(relationTypeByArity C n)`,
  or nil.  `:sentence` is the binding and `:spelled` the membership.  `try-assert` refuses
  the binding where it refuses the class (docs/taxonomy.md, \"Arity\").  A second length
  of `P` stays `functional-problem`'s, and an `n` no class maps to spells no membership."
  [kb chk context types]
  (when (and (sequential? chk) (= 'arity (nm/functor chk)) (= 2 (nm/arity chk))
             (not (functional-problem kb chk context)))
    (let [[p n] (nm/args chk)]
      (when (and (symbol? p) (not (sx/variable? p)) (integer? n))
        (first
         (for [c (sort (into #{} (keep (fn [[_ bnd]] (get bnd '?class)))
                             (res/matches-visible kb (list 'relationTypeByArity '?class n) context)))
               :when (symbol? c)
               v (disjoint-problems kb (list c p) context types)]
           (assoc v :sentence chk :spelled (list c p)
                  :message (str (:message v) ", and " (nm/print-key chk) " spells "
                                (nm/print-key (list c p))))))))))

(defn- asymmetry-problems
  "Every `(asymmetric P)` violation `sentence` commits in `context`, as violation maps.

  `tuple/opposing-converses` answers the claims whose converse opposes the sentence: each
  direct or preserved claim under an `asymmetric` mark the sentence's predicate reaches
  at `context`, a preserved claim only when its strongest reading is known-true.  The
  result holds one violation per opposing handle, the strongest first and ties broken on
  context name then sentence, so no decision keys on handle order.  A claim with the
  sentence's canonical sentence and `home` context is excluded.

  Ground binary sentences only.  Rationale: docs/inherit.md, \"`(asymmetric P)`\"."
  ([kb sentence context] (asymmetry-problems kb sentence context context))
  ([kb sentence context home]
   (let [pred (nm/functor sentence)
         args (vec (nm/args sentence))]
     (when (and (symbol? pred) (= 2 (count args))
                (every? sx/ground-term? args)
                (seq (tax/props (reasoning/taxonomy kb) :asymmetric)))
       (let [tax (reasoning/taxonomy kb)
             w   (decide/unscoped-closures tax)]
         (when-let [claims (seq (tuple/opposing-converses
                                 kb w sentence context #{:asymmetric}
                                 (fn [P x y ctx]
                                   (inherit/converse-claims-of kb (list P x y) ctx))
                                 (fn [ctx]
                                   (when (inherit/declarations-exist? kb)
                                     (inherit/converse-declared-predicates kb ctx)))))]
           (let [self     (:sentence (res/kb-sentex kb sentence context))
                 opposing (->> claims
                               (remove #(and (= self (:sentence %))
                                             (= home (:context %))))
                               (nm/sort-by-content-key
                                (juxt #(- (strength/rank-of (:class %)))
                                      #(str (:context %))
                                      #(nm/print-key (:sentence %))
                                      #(str (:mark %)))
                                compare)
                               (reduce (fn [acc o]
                                         (if (some #(= (:handle %) (:handle o)) acc)
                                           acc
                                           (conj acc o)))
                                       []))]
             (for [o opposing
                   :let [q (:mark o) converse (:converse o)]]
               (cond-> {:type :asymmetric :sentence sentence :pred q
                        :opposing (:sentence o) :opposing-handle (:handle o)
                        :message (str "asymmetric: " q " cannot hold both ways, and "
                                      (pr-str (:sentence o))
                                      (if (= :monotonic (:class o))
                                        " is known true" " is believed")
                                      (when (not= (:sentence o) converse)
                                        (str " (which reaches " (pr-str converse)
                                             " by argument preservation)")))}
                 (:via o) (assoc :opposing-handles (into [(:handle o)] (:via o))
                                 :via (:via o)))))))))))

(defn- asymmetry-problem
  "The strongest `(asymmetric P)` violation, for the refusal paths."
  [kb sentence context]
  (first (asymmetry-problems kb sentence context)))

(defn- chain-steps
  "The believed steps matching `pattern` from `context`, as `[handle sentex binding]`
  triples — `binding` being what `var` bound.

  One `matches-visible` probe, so the predicate's **spec closure** is fanned exactly as
  it is everywhere else a mark descends: a probe at `parentOf` reads a `fatherOf` step,
  and a step written at the general spelling is read by a probe at it.  Belief-filtered
  by the matcher, so a defeated step is no step."
  [kb pattern context var]
  (for [[h b sx] (res/matches-visible kb pattern context)]
    [h sx (get b var)]))

(defn- lead-from-source?
  "For the closing role, is `(q a ?m)` the smaller end to enumerate than `(q ?m b)`?

  Both ends enumerate the **same** set of midpoints — `{m : (q a m) ∧ (q m b)}` — so this
  decides only which side is walked and which is probed per candidate, never the answer.
  The two argument roots are read for their cardinality alone: they span every predicate
  and either polarity, so they bound the walk rather than describing it.  A non-symbol
  has no root and cannot be led from."
  [kb a b]
  (let [idx  (:index kb)
        wide Long/MAX_VALUE
        out  (if (symbol? a) (reads/stored-count-with-arg-global idx 1 a) wide)
        in   (if (symbol? b) (reads/stored-count-with-arg-global idx 2 b) wide)]
    (<= out in)))

(defn- chain-triples
  "The forbidden triples `{(q a c), (q a m), (q m c)}` the tuple `(q a b)` is a member of, as
  `[first-step second-step closing]` in role order, each element a stored sentex or `::self`
  for the tuple being checked.

  All three roles are asked, since the settle's discovery forms the nogood from whichever
  member it holds (`clash_oracle_test`, \"conviction has to be symmetric\").  The tuple is the
  closing step over each midpoint `m` with `(q a m)` and `(q m b)` believed, the first step
  over each `c` with `(q b c)` and `(q a c)` believed, or the second step over each `z` with
  `(q z a)` and `(q z b)` believed.  The closing role leads from the smaller argument root
  (`lead-from-source?`).  A step reachable only by argument preservation is not enumerated
  (`antitransitivity-problems`)."
  [kb q a b context]
  (concat
   (if (lead-from-source? kb a b)
     (for [[_ _ m :as s1] (chain-steps kb (list q a '?m) context '?m)
           s2             (chain-steps kb (list q m b) context nil)]
       [s1 s2 ::self])
     (for [[_ _ m :as s2] (chain-steps kb (list q '?m b) context '?m)
           s1             (chain-steps kb (list q a m) context nil)]
       [s1 s2 ::self]))
   (for [[_ _ c :as s2] (chain-steps kb (list q b '?c) context '?c)
         cl             (chain-steps kb (list q a c) context nil)]
     [::self s2 cl])
   (for [[_ _ z :as s1] (chain-steps kb (list q '?z a) context '?z)
         cl             (chain-steps kb (list q z b) context nil)]
     [s1 ::self cl])))

(defn- antitransitivity-problems
  "Every `(anti_transitive P)` violation a sentence commits in `context`.

  A two-step chain `(P a m)`, `(P m c)` forbids `(P a c)`. The violation names two other
  believed sentexes and carries `:opposing-handles`, where pairwise kinds carry
  `:opposing-handle`. The mark is read up the predicate hierarchy and the steps are probed at
  the marked predicate. A stored copy of the checked sentence (same canonical sentence and
  `home` context) is excluded. A step reached only by argument preservation is not
  enumerated. Every violation is returned, deduped on the pair of opposing handles, the
  weakest opposing first and then by content. Empty when no predicate at or above the
  sentence's carries the mark.

  Ground binary sentences only. Rationale: docs/nmtms.md, \"A nogood is a set\" and \"Where
  conviction is one-sided\"; docs/defenses.md."
  ([kb sentence context] (antitransitivity-problems kb sentence context context))
  ([kb sentence context home]
   (let [pred (nm/functor sentence)
         args (vec (nm/args sentence))]
     (when (and (symbol? pred) (= 2 (count args))
                (every? sx/ground-term? args)
                ;; no predicate carries the mark on nearly every KB: one `:props` set read
                ;; then, and none of what follows is built
                (seq (tax/props (reasoning/taxonomy kb) :anti-transitive)))
       (let [tms    (reasoning/tms kb)
             [a b]  args
             marked (sort (tax/props-over (reasoning/taxonomy kb) :anti-transitive pred context))
             ;; read once the mark is there to convict against, so an unmarked predicate
             ;; pays no canonicalization for it
             self   (when (seq marked) (:sentence (res/kb-sentex kb sentence context)))
             self?  (fn [s] (and (= self (:sentence s)) (= home (:context s))))
             ;; the triple as sentences, in role order, with the checked sentence in its
             ;; own place — what the message reads and what orders one violation against
             ;; another
             said   (fn [s] (if (= ::self s) self (:sentence (second s))))
             found  (for [q     marked
                          steps (chain-triples kb q a b context)
                          :let  [others (remove #(or (= ::self %) (self? (second %))) steps)]
                          ;; every member is this very claim (a self tuple's whole
                          ;; triple), so there is no second sentex to weigh
                          :when (seq others)
                          :let  [hs    (mapv first others)
                                 chain (mapv said steps)]]
                      {:type :anti-transitive :sentence sentence :pred q
                       :chain chain
                       :opposing-handles hs
                       :weakest (reduce strength/min (map #(jtms/defeat-class tms %) hs))
                       :message (str "anti_transitive: " q " chains " (pr-str (first chain))
                                     " and " (pr-str (second chain))
                                     ", so the direct step " (pr-str (nth chain 2))
                                     " cannot hold too")})]
         (->> found
              ;; `:chain` is three whole sentences — the longest printed value keyed on
              ;; anywhere here, and the first an ambient `*print-length*` truncates — so
              ;; it is printed through `nm/print-key`.  `antitransitivity-problem` takes
              ;; the first of these, and `found` is a `for` over `res/matches-visible`
              (nm/sort-by-content-key
               (juxt #(- (strength/rank-of (:weakest %)))
                     #(nm/print-key (:chain %))
                     #(str (:pred %)))
               compare)
              (reduce (fn [[acc seen] v]
                        (let [k (set (:opposing-handles v))]
                          (if (contains? seen k) [acc seen] [(conj acc v) (conj seen k)])))
                      [[] #{}])
              first
              (mapv #(dissoc % :weakest))))))))

(defn- antitransitivity-problem
  "The violation whose chain most nearly refuses, for the refusal paths."
  [kb sentence context]
  (first (antitransitivity-problems kb sentence context)))

(defn antisymmetric-converses
  "The believed `[handle via]` pairs whose sentence is the converse of `(P a b)` under an
  `(anti_symmetric P)` mark: the facts `(P b a)` that, with the sentence, force `(equals a
  b)`.  Deduped on the converse's handle.  `via` is the marked predicate the conviction reads
  through, which the equality derivation names in its justification.

  The converse is probed at the marked predicate and the mark is read up the hierarchy, as in
  `asymmetry-problems`.  `matches-visible` over the ground converse is the whole probe: it
  fans down to sub-predicate spellings and folds a comparison predicate's converse, so no
  exact-sentence filter applies.  Ground binary sentences only."
  [kb sentence context]
  (let [pred (nm/functor sentence)
        args (vec (nm/args sentence))]
    (when (and (symbol? pred) (= 2 (count args))
               (every? sx/ground-term? args))
      (let [[a b]   args
            tax     (reasoning/taxonomy kb)
            triples (for [[_ q parity] (tuple/marked-converses tax pred context #{:anti-symmetric})
                          :let [[x y] (if parity [a b] [b a])]
                          m (res/matches-visible kb (list q x y) context)]
                      [(first m) nil q])]
        (map (fn [[h _ via]] [h via]) (first-per-slot triples))))))

(defn- matches-pattern-problem
  "A `matchesPattern` literal whose pattern argument is a ground string the regex engine
  cannot compile, or nil.  `EvaluableProver` reads the pattern as a value at query time, so
  an author who mistypes it would otherwise get a goal that silently never matches; this
  reports the compile failure at the assert entry point instead.  Only a ground string
  pattern is judged — a variable pattern is open, like every other undecided argument, and a
  non-string pattern is the `quotedArg` arm's refusal, not this one."
  [sentence]
  (when (= 'matchesPattern (nm/functor sentence))
    (let [pattern (second (nm/args sentence))]
      (when (string? pattern)
        (try (java.util.regex.Pattern/compile pattern) nil
             (catch java.util.regex.PatternSyntaxException e
               {:type :bad-pattern :sentence sentence :pattern pattern
                :message (str "matchesPattern was given a pattern that does not compile: "
                              (.getMessage e))}))))))

(defn- checked-sentence
  "The body the definitional checks see: the double-negation-eliminated positive body,
  so a `(not (not (dog Muffet)))` is still arg/disjoint/functional-checked and a genuine
  negation is not.  A literal whose functor is `symmetric` or declares a commuting group
  is read in the argument order `res/kb-sentex` stores it in, so each argument meets the
  declarations at the position it is stored at, whichever spelling was written.

  The marks are read unscoped: the fold decides the stored key, which every reader
  shares."
  [kb sentence]
  (let [body (or (sx/positive-body sentence) sentence)
        f    (when (sequential? body) (first body))
        tax  (when (symbol? f) (reasoning/taxonomy kb))]
    (if (and tax (or (tax/has-prop? tax :symmetric f) (seq (tax/commuting-groups tax f))))
      (:sentence (res/kb-sentex kb body 'default))
      body)))

(defn- argument-problem
  "The first argument conviction of `chk` in `context` that `keep?` accepts, or nil: the
  arms of the declarations that type an argument (`arg`, `interArg`, the homogeneity
  forms, `genlArg` and the covering forms), in `constraint-problem`'s order.  Nil, reading
  nothing, when no predicate carries an argument declaration (`argument/declares-any?`)."
  [kb chk context types decls keep?]
  (when (argument/declares-any? (reasoning/taxonomy kb))
    (some (fn [arm] (let [p (arm)] (when (and p (keep? p)) p)))
          [#(args-problem kb chk context types decls)
           #(inter-args-problem kb chk context types decls)
           #(inter-args-homogeneity-problem kb chk context types decls)
           #(genls-problem kb chk context decls)
           #(covering-args-problem kb chk context types decls)
           #(covering-genls-problem kb chk context decls)])))

(defn- constraint-problem
  "The first definitional violation for `chk` in `context` that `keep?` accepts, as a
  value, or nil.  The checks are stated once, here, and every path reads them:
  `constraint-checks` (assert) throws the first that `refuses-assert?`,
  `constraint-admission` (derivation) drops a firing for it, and `constraint-violation`
  reports the first of any kind (`some?`).  The arms run in order and stop at the first
  accepted, so an arbitrable clash an early arm finds does not hide a refusal a later arm
  finds.

  `types` is the shared membership reader (`kb/membership-reader`).  The arms that ask
  what types a term holds ask about the same few terms — the sentence's arguments and
  its predicate — and between them ask several times each: `arg` reads an argument's
  twice per constraint, and for a unary sentence the disjointness arm wants the very
  memberships `arg` just read."
  [kb chk context types decls keep?]
  ;; each arm names itself to a pass watching a unit's budget (`budget/unit-phase!`)
  (some (fn [[phase arm]]
          (budget/unit-phase! phase)
          (budget/check-unit!)
          (let [p (arm)] (when (and p (keep? p)) p)))
        [[:pattern     #(matches-pattern-problem chk)]
         [:argument    #(argument-problem kb chk context types decls keep?)]
         [:quoted      #(args-quoted-problem kb chk context types decls)]
         [:application #(application-input-problem kb chk context types decls)]
         [:declaration #(declaration-problem kb chk context types)]
         [:disjoint    #(disjoint-problem kb chk context types)]
         [:cover       #(cover-problem kb chk context keep?)]
         [:asymmetry   #(asymmetry-problem kb chk context)]
         [:functional  #(functional-problem kb chk context)]
         [:antitransitivity #(antitransitivity-problem kb chk context)]]))

;; ---- what the argument constraints *entail* ------------------------------
;; The declarations are read a second way, as entailments: one entailment per (sentence,
;; applicable declaration) pair, drawn whenever the declaration speaks for the context
;; and names a type the hierarchy holds.  Nothing narrows it on grounds of redundancy,
;; because a narrowing reads derived state and would make belief depend on arrival order
;; (docs/argtypes.md, "Nothing is withheld for redundancy").  `find-or-create-sentex` and
;; `has-justification?` deduplicate by content.  Nothing here writes: the entailment is a
;; value that `special/deduce-arg-types` materializes after the store.

(defn edge-support
  "The handles of the `genl` edge supporters a declaration written of `via` travels down to
  reach `pred`, empty when `via` is `pred`.

  A derivation through a super-predicate's declaration rests on the fact, the declaration and
  the subsumption that makes the fact one of the declaration's tuples, so it ends when the
  edge is retracted.  The argument-type entailment and the equality a descended
  `(functional P)` mints (`special/derive-functional-equalities`) both read it.  One supporter
  per edge on a shortest visible path (`tax/reach-support`)."
  [kb pred via context]
  (if (= pred via)
    []
    (let [tax (reasoning/taxonomy kb)
          [straight swapped] (tax/signed-closure tax :up pred context)]
      (cond
        (contains? straight via)
        (mapv first (tax/reach-support tax :genl pred via context))
        (contains? swapped via)
        (mapv first (tax/signed-reach-support tax pred via true context (res/holding-class kb)))
        :else []))))

(defn- entailment-support
  "What a derivation through the declaration match `d` rests on besides the sentence it
  is drawn over: the declaration, the `genl` edges it descends through to `pred`
  (`edge-support`), and the `genlCx` edges through which `context` sees it
  (`visibility-support`)."
  [kb pred d context]
  (into [(nth d 0)]
        (concat (edge-support kb pred (declared-of d) context)
                (visibility-support kb (nth d 0) context))))

(defn- arg-entailments
  "The entailments one argument-constraint kind draws over `sentence`'s arguments in
  `context`: a seq of `{:assert <sentence> :because [decl-handle edge-handle …] :position n
  :kind arg|genlArg}`.

  `eligible?` is a property of the term alone, never of what the KB has learned about it, so
  the answer is a function of content.  No eligible argument means the declaration query is
  never run.  `:because` leads with the declaration and carries the `genl` edges it descended
  through and the `genlCx` edges it is seen through (`entailment-support`), so the
  entailment holds only while they do.  An inherited declaration derives as one written
  in `context`."
  [kb sentence context decls kind eligible? mint]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))]
    (when (and (symbol? pred) (some eligible? as))
      (for [d     (decls kind)
            :let  [b   (nth d 1)
                   n   (get b '?n)
                   t   (get b '?type)
                   arg (arg-at as n)]
            :when (and arg (eligible? arg)
                       (arity/mint-target? t)
                       ;; A `genlArg` mints `(genl arg t)`, never well-formed when `arg`
                       ;; is `t`.  `arg` and `t` are literal terms, so this is a structural
                       ;; exclusion like `mint-target?` above, not a redundancy narrowing.
                       (not (and (= kind 'genlArg) (= arg t))))]
        {:assert  (mint arg t)
         :because (entailment-support kb pred d context)
         ;; an `argArg` or `interArgEqual` row reads as `arg` and mints under its own kind
         :position n :kind (let [f (some-> (nth d 2 nil) :sentence nm/functor)]
                             (if (contains? '#{argArg interArgEqual} f) f kind))}))))

(defn- result-arg-entailments
  "The memberships the `(resultArg F n)` declarations visible from `context` draw over the
  `natFormula` fact `sentence` (`result-arg-rows`): `(t K)` for the constant `K`, resting
  on the declaration and the `genlCx` edges `context` sees it through."
  [kb sentence context decls]
  (let [k (second sentence)]
    (when (checkable-term? k)
      (for [[h b] (result-arg-rows decls sentence)
            :let  [t (get b '?type)]
            :when (arity/mint-target? t)]
        {:assert  (list t k)
         :because (into [h] (visibility-support kb h context))
         :position 1 :kind 'resultArg}))))

(defn- inter-arg-entailments
  "The entailments `interArg` draws over `sentence`'s arguments in `context`.

  Exactly as strong as `arg`'s, and drawn under the same condition the check convicts
  on: the trigger argument must be established as a `T`, so the entailment is what the
  declaration says once its antecedent holds.  A dormant constraint entails nothing,
  which is the same asymmetry `inter-args-problem` reads.  One entailment per membership
  establishing the trigger, each naming it under `:trigger` and in `:because`
  (`trigger-supports`); `special/triggered-mints` draws them when the membership
  arrives after the fact.

  Behind the same O(1) presence check `inter-args-problem` is, and for the same reason."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))]
    (when (and (symbol? pred) (some checkable-term? as)
               (pos? (reads/stored-count-with-functor (:index kb) 'interArg)))
      (for [d     (decls 'interArg)
            :let  [b       (nth d 1)
                   n       (get b '?n)
                   t       (get b '?type)
                   m       (get b '?m)
                   u       (get b '?utype)
                   trigger (arg-at as n)
                   target  (arg-at as m)]
            :when (and trigger target
                       (checkable-term? trigger) (checkable-term? target)
                       (symbol? t)
                       (kb/isa-among? (types trigger) t)
                       (arity/mint-target? u))
            :let  [because (entailment-support kb pred d context)]
            sup   (trigger-supports kb trigger t context)]
        {:assert  (list u target)
         :because (into because sup)
         :trigger (first sup)
         :position m :kind 'interArg}))))

(defn- covering-entailments
  "The entailments the covering declarations draw over `sentence`'s arguments in
  `context`: `(argAndRest R n T)` derives `(T x)` of every symbol argument from its
  start onward — an `(args R T)` through the `(argAndRest R 1 T)` its forward rule
  stores, which is the support the derivation names — and `(argsGenl R T)` and
  `(argAndRestGenl R n T)` derive `(genl x T)`, as `arg` and `genlArg` derive them of one
  position.  An individual is not given an edge and `(genl T T)` is not drawn, for `arg-entailments`'
  reasons.  This runs behind the `:props` presence check `covering-args-problem` stands
  behind."
  [kb sentence context decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))
        draw (fn [ek rk props eligible? mint]
               (when (covering-declared? kb props)
                 (for [[start t kind d] (covering-triples decls ek rk)
                       :when (arity/mint-target? t)
                       pos   (suffix-positions as start)
                       :let  [x (arg-at as pos)]
                       :when (and (checkable-term? x) (eligible? x t))]
                   {:assert (mint x t) :because (entailment-support kb pred d context)
                    :position pos :kind kind})))]
    (when (and (symbol? pred) (some checkable-term? as))
      (concat (draw nil 'argAndRest [:declares-arg-and-rest-isa]
                    (fn [_ _] true) (fn [x t] (list t x)))
              (draw 'argsGenl 'argAndRestGenl [:declares-args-genl :declares-arg-and-rest-genl]
                    (fn [x t] (and (not (nm/individual? x)) (not= x t)))
                    (fn [x t] (list 'genl x t)))))))

(defn- homogeneity-entailments
  "The entailments `(interArgs R T)` and `(interArgAndRest R n T)` draw over `sentence`'s
  arguments in `context`: every suffix argument established as a `T` is a trigger, and
  derives `T` of every other symbol argument in the suffix, once per membership
  establishing it (`trigger-supports`, named under `:trigger`).  A suffix with no trigger
  draws nothing, which is `inter-arg-entailments`' reading of the trigger.  Each
  spelling's declaration supports its own derivation, so a stated declaration and its
  core.txt-derived twin both justify the one record."
  [kb sentence context types decls]
  (let [pred (nm/functor sentence)
        as   (vec (nm/args sentence))]
    (when (and (symbol? pred) (some checkable-term? as)
               (covering-declared? kb [:declares-inter-args-isa
                                       :declares-inter-arg-and-rest-isa]))
      (for [kind  '[interArgs interArgAndRest]
            d     (decls kind)
            :let  [b     (nth d 1)
                   start (if (= kind 'interArgs) 1 (get b '?start))
                   t     (get b '?type)]
            :when (and (integer? start) (pos? start) (arity/mint-target? t))
            :let  [suffix  (suffix-positions as start)
                   because (delay (entailment-support kb pred d context))]
            n     suffix
            :let  [tx (arg-at as n)]
            :when (and (checkable-term? tx) (kb/isa-among? (types tx) t))
            sup   (trigger-supports kb tx t context)
            pos   suffix
            :let  [x (arg-at as pos)]
            :when (and (checkable-term? x) (not= x tx))]
        {:assert (list t x) :because (into @because sup) :trigger (first sup)
         :position pos :kind kind}))))

(defn- stored-spelling
  "`sentence` as the store keeps it in `context`: a `(symmetric P)` literal's arguments
  sorted, a commuting component arranged (`res/kb-sentex`), anything else as written.

  The entailments a fact meets its declarations with read their positions off this on
  every path, so the assert and derivation paths, which reach them before the sentex
  exists, draw the justifications a later declaration or a reload draws.  An unmarked
  predicate pays two taxonomy reads and no canonicalization.

  The marks are read unscoped: the fold decides the stored key, which every reader
  shares."
  [kb sentence context]
  (let [tax (reasoning/taxonomy kb)
        f   (nm/functor sentence)]
    (if (and (symbol? f)
             (or (tax/has-prop? tax :symmetric f) (seq (tax/commuting-groups tax f))))
      (:sentence (res/kb-sentex kb sentence context))
      sentence)))

(defn constraint-entailments
  "What `sentence`'s visible argument declarations entail about its arguments in `context`:
  a vec of `{:assert <sentence> :because [decl-handle edge-handle …] :position n :kind <the
  declaring functor>}`, empty when they entail nothing.  Every entailing kind is read:
  `arg`, `argArg`, `genlArg`, `interArg`, the covering forms, the homogeneity forms and,
  over a `natFormula` fact, `resultArg`, whether written in `context` or inherited by it.

  `(arg parentOf 1 animal)` over `(parentOf Fred Mary)` entails `(animal Fred)`.  An
  `interArg` entails the target type only once the trigger is known.  An individual in a
  `genlArg` position is ineligible (`genls-problem` convicts it).  One entry per applicable
  declaration, with no narrowing for redundancy, since narrowing would make belief depend on
  arrival order (docs/argtypes.md).  The entailment is drawn over the stored spelling
  (`stored-spelling`).

  Reads only.  The caller, `special/deduce-arg-types`, mints each entry as a derived sentex
  justified by the triggering fact and `:because`, so retracting any of them takes the type back."
  ([kb sentence context]
   (constraint-entailments kb sentence context
                           (kb/membership-reader kb context)
                           (declaration-reader kb (nm/functor sentence) context)))
  ([kb sentence context types decls]
   (when *assertive-arg-types?*
     (let [sentence (stored-spelling kb sentence context)]
       (if-not (argument/declares-any? (reasoning/taxonomy kb))
         (vec (result-arg-entailments kb sentence context decls))
         (vec (concat (arg-entailments kb sentence context decls 'arg
                                       checkable-term?
                                       (fn [arg t] (list t arg)))
                      ;; `argArg` is `arg` with the type read off this sentence, so its
                      ;; rows go through `arg`'s arm under their own kind
                      (arg-entailments kb sentence context
                                       (let [as (vec (nm/args sentence))]
                                         (fn ([k] (if (= k 'argArg) (vec (arg-arg-rows decls as)) []))
                                           ([op functor] (decls op functor))))
                                       'argArg checkable-term?
                                       (fn [arg t] (list t arg)))
                      ;; `interArgEqual` is `arg` on the sentences its value triggers
                      (arg-entailments kb sentence context
                                       (let [as (vec (nm/args sentence))]
                                         (fn ([k] (if (= k 'interArgEqual) (vec (inter-arg-equal-rows decls as)) []))
                                           ([op functor] (decls op functor))))
                                       'interArgEqual checkable-term?
                                       (fn [arg t] (list t arg)))
                      (result-arg-entailments kb sentence context decls)
                      (arg-entailments kb sentence context decls 'genlArg
                                       #(and (checkable-term? %) (not (nm/individual? %)))
                                       (fn [arg t] (list 'genl arg t)))
                      (inter-arg-entailments kb sentence context types decls)
                      (covering-entailments kb sentence context decls)
                      (homogeneity-entailments kb sentence context types decls))))))))

(defn declaration-entailments
  "`constraint-entailments` narrowed to the declaration stored at `dh`: the entries whose
  `:because` leads with `dh`, drawn from that declaration's match alone.  Every arm draws
  one entry per match, so the other declarations on the predicate are not read once per
  fact of a sweep over `dh`'s extent.

  With `src`, the handle of the fact stored in a context `context` sees, each `:because`
  also names the `genlCx` edges `context` sees the fact through (`visibility-support`):
  the entailments placed below the fact's own context (`special/pair-placements`)."
  ([kb sentence context dh] (declaration-entailments kb sentence context dh nil))
  ([kb sentence context dh src]
   (let [kind  (nm/functor (:sentence (p/get-sentex (:records kb) dh)))
         decls (declaration-reader kb (nm/functor sentence) context)
         ents  (constraint-entailments kb sentence context (kb/membership-reader kb context)
                                       (fn
                                         ([k] (if (= k kind) (filterv #(= dh (nth % 0)) (decls k)) []))
                                         ([op functor] (decls op functor))))
         seen  (when (and src (seq ents)) (visibility-support kb src context))]
     (if (seq seen)
       (mapv (fn [e] (update e :because #(into % (remove (set %)) seen))) ents)
       ents))))

(def ^:dynamic *prune-subsumed-mints?*
  "Does a minted type give way to a more specific one the KB believes?  With this on,
  `(animal Fred)` minted off `(parentOf Fred Mary)` is withheld while `(dog Fred)` is
  believed and comes back when it goes, which takes about a tenth of the records out of a
  shipped load and changes no answer.  On by default (docs/argtypes.md).  `binding` it is
  the ordinary way in, and `VAELII_PRUNE_SUBSUMED_MINTS=0` sets the root value off."
  (config/prune-subsumed-mints?))

(defn- subsuming-membership
  "The handle of a believed `(T2 x)` that makes a minted `(t x)` in `context` redundant, or
  nil: `T2` a strict subtype of `t` through the edges `context` sees, stated where `context`
  can read it.

  Candidates come from the unary predicate set (`as-stored-unary-predicates`), so the cost
  follows the types the term holds and not `t`'s spec subtree.  The test is belief at
  `context`, and a membership stated below `context` subsumes nothing (`sees?`).  Only a
  handle `ok?` accepts is answered."
  [kb t x context ok?]
  (let [tax (reasoning/taxonomy kb)]
    (first
     (for [p    (reads/as-stored-unary-predicates (:index kb) x)
           :when (and (symbol? p) (tax/strict-genl? tax p t context))
           h    (reads/as-stored-with-args (:index kb) p {1 x})
           :let [sx (p/get-sentex (:records kb) h)]
           :when (and sx (= (list p x) (:sentence sx))
                      (tax/sees? tax context (:context sx))
                      (res/believed-at? kb h context)
                      (ok? h))]
       h))))

(defn- subsuming-edge
  "The handle of a believed `(genl x S)` that makes a minted `(genl x t)` in `context`
  redundant, or nil: `S` a strict subtype of `t` reaching it through the edges `context`
  sees, so `x` reaches `t` over a route of two edges or more.

  Removing every redundant edge leaves the same closure when each route reaches `t` through
  a strict subtype (`tax/strict-genl?`).  An edge out of `x` that a
  `covering`, `separating` or `partition` declaration installs (`tax/installed-edges`) is a
  route like a stated one, and its handle is read off the edge's supporters
  (`tax/genl-edge-supporters`).  Without it, a type whose only parent edge comes from a
  declaration keeps every minted edge to an ancestor, and each new justification of that
  record moves a `genl` edge out of the type.  Only a handle `ok?` accepts is answered."
  [kb x t context ok?]
  (let [tax (reasoning/taxonomy kb)
        fits? (fn [h sx] (and (tax/sees? tax context (:context sx))
                              (res/believed-at? kb h context)
                              (ok? h)))]
    (or
     (first
      (for [h    (reads/as-stored-with-args (:index kb) 'genl {1 x})
            :let [sx (p/get-sentex (:records kb) h)
                  s  (when sx (nth (:sentence sx) 2 nil))]
            :when (and sx (= 3 (count (:sentence sx))) (symbol? s)
                       (tax/strict-genl? tax s t context)
                       (fits? h sx))]
        h))
     (first
      (for [s    (sort-by nm/name-key (tax/direct-genls tax x context))
            :when (and (symbol? s) (tax/strict-genl? tax s t context))
            h    (sort (tax/genl-edge-supporters tax x s context))
            :let [sx (p/get-sentex (:records kb) h)]
            :when (and sx (not= 'genl (nm/functor (:sentence sx))) (fits? h sx))]
        h)))))

(defn subsumed-mint
  "The handle of the believed record that already says, more specifically, what the minted
  `sentence` says in `context`, or nil.

  Two shapes: a membership `(t x)` subsumed by a membership in a subtype of `t`, and a `genl`
  edge subsumed by a route of two edges or more.  Nil for anything else and nil with the
  toggle off.  The read is of belief, so withholding the mint while the specific membership
  is believed is a function of the current state and arrival order cannot decide which
  records the KB holds (`every-arrival-order-reaches-the-same-belief`).  Answers are
  unchanged either way (docs/argtypes.md).  With `ok?`, the first subsuming record whose
  handle `ok?` accepts: a stored mint asks for one that does not rest on it
  (`special/withdrawable-mint`)."
  ([kb sentence context] (subsumed-mint kb sentence context (constantly true)))
  ([kb sentence context ok?]
   (when *prune-subsumed-mints?*
     (cond
       (and (= 1 (nm/arity sentence)) (symbol? (nm/functor sentence))
            (symbol? (first (nm/args sentence))))
       (subsuming-membership kb (nm/functor sentence) (first (nm/args sentence)) context ok?)

       (and (= 'genl (nm/functor sentence)) (= 3 (count sentence))
            (symbol? (nth sentence 1)) (symbol? (nth sentence 2)))
       (subsuming-edge kb (nth sentence 1) (nth sentence 2) context ok?)))))

(defn subsumer-reads
  "The handles whose records `subsumed-mint` can fetch when asked about the minted
  `sentence` in `context`: for `(t x)`, the stored `(p x)` of each unary predicate `p`
  holding `x` other than `t`; for `(genl x t)`, every stored `genl` edge out of `x` and
  the supporters of each edge out of `x` that `context` sees.  A superset, read off the
  index and the taxonomy with no subtype, visibility or belief test, for a caller hinting
  a record store (`special/subsumed-mint-blocks`).  Empty where `subsumed-mint` answers
  nil without a read."
  [kb sentence context]
  (let [idx (:index kb)]
    (when *prune-subsumed-mints?*
      (cond
        (and (= 1 (nm/arity sentence)) (symbol? (nm/functor sentence))
             (symbol? (first (nm/args sentence))))
        (let [t (nm/functor sentence) x (first (nm/args sentence))]
          (for [p (reads/as-stored-unary-predicates idx x)
                :when (and (symbol? p) (not= p t))
                h (reads/as-stored-with-args idx p {1 x})]
            h))

        (and (= 'genl (nm/functor sentence)) (= 3 (count sentence))
             (symbol? (nth sentence 1)) (symbol? (nth sentence 2)))
        (let [tax (reasoning/taxonomy kb)
              x   (nth sentence 1)]
          (concat (reads/as-stored-with-args idx 'genl {1 x})
                  (for [s (tax/direct-genls tax x context)
                        :when (symbol? s)
                        h (tax/genl-edge-supporters tax x s context)]
                    h)))))))

(defn- entailment-cascade
  "Every sentence the argument declarations would mint over `sentence` in `context`, and
  over those mints in turn: `{:mints [sentence …] :readers {functor reader}}`.

  This is the closure `special/entail-arg-type` walks as it materializes, computed before
  anything is stored.  A mint draws its own entailments, so a one-level check would pass a
  sentence whose second consequence the KB cannot hold.  The walk terminates on `seen`: a
  mint is a `(t x)` or a `(genl x t)` over names the KB already holds, and each sentence is
  expanded once.  One declaration reader per functor is kept and handed back, since a reader
  memoizes for the life of one caller.  A membership the cascade itself adds is not threaded
  into `types`; `settle` decides a clash between two mints once both are placed.  Seeded with
  the caller's reader and its first level (`seed`), so a sentence whose declarations mint
  nothing further costs no retrieval (`assert_cost_test`)."
  [kb sentence context types decls seed]
  (let [level (into [] (comp (map :assert) (distinct)) seed)]
    (loop [frontier level
           readers  {(nm/functor sentence) decls}
           seen     (conj (set level) sentence)
           mints    level]
      (if-let [s (first frontier)]
        (let [f'    (nm/functor s)
              rs    (if (contains? readers f')
                      readers
                      (assoc readers f' (declaration-reader kb f' context)))
              es    (constraint-entailments kb s context types (get rs f'))
              fresh (into [] (comp (map :assert) (remove seen) (distinct)) es)]
          (recur (into (vec (rest frontier)) fresh)
                 rs
                 (into seen fresh)
                 (into mints fresh)))
        {:mints mints :readers readers}))))

(defn- write-clash
  "The first disjointness clash between two memberships of one write — `sentence` and
  the `mints` its cascade draws — as a violation naming the other member in
  `:clashes-with`, or nil.  Neither member is stored when the entry point asks, so no
  stored-content reader finds the pair; `try-assert` asks this (`*refuse-clashes?*`)."
  [kb sentence context mints]
  (let [tax (reasoning/taxonomy kb)
        ms  (filterv #(and (= 1 (nm/arity %)) (symbol? (nm/functor %))
                           (not= 'not (nm/functor %)))
                     (cons sentence mints))]
    (first
     (for [a ms
           :let [disjoint? (tax/separation-test tax (nm/functor a) context)]
           :when disjoint?
           b ms
           :when (and (not= a b) (= (nm/args a) (nm/args b)) (disjoint? (nm/functor b)))]
       {:type :disjoint :sentence b :types [(nm/functor b) (nm/functor a)]
        :entailed-from sentence
        :clashes-with [{:sentence a :context context}]
        :message (str "arg constraint: " (nm/print-key sentence) " entails "
                      (nm/print-key b) ", disjoint from " (nm/print-key a))}))))

(defn- entailment-check
  "The entailment reading's half of the entry point check:
  `{:entailments [{:assert …} …] :refusal v}`, what `sentence`'s argument declarations draw
  over it and the first consequence of those declarations the KB could not admit.  Nil with
  the toggle off, which is `constraint-entailments`' answer there.

  With the entailment on, `args-problem`'s symbol arm yields (`entailment-covers?`), so the
  refusal sits on a consequence: the entry point refuses `sentence` exactly when it would
  refuse what `sentence` entails.  The question is asked before the store, because
  `special/entail-arg-type` runs after the triggering sentex exists and drops a mint whose
  violation names no opposing sentex.  A clash with a believed membership, or between two
  mints of one cascade, refuses nothing: `settle` decides that nogood.

  The violation returned is the mint's own, with the entailing sentence in `:entailed-from`.
  Only the definitional checks run; naming, well-formedness and edge stratification run in
  `special/inadmissible`.  One walk of the declarations serves both halves, so a second
  `constraint-entailments` call would read the functor's declarations twice per assert
  (`assert_cost_test`)."
  [kb sentence context types decls]
  (when *assertive-arg-types?*
    (let [seed (constraint-entailments kb sentence context types decls)]
      ;; The common assert draws no entailment (its functor carries no visible
      ;; declaration).  An empty seed makes the cascade's frontier empty, so `mints` is
      ;; exactly the seed and the refusal `keep` over it is nil — computing the cascade
      ;; and the `keep` at all is the same `{:entailments [] :refusal nil}` reached
      ;; without reading anything.
      (if (empty? seed)
        {:entailments seed :refusal nil}
        (let [{:keys [mints readers]} (entailment-cascade kb sentence context types decls seed)]
          {:entailments seed
           :refusal
           (or (first
                (keep (fn [m]
                        ;; a mint a stored, more specific membership withholds is never
                        ;; stored, and that membership was admitted under every
                        ;; declaration over `m`'s type (`special/entail-arg-type`)
                        (when-let [p (and (not (subsumed-mint kb m context))
                                          (constraint-problem kb m context types
                                                              (get readers (nm/functor m))
                                                              entry-refuses?))]
                          (assoc p :entailed-from sentence
                                 :message (str "arg constraint: " (nm/print-key sentence)
                                               " entails " (nm/print-key m)
                                               ", which cannot be admitted — " (:message p)))))
                      mints))
               (when *refuse-clashes?* (write-clash kb sentence context mints)))})))))

(defn- refusal
  "The ex-info `constraint-checks` throws for violation `v` found in `context`: `v` under
  its own `:type`, or, for a clash that only `*refuse-clashes?*` refuses and for an
  argument conviction under it, `:definitional-clash` with the clash kind in
  `:violation`, each other member in `:clashes-with`, as `{:handle :sentence :context}`
  when it is stored and without `:handle` when it is part of the write (`write-clash`),
  and the kind's own keys in `:detail`.  An argument conviction's members are the
  memberships of its `:disjoint-with` type."
  [kb context v]
  (if (or (arbitrable? v) (contains? v :clashes-with)
          (and *refuse-clashes?* (contains? argument-conviction-kinds (:type v))))
    (ex-info (str "definitional clash: " (:message v))
             {:type          :definitional-clash
              :violation     (:type v)
              :sentence      (:sentence v)
              :entailed-from (:entailed-from v)
              :clashes-with  (into (vec (:clashes-with v))
                                   (map (fn [h]
                                          (let [s (p/get-sentex (:records kb) h)]
                                            {:handle h :sentence (sx/sentence-of s)
                                             :context (:context s)})))
                                   (concat (opposing-handles v)
                                           (when-let [t' (:disjoint-with v)]
                                             (membership-handles kb t' (:arg v)
                                                                 (or (:placed-in v) context)))))
              :detail        (dissoc v :weighed? :message :sentence :entailed-from :clashes-with
                                     :opposing-handle :opposing-handles :type)})
    (ex-info (:message v) (dissoc v :message :weighed?))))

(defn- context-application-contexts
  "The contexts the declarations of the context application `form` are read through: the
  `genlCx` ancestors of the context it reifies into.  Those are the context itself
  (`nat/context-for-check`, empty before the first write), each context a believed
  `(contextArgGenlCx F pos)` places it under, and CxUniverse.  A declaration stated in a
  monad the slice is a subcontext of therefore binds the slice's arguments."
  [kb form]
  (let [f  (nm/functor form)
        ks (when (symbol? f)
             (keep (fn [sx]
                     (let [[_ _ pos] (:sentence sx)
                           c (when (and (integer? pos) (pos? (long pos))
                                        (< (long pos) (count form)))
                               (nth form pos nil))]
                       (when (and (symbol? c) (not= c nat-read/universal-context))
                         c)))
                   (kb/sentexes-matching kb (list 'contextArgGenlCx f '?pos) '?ctx)))]
    (distinct (concat [nat-read/universal-context (nat/context-for-check kb form)] ks))))

(defn- declarations-over
  "`declaration-reader`'s reader over each context of `contexts`: a declaration visible
  from any of them is read, and the `::stored?` presence check is the index's, one answer
  for all of them."
  [kb pred contexts]
  (let [counts  (volatile! {})
        readers (mapv #(declaration-reader kb pred % counts) contexts)]
    (fn
      ([kind] (into [] (mapcat #(% kind)) readers))
      ([op functor]
       (case op
         ::counts counts
         ::stored? (boolean (some #(% ::stored? functor) readers)))))))

(defn- memberships-over
  "A `term -> memberships` reader over each context of `contexts`, the types the union of
  what each sees.  `:context` is CxUniverse, whose `genl` closure is every context's, an
  over-selection no check refuses on."
  [kb contexts]
  (let [readers (mapv #(kb/membership-reader kb %) contexts)
        cache   (volatile! {})]
    (fn [term]
      (if-some [m (get @cache term)]
        m
        (let [ms (mapv #(% term) readers)
              m  {:types   (vec (distinct (mapcat :types ms)))
                  :tax     (:tax (first ms))
                  :context nat-read/universal-context
                  :isa     (volatile! {})}]
          (vswap! cache assoc term m)
          m)))))

(defn context-application-problem
  "The first violation of the context function's argument declarations by the arguments of
  the ground context application `form`, or nil.  The three arms are `argument-problem`,
  `args-quoted-problem` and `application-input-problem`, read over `form` in the spelling
  it reifies in (`nat/context-form`).  The declarations and the argument memberships are
  read through the asserting context's `genlCx` ancestors
  (`context-application-contexts`), so a declaration stated in a nearer context binds the
  application's arguments.  A **symbol** argument is convicted by a believed type the
  taxonomy separates from the declared one, and a **value** by its kind."
  [kb form]
  (when (nat/context-application? form)
    (binding [argument/*assertive-arg-types?* false]
      (let [chk      (nat/context-form kb form)
            contexts (context-application-contexts kb chk)
            context  nat-read/universal-context
            types    (memberships-over kb contexts)
            decls    (declarations-over kb (nm/functor chk) contexts)]
        (or (argument-problem kb chk context types decls some?)
            (args-quoted-problem kb chk context types decls)
            (application-input-problem kb chk context types decls))))))

(defn check-context-application
  "Throw `context-application-problem`'s violation as `refusal` throws it — `:arg-type` at
  `assert`, a `:definitional-clash` carrying `:violation :arg-type` under
  `*refuse-clashes?*`.  `assert`, `assert-inert` and `check` read it before the context
  reifies, and a read naming the application reads it too (docs/context-nat.md)."
  [kb form]
  (when-let [p (context-application-problem kb form)]
    (throw (refusal kb nat-read/universal-context p))))

;; ---- the argument constraints a rule's variables carry -------------------
;; `args-problem` passes over every argument of a rule, since each is a variable.  This arm
;; holds the positions one variable stands in to each other, so a variable typed `string`
;; in an antecedent and placed into `(genl ?x ?string)` is convicted before anything fires.
;; `assert` stores such a rule and holds it inert in `:out` (`argument-conviction`);
;; `try-assert` refuses it (docs/argtypes.md, "A rule whose variable no term can fill is
;; held inert").
;;
;; - A position a `genlArg` names asks for a `unary_predicate`.  Every position asks for
;;   what the `argAndRest` declarations covering it name; on a `type_relation_predicate`
;;   that is `predicate` from core.txt's `(args ?relation predicate)`.
;; - Instance constraint against instance constraint only: `(disjoint T U)` means two types
;;   share no instance.  Two subtype constraints are left alone, since a type below two
;;   disjoint types is empty and nothing refuses an empty type.
;; - Positive literals only: a negated antecedent says the variable does not fill the
;;   position.  An existential's variables are local and are skipped.
;; - `arg`, `genlArg`, and `quotedArg` at a kind whose expressions denote themselves
;;   (`self-denoting-kinds`).  `quotedArg` at any other kind, `quotedArg` against
;;   `quotedArg`, `interArg` (its trigger is a demand, not a fact) and `arg` against
;;   `genlArg` beyond the `unary_predicate` mapping convict nothing.  Each has a witness in
;;   `rule_variable_arg_test`; docs/taxonomy.md lists them.

(def ^:private collection-type
  "The type a **type-level** argument position asks its filler to be an instance of.
  Every type in the KB is asserted a `unary_predicate` as the schema loads, so this is
  what `genlArg`'s \"a subtype of T\" amounts to as a membership, and a membership is
  what `disjoint` separates."
  'unary_predicate)

(defn- binding-literals
  "The literals of rule `inner` that **bind** its variables: every positive antecedent,
  plus the consequent."
  [inner]
  (conj (into []
              (remove #(or (sx/negation? %) (sx/unknown? %) (sx/there-exists? %)))
              (rules/antecedents inner))
        (rules/consequent inner)))

(def ^:private self-denoting-kinds
  "The value kinds whose literals denote themselves.  A `quotedArg` demand at one of these,
  or at a type below one, asks for a literal that is an instance of the demanded type, so
  the rule arm reads it as an instance demand (`literal-variable-constraints`)."
  '[string number])

(defn- self-denoting?
  "Is the type `t` one of `self-denoting-kinds` or below one, as seen from `context`?"
  [tax t context]
  (boolean (some #(or (= t %) (tax/genl? tax t % context)) self-denoting-kinds)))

(defn- literal-reader
  "`[decls type-rel?]` for the functor `pred` read from `context`: its
  `declaration-reader`, and whether `pred` is a `type_relation_predicate` there."
  [kb pred context]
  (pass-read [pred context]
             #(vector (declaration-reader kb pred context)
                      (boolean (seq (res/matches-visible kb (list 'type_relation_predicate pred) context))))))

(defn- pending-constraints
  "The constraints an argument declaration not yet stored places on the variables `as`
  of a literal on `pred`, read from `context`.  `dm` is the declaration's demand
  (`declaration-demand`, or an `:arg-type` `covering-demands` one, which types every
  position from its `:from`); it binds the literal when its predicate is `pred` or above
  it.  A conditional demand, `interArg`'s or `interArgEqual`'s, places none."
  [tax dm pred as context]
  (when (and dm (nil? (:trigger-pos dm))
             (or (= pred (:pred dm)) (tax/genl? tax pred (:pred dm) context)))
    (if-let [from (:from dm)]
      (for [[i a] (map-indexed vector as)
            :let  [n (inc i)]
            :when (and (sx/variable? a) (<= from n))]
        [a {:position n :pred pred :via (:pred dm) :type (:type dm) :level :arg}])
      (let [n (:pos dm)
            a (arg-at as n)
            c {:position n :pred pred :via (:pred dm)}]
        (when (sx/variable? a)
          (case (:kind dm)
            :arg-type        [[a (assoc c :type (:type dm) :level :arg)]]
            :arg-genl        [[a (assoc c :type collection-type :level :genlArg)]]
            :quoted-arg-type (when (self-denoting? tax (:type dm) context)
                               [[a (assoc c :type (:type dm) :level :quoted)]])
            nil))))))

(defn- literal-variable-constraints
  "The memberships one literal demands of the variables sitting in its arguments, as
  `[[variable {:type T :position n :pred P :via V :level :arg|:genlArg|:kind|:quoted}] …]`.

  Four sources: an `(arg P n T)` declaration types the filler directly; a position a
  `genlArg` names types it as a `unary_predicate`; each `argAndRest` declaration covering the
  position types it (an `args` through its `(argAndRest P 1 T)` twin; on a
  `type_relation_predicate`, `predicate` at `:level :kind`); a `(quotedArg P n T)` at a type
  `self-denoting?` accepts types it as a `T` literal.  `pending`, when given, is the demand
  of a declaration not yet stored, read as stored (`pending-constraints`).  `:via` names the
  super-predicate a constraint was written of.  Declarations are walked in
  `in-content-order`.

  A literal whose functor is a variable contributes nothing: `declaration-reader` would read
  `?pred` as a match pattern and return every `arg` declaration in the KB.  A generated
  rule's declarations are read when its functor is ground."
  [kb lit context pending]
  (let [pred (nm/functor lit)
        as   (vec (nm/args lit))]
    (when (and (sequential? lit) (symbol? pred) (not (sx/variable? pred))
               (some sx/variable? as))
      (let [tax             (reasoning/taxonomy kb)
            [decls type-rel] (literal-reader kb pred context)
            of-kind         (fn [kind mk]
                              (for [m     (in-content-order (decls kind))
                                    :let  [b (nth m 1)
                                           n (get b '?n)
                                           a (arg-at as n)]
                                    :when (and (sx/variable? a) (symbol? (get b '?type)))]
                                [a (mk m b n)]))]
        (concat
         (of-kind 'arg
                  (fn [m b n] {:type (get b '?type) :position n :pred pred
                               :via (declared-of m) :level :arg}))
         (of-kind 'genlArg
                  (fn [m _ n] {:type collection-type :position n :pred pred
                               :via (declared-of m) :level :genlArg}))
         (filter (fn [[_ c]] (self-denoting? tax (:type c) context))
                 (of-kind 'quotedArg
                          (fn [m b n] {:type (get b '?type) :position n :pred pred
                                       :via (declared-of m) :level :quoted})))
         (let [tails (for [m     (in-content-order (decls 'argAndRest))
                           :let  [b (nth m 1) s (get b '?start) t (get b '?type)]
                           :when (and (integer? s) (pos? s) (symbol? t) (not (sx/variable? t)))]
                       [s t (declared-of m)])]
           (for [[i a] (map-indexed vector as)
                 :when (sx/variable? a)
                 :let  [n (inc i)]
                 [s t via] tails
                 :when (<= s n)]
             [a {:type t :position n :pred pred :via via :level (if type-rel :kind :arg)}]))
         (pending-constraints tax pending pred as context))))))

(defn- variable-constraints
  "`variable -> [{…} …]` over `literals`, in literal order — the whole of what a rule's
  own text, its declarations and the `pending` demand say its variables have to be."
  [kb literals context pending]
  (reduce (fn [acc lit]
            (reduce (fn [acc [v c]] (update acc v (fnil conj []) c))
                    acc
                    (literal-variable-constraints kb lit context pending)))
          {} literals))

(defn- variable-constraint-clause
  "How a conviction names one constraint it found — **a string (arg 2 of
  comment)**, **a predicate (arg 2 of genl, a type_relation_predicate)** for a position
  whose demand comes from the relation kind rather than from a position declaration, or **a
  string literal (arg 1 of p, constrained with quotedArg)**.  Carries `via-clause` for a
  constraint that descended from a super-predicate, exactly as `args-problem`'s message
  does."
  [{:keys [type position pred via level]}]
  (str (case level
         :arg     (str "a " type)
         :genlArg "a type"
         :kind    (str "a " type)
         :quoted  (str "a " type " literal"))
       " (arg " position " of " pred
       (case level
         :genlArg (str ", constrained with genlArg" (via-clause via pred))
         :quoted  (str ", constrained with quotedArg" (via-clause via pred))
         :kind    ", a type_relation_predicate"
         (via-clause via pred))
       ")"))

(defn- variable-clash-problem
  "The first pair of constraints on one of rule `inner`'s variables that no term
  satisfies at once, read from `context`, or nil.  `pending` is an optional declaration
  demand read as stored (`pending-constraints`).

  Only two **instance** demands can convict: `disjoint` says two types share no
  instance, and a membership is what each of these constraints asks for — the
  `unary_predicate` a type-level position asks for included.  A pair of two quoted
  demands is not read.  Variables are taken in name order and each one's constraints in
  literal-then-content order, so a rule several of whose variables clash is convicted for
  the same one every time."
  ([kb inner context] (variable-clash-problem kb inner context nil))
  ([kb inner context pending]
   (let [taxo   (reasoning/taxonomy kb)
         by-var (variable-constraints kb (binding-literals inner) context pending)]
     (first
      ;; `name-key`, not `str`: a rule variable is a symbol, and saying so is what keeps
      ;; the key out of the class an ambient `*print-length*` can collapse
      (for [v     (sort-by nm/name-key (keys by-var))
            :let  [cs (get by-var v)]
            :when (< 1 (count cs))
            [i a] (map-indexed vector cs)
            b     (drop (inc i) cs)
            :when (and (not= (:type a) (:type b))
                       (not (= :quoted (:level a) (:level b)))
                       (pass-read [::disjoint (:type a) (:type b) context]
                                  #(tax/disjoint? taxo (:type a) (:type b) context)))]
        {:type :arg-variable :sentence inner :variable v
         :expected [(:type a) (:type b)]
         :message (str "arg constraint: " v " must be " (variable-constraint-clause a)
                       " and " (variable-constraint-clause b)
                       ", and the two types are disjoint")})))))

(defn- check-variable-constraints!
  "Under `*refuse-clashes?*`, throw `:definitional-clash` with `:violation :arg-variable`
  when a variable of rule `inner` carries two argument constraints no term can satisfy
  together (`variable-clash-problem`).  Otherwise nothing: `assert` stores the rule and
  holds it inert (`argument-conviction`)."
  [kb inner context]
  (when *refuse-clashes?*
    (when-let [p (variable-clash-problem kb inner context)]
      (throw (refusal kb context (assoc p :clashes-with []))))))

(defn- rules-on
  "The handles of the stored rules with an antecedent or a consequent on one of the
  predicates `preds`, read over every context: the rules a declaration on one of `preds`
  can constrain the variables of (`variable-clash-problem`).  The read covers every
  context because the handles are a candidate superset, each decided again from its own
  context (`rule-conviction`)."
  [kb preds]
  (let [idx (:index kb)]
    (for [p preds
          h (concat (reads/as-stored-rules-by-antecedent-global idx p)
                    (reads/as-stored-rules-by-consequent-global idx p))]
      h)))

(defn- declared-positions-global
  "`[{position #{type …}} kind-types]` for the functor `pred`, read as stored over every
  context: the type each `arg`, `genlArg` or `quotedArg` declaration on `pred` or a
  predicate above it places on a position, as `literal-variable-constraints` reads it,
  and the set of every `argAndRest` type on `pred` or above it, which bounds what that
  reading places on any position.
  A superset of what `literal-reader` reads from any one context.  The declaring
  predicates above `pred` are read off one memo per kind for the pass
  (`tax/genls-global-among`), so a pass costs the `genl` edges above its functors once
  rather than a closure per functor."
  [kb tax pred]
  (let [idx    (:index kb)
        hint   (pass-read ::prefetcher #(cap/prefetcher (:records kb)))
        by-pos (for [kind  '[arg genlArg quotedArg]
                     :let  [declaring (tax/props tax (tax/arg-declaration-props kind))]
                     sup   (when (seq declaring)
                             (tax/genls-global-among tax pred declaring
                                                     (pass-read [::declaring kind declaring] #(volatile! {}))))
                     f     (tax/specs-global tax kind)
                     h     (cap/hinting hint cap/recovery-hint-chunk
                                        (reads/as-stored-with-args idx f {1 sup}))
                     :let  [s (:sentence (p/get-sentex (:records kb) h))
                            [_ _ n t] s]
                     :when (and (seq? s) (= 4 (count s)) (symbol? t) (not (sx/variable? t)))
                     ty    (case kind
                             arg       [t]
                             genlArg   [collection-type]
                             quotedArg (when (some #(or (= t %) (tax/genl?-global tax t %)) self-denoting-kinds)
                                         [t]))]
                 [n ty])]
    [(reduce (fn [m [n t]] (update m n (fnil conj #{}) t)) {} by-pos)
     (into #{}
           (let [declaring (tax/props tax (tax/arg-declaration-props 'argAndRest))]
             (for [sup (when (seq declaring)
                         (tax/genls-global-among tax pred declaring
                                                 (pass-read [::declaring 'argAndRest declaring] #(volatile! {}))))
                   f   (tax/specs-global tax 'argAndRest)
                   h   (reads/as-stored-with-args idx f {1 sup})
                   :let [[_ _ _ t :as s] (:sentence (p/get-sentex (:records kb) h))]
                   :when (and (seq? s) (= 4 (count s)) (symbol? t) (not (sx/variable? t)))]
               t)))]))

(defn- clash-possible?
  "Can a reader at some context read a clash between two constraints on one of rule
  `inner`'s variables (`variable-clash-problem`)?  The constraints are read over every
  context as stored (`declared-positions-global`), and a pair is tested unscoped with no
  `siblingDisjointException` (`tax/separation-test`), so false means no context
  convicts the rule.  Each read, a type's test among them, is held in `*pass-reads*`."
  [kb inner]
  (let [tax    (reasoning/taxonomy kb)
        by-var (reduce
                (fn [acc lit]
                  (let [pred (nm/functor lit)
                        as   (nm/args lit)]
                    (if (and (sequential? lit) (symbol? pred) (not (sx/variable? pred))
                             (some sx/variable? as))
                      (let [[by-pos kind-types] (pass-read [::declared pred] #(declared-positions-global kb tax pred))]
                        (reduce (fn [acc [i a]]
                                  (if (sx/variable? a)
                                    (update acc a (fnil into #{})
                                            (into (set (get by-pos (inc i))) kind-types))
                                    acc))
                                acc (map-indexed vector as)))
                      acc)))
                {} (binding-literals inner))]
    (boolean
     (some (fn [ts]
             (let [ts (vec ts)]
               (some (fn [i]
                       (when-let [test (pass-read [::separation (ts i)]
                                                  #(tax/separation-test tax (ts i) nil (constantly false)))]
                         (some #(pass-read [::separated (ts i) %] (fn [] (test %)))
                               (subvec ts (inc i)))))
                     (range (count ts)))))
           (vals by-var)))))

(defn- rule-conviction
  "`variable-clash-problem` of the stored rule `sx`, read from its own context, with the
  variable in the rule's author spelling where its varmap names one, or nil.  Under a
  pass (`*pass-reads*`), a rule `clash-possible?` clears is not read from its context."
  [kb sx]
  (let [inner (rules/inner-rule (sx/sentence-of sx))]
    (when-let [p (when (or (nil? *pass-reads*) (clash-possible? kb inner))
                   (variable-clash-problem kb inner (:context sx)))]
      (update p :variable #(get (:varmap sx) % %)))))

;; ---- a declaration against the tuples it constrains ------------------------

(def ^:private named-tuple-count
  "How many convicted tuples `declaration-conflict` names."
  10)

(defn- declaration-demand
  "What the argument declaration `chk` demands of its predicate's tuples, or nil:
  `{:kind :pred :pos :type}`, the kind being the violation a tuple breaking it is
  convicted of, with `:trigger-pos` and `:trigger-type` for an `interArg` and
  `:trigger-pos` and `:trigger-value` for an `interArgEqual`, which demands what `arg`
  does of the tuples its value triggers.  `arg1`, `arg2` and `arg3` read as `arg` at
  their position."
  [chk]
  (let [[f pred a b c d] chk
        n (nm/arity chk)
        m (case f
            arg              (when (= 3 n) {:kind :arg-type :pos a :type b})
            (arg1 arg2 arg3) (when (= 2 n) {:kind :arg-type :pos ('{arg1 1 arg2 2 arg3 3} f) :type a})
            genlArg          (when (= 3 n) {:kind :arg-genl :pos a :type b})
            quotedArg        (when (= 3 n) {:kind :quoted-arg-type :pos a :type b})
            interArg         (when (= 5 n) {:kind :inter-arg-type :pos c :type d
                                            :trigger-pos a :trigger-type b})
            interArgEqual    (when (and (= 5 n) (pos-int? a))
                               {:kind :arg-type :pos c :type d :trigger-pos a :trigger-value b})
            nil)]
    (when (and m (symbol? pred) (not (sx/variable? pred)) (pos-int? (:pos m))
               (symbol? (:type m)) (not (sx/variable? (:type m))))
      (assoc m :pred pred))))

(defn- covering-demands
  "The per-argument demands a covering declaration `chk` makes of its predicate's tuples,
  each with `:from`, the first position it types, in place of `:pos`: `args` and
  `argAndRest` as `arg`, `argsGenl` and `argAndRestGenl` as `genlArg`, and `interArgs`
  and `interArgAndRest` as an `interArg` target at every position from the start.  Nil
  for any other declaration."
  [chk]
  (let [[f pred a b] chk
        n (nm/arity chk)
        m (case f
            args            (when (= 2 n) {:kind :arg-type :from 1 :type a})
            argsGenl        (when (= 2 n) {:kind :arg-genl :from 1 :type a})
            interArgs       (when (= 2 n) {:kind :inter-arg-type :from 1 :type a})
            argAndRest      (when (= 3 n) {:kind :arg-type :from a :type b})
            argAndRestGenl  (when (= 3 n) {:kind :arg-genl :from a :type b})
            interArgAndRest (when (= 3 n) {:kind :inter-arg-type :from a :type b})
            nil)]
    (when (and m (symbol? pred) (not (sx/variable? pred)) (pos-int? (:from m))
               (symbol? (:type m)) (not (sx/variable? (:type m))))
      (assoc m :pred pred))))

(defn- breaks-demand?
  "Does the argument `x`, read from `context`, break the demand `dm` at its position?  The
  fact direction's per-argument test: a separated type for `arg` and an `interArg`
  target (`outside-declared-type?`, which also convicts a value for `arg`), a type the
  taxonomy separates from the declared one or an individual outside the hierarchy for
  `genlArg` (`genls-problem`'s individual floor), and a kind outside the declared
  syntactic type for `quotedArg` (`quoted-outside?`).  The individual floor is a global
  read (`tax/genl?-global`) for `genls-problem`'s reason (E17_ALLOW)."
  [kb {:keys [kind type]} tax types x context]
  (case kind
    :arg-type       (outside-declared-type? kb tax types x type context)
    :inter-arg-type (and (checkable-term? x) (separated-type kb tax types x type context))
    :arg-genl       (and (checkable-term? x)
                         (if (tax/genl? tax x 'thing context)
                           ((tax/disjointness-test tax type context) x)
                           (and (nm/individual? x) (not (tax/genl?-global tax x 'thing)))))
    :quoted-arg-type (quoted-outside? kb tax x type context)))

(defn- believed-reader
  "A `(fn [handles vantage])`: does `vantage`, or a context below it, believe every handle
  of `handles` (`res/believed-at?`)?  Below `vantage` an `except` can hide a handle or take
  a defeat out of force, so the contexts read are one per reader class the contexts
  stating an `except` split them into (`tax/reader-classes`).  One `exc/belief-hidden-fn` is held per context
  for a caller's one pass over many handles."
  [kb]
  (let [tms  (reasoning/tms kb)
        tax  (reasoning/taxonomy kb)
        idx  (:index kb)
        hid  (memoize #(exc/belief-hidden-fn kb %))
        ex?  (reads/stores-any? idx sx/except-functor)
        at   (memoize (fn [v]
                        (if ex?
                          (let [under (set (tax/context-down tax v))]
                            (vals (tax/reader-classes
                                   tax v under
                                   (first (reads/as-stored-contexts-with-functor idx sx/except-functor under)))))
                          [v])))]
    (fn [handles v]
      (and (every? #(jtms/in? tms %) handles)
           (some (fn [c] (let [hidden? (hid c)] (not-any? #(and hidden? (hidden? %)) handles)))
                 (at v))))))

(defn- declaration-conflict
  "The definitional clash the argument declaration `chk` written in `context` forms with
  the believed tuples it constrains, as a violation of the declaration's kind naming up to
  ten tuples in `:clashes-with` and the count in `:count`, or nil.  `try-assert` asks this
  (`*refuse-clashes?*`); `assert` stores the declaration.

  The tuples are those of the declared predicate and of each predicate below it through
  `genl` (`tax/specs-global`), stated in a context `context` sees or one that sees `context`.
  The test is `breaks-demand?`, asked once per distinct atomic argument at the position and
  context, over the trie children read in every context
  (`reads/as-stored-atoms-at-global`), and only a convicted argument's tuples are read: a
  tuple in a context `context` sees from `context`, one below it from its own context.  A
  value at the position is read off the functor.  An
  `interArg` tuple is convicted only where its trigger argument believes the trigger type,
  and an `interArgEqual` tuple only where its trigger argument is the value."
  [kb chk context]
  (when-let [{:keys [pred pos type trigger-pos trigger-type trigger-value] :as dm} (declaration-demand chk)]
    (let [tax     (reasoning/taxonomy kb)
          idx     (:index kb)
          recs    (:records kb)
          held?   (believed-reader kb)
          up      (set (tax/context-up tax context))
          seen    (when-not (tax/root-context? context) (into up (tax/context-down tax context)))
          memo    (volatile! {})
          readers (fn [v] (or (get @memo v)
                              (let [r (kb/membership-reader kb v)] (vswap! memo assoc v r) r)))
          vantage (fn [c] (if (contains? up c) context c))
          tuple?  (fn [s v types]
                    (and (sx/positive-fact? s) (held? [(:id s)] v)
                         (or (nil? trigger-pos)
                             (let [tr (arg-at (vec (nm/args (:sentence s))) trigger-pos)]
                               (if trigger-type
                                 (and tr (checkable-term? tr)
                                      (kb/isa-among? (types tr) trigger-type))
                                 (= trigger-value tr))))))
          ;; every predicate below `pred` in some context, each tuple's predicate tested
          ;; from its vantage: a `genl` edge stated below `context` puts a predicate
          ;; under `pred` there
          specs   (nm/sort-by-content-key nm/name-key compare (tax/specs-global tax pred))
          under?  (fn [p v] (or (= p pred) (tax/genl? tax p pred v)))
          atoms   (for [p     specs
                        x     (nm/sort-by-content-key nm/print-key compare
                                                      (filter sx/indexable-term?
                                                              (reads/as-stored-atoms-at-global idx p pos)))
                        c     (nm/sort-by-content-key nm/name-key compare
                                                      (if seen
                                                        (reads/as-stored-contexts-with-arg-in idx p pos x seen)
                                                        (reads/as-stored-contexts-with-arg-global idx p pos x)))
                        :let  [v     (vantage c)
                               types (readers v)]
                        :when (and (under? p v) (breaks-demand? kb dm tax types x v))
                        h     (reads/as-stored-with-args-in idx p {pos x} #{c})
                        :let  [s (p/get-sentex recs h)]
                        :when (tuple? s v types)]
                    s)
          ;; a value has no argument root, so its tuples are read off the functor
          values  (for [p     specs
                        :let  [vs (into #{} (remove sx/indexable-term?)
                                        (reads/as-stored-atoms-at-global idx p pos))]
                        :when (seq vs)
                        h     (reads/as-stored-with-functor-in idx p seen)
                        :let  [s (p/get-sentex recs h)
                               x (some-> s :sentence nm/args vec (arg-at pos))]
                        :when (contains? vs x)
                        :let  [v     (vantage (:context s))
                               types (readers v)]
                        :when (and (under? p v) (breaks-demand? kb dm tax types x v) (tuple? s v types))]
                    s)
          broken  (concat atoms values)
          n       (count broken)]
      (when (pos? n)
        (let [named (take named-tuple-count
                          (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)])
                                                  compare broken))]
          {:type (:kind dm) :sentence chk :position pos :expected type :count n
           :clashes-with (mapv (fn [s] {:handle (:id s) :sentence (:sentence s) :context (:context s)})
                               named)
           :message (str "arg constraint: " (nm/print-key chk) " is broken by " n
                         " stored tuple" (when (< 1 n) "s") " at argument " pos ", among them "
                         (nm/print-key (:sentence (first named))))})))))

(defn- rule-declaration-conflict
  "The first stored, believed rule that the argument declaration `chk` written in `context`
  would convict, read with `chk`'s demand as stored (`variable-clash-problem`): its
  `declaration-demand`, or for `args` and `argAndRest` the `:arg-type` covering demand
  (`covering-demands`).  Returns an `:arg-variable` violation naming the rule in
  `:clashes-with`, or nil.  `try-assert` asks
  this (`*refuse-clashes?*`).  The rules read are those on the declared predicate and the
  predicates below it (`rules-on`), stated in `context` or a context below it, in content
  order, each read from its own context.  The predicates below are read over every
  context (`tax/specs-global`), since a `genl` edge stated below `context` relates them
  there, and each rule's predicate is tested from the rule's own context."
  [kb chk context]
  (when-let [{pred :pred :as dm} (or (declaration-demand chk)
                                     (let [c (covering-demands chk)]
                                       (when (= :arg-type (:kind c)) c)))]
    (let [tax   (reasoning/taxonomy kb)
          recs  (:records kb)
          tms   (reasoning/tms kb)
          held? (believed-reader kb)
          down  (if (tax/root-context? context) (constantly true) (set (tax/context-down tax context)))]
      (first
       (for [rsx   (->> (for [p    (tax/specs-global tax pred)
                              rsx  (keep #(p/get-sentex recs %) (rules-on kb [p]))
                              :let [c (:context rsx)]
                              :when (and (down c)
                                         (or (= p pred) (tax/genl? tax p pred c)))]
                          rsx)
                        distinct
                        (filter #(or (not (jtms/known-datum? tms (:id %)))
                                     (held? [(:id %)] (:context %))))
                        (nm/sort-by-content-key (juxt sx/sentence-of :context)))
             :let  [v (variable-clash-problem kb (rules/inner-rule (sx/sentence-of rsx)) (:context rsx) dm)]
             :when v]
         (assoc v :sentence chk
                :clashes-with [{:handle (:id rsx) :sentence (sx/sentence-of rsx) :context (:context rsx)}]
                :message (str "arg constraint: " (nm/print-key chk) " convicts the stored rule "
                              (nm/print-key (sx/sentence-of rsx)) " — " (:message v))))))))

(def ^:private argument-declaring-kinds
  "The declaration kinds `argument-problem` reads, as `declaration-queries` keys."
  '[arg genlArg interArg interArgEqual args argsGenl argAndRest argAndRestGenl interArgs
    interArgAndRest])

(defn- below-declaration-conflict
  "The first argument conviction of `chk` read from a context below `context` that holds
  a declaration binding `chk`'s tuples, as a violation carrying that context in
  `:placed-in`, or nil.  `try-assert` asks this (`*refuse-clashes?*`): a declaration
  `context` does not see places its derived membership in the context below that sees
  both (docs/argtypes.md, \"Where a mint is placed\"), and the conviction there is the
  clash that membership forms.  Only the declarations `context` does not see are read
  there.  The declarations are read off each kind's argument root
  at the predicate and the predicates above it, narrowed to the contexts below
  `context`, so a context with no descendant reads nothing.  The predicates above are
  read over every context (`tax/genls-global`), since a `genl` edge stated below
  `context` puts the predicate under a declared one there; `argument-problem` reads each
  context's own edges."
  [kb chk context]
  (let [tax  (reasoning/taxonomy kb)
        pred (nm/functor chk)
        root? (tax/root-context? context)
        down (when-not root? (disj (set (tax/context-down tax context)) context))
        up   (set (tax/context-up tax context))]
    (when (and (symbol? pred) (or root? (seq down)))
      (let [idx  (:index kb)
            recs (:records kb)
            cs   (into (sorted-set-by #(compare (nm/name-key %1) (nm/name-key %2)))
                       (for [k argument-declaring-kinds
                             ;; every predicate above `pred` in some context: a `genl`
                             ;; edge stated below `context` puts `pred` under a declared one
                             ;; there, and `argument-problem` reads each context's own
                             p (cons pred (tax/genls-global tax pred))
                             h (if root?
                                 (reads/as-stored-with-args idx k {1 p})
                                 (reads/as-stored-with-args-in idx k {1 p} down))
                             :let [dsx (p/get-sentex recs h)]
                             :when (and dsx (not= context (:context dsx)))]
                         (:context dsx)))]
        (some (fn [c]
                (let [decls (declaration-reader kb pred c)
                      below (fn
                              ([k] (filterv #(not (contains? up (:context (nth % 2)))) (decls k)))
                              ([op functor] (decls op functor)))]
                  (some-> (argument-problem kb chk c (kb/membership-reader kb c) below some?)
                          (assoc :placed-in c))))
              cs)))))

(defn- complement-conflict
  "The `:complement` violation for the ground literal `sentence` written in `context`: a
  believed match of its complement (`(not S)` for a positive `S`, `S` for a denial) that
  `res/matches-visible` answers from `context`, whose handle `res/holding-class` reads
  `:monotonic` and whose path to the complement crosses only `genl` and `genlInverse`
  edges the reader holds at `:monotonic` (`res/contrapositive-predicates`).  Each such
  match is named in `:clashes-with`, in content order; nil when there is none.

  A positive forced-monotonic literal (`decide/forced-literal?`) is never refused here:
  it wins the negation nogood against its denial at either class (docs/nmtms.md, \"The
  forced-monotonic set\").  `try-assert` asks this (`*refuse-clashes?*`); `assert` stores
  the rebuttal and `settle` weighs it."
  [kb sentence context]
  (let [tax  (reasoning/taxonomy kb)
        s    (:sentence (res/kb-sentex kb sentence context))
        neg? (sx/negation? s)
        body (if neg? (second s) s)
        f    (when (sequential? body) (nm/functor body))]
    (when (and (symbol? f) (not= sx/not-functor f)
               (or neg? (not (decide/forced-literal? kb s))))
      (let [cmp   (sx/negate s)
            args  (vec (nm/args body))
            class (res/holding-class kb)
            ;; a match on `q` entails the complement through `q ⊑ f` (a positive
            ;; complement) or `f ⊑ q` (a denial), straight or with arguments 1 and 2
            ;; exchanged.  Either orientation holds when `context` believes `q` or `f`
            ;; symmetric.
            held? (fn [x]
                    (let [mb       (sx/underlying-body (:sentence x))
                          q        (nm/functor mb)
                          margs    (vec (nm/args mb))
                          swapped? (and (= 2 (count args)) (not= margs args) (= margs (rseq args)))
                          sym?     (or (tax/has-prop? tax :symmetric q context)
                                       (tax/has-prop? tax :symmetric f context))
                          [sub super] (if neg? [q f] [f q])
                          [straight swapped] (res/contrapositive-predicates kb sub context)]
                      (or (and (= q f) (or sym? (not swapped?)))
                          (contains? (if swapped? swapped straight) super)
                          (and sym? (contains? (if swapped? straight swapped) super)))))
            hits  (->> (res/matches-visible kb cmp context)
                       (keep (fn [[h _ x]]
                               (when (and (= :monotonic (class h)) (held? x))
                                 {:handle h :sentence (sx/sentence-of x) :context (:context x)})))
                       (distinct)
                       (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)]) compare))]
        (when (seq hits)
          {:type :complement :sentence s
           :clashes-with hits
           :message (str "complement: " (nm/print-key s) " clashes with "
                         (nm/print-key (:sentence (first hits))) ", believed :monotonic")})))))

(defn- length-conflict
  "The `:arity` violation for the positive tuple `chk` (`sx/fact-shape`) whose length
  breaks its functor's (`arity/broken-binding`), naming the bindings that state the length
  in `:opposing-handles`, or nil.  `assert` stores such a tuple in the `:out` forced set."
  [kb chk _context _strength]
  (when (sequential? chk)
    (when-let [[q n] (sx/fact-shape {:sentence (seq chk)})]
      (when-let [{:keys [length via route grounds] floor :min} (arity/broken-binding kb q n)]
        (cond-> {:type :arity :sentence chk :arguments n :via via :route route
                 :clashes-with [] :opposing-handles grounds
                 :message (str "arity: " (nm/print-key chk) " has " n " arguments, and " q
                               (if length (str " takes " length) (str " takes at least " floor))
                               (when (not= q via) (str ", bound through " via)))}
          length (assoc :length length)
          floor  (assoc :min floor))))))

(defn- mark-handles
  "The handles of the IN `(F q)` marks stating taxonomy prop `kind` of `q` that `context`
  sees, in content order of their contexts."
  [kb kind q context]
  (let [tax (reasoning/taxonomy kb)
        tms (reasoning/tms kb)]
    (->> (tax/prop-supporter-contexts tax kind q)
         (filter (fn [[h c]] (and (jtms/in? tms h) (or (nil? c) (tax/sees? tax context c)))))
         (nm/sort-by-content-key #(str (val %)) compare)
         (mapv key))))

(defn- self-tuple-conflict
  "The `:irreflexive` violation for the ground self tuple `chk` (`tuple/self-tuple?`) of a
  predicate at or below an `irreflexive` mark `context` sees (`tuple/convicting`), naming
  the mark in `:opposing-handles`, or nil.  `assert` stores the tuple and the settle places
  it as a one-member nogood."
  [kb chk context _strength]
  (let [tax (reasoning/taxonomy kb)]
    (when (and (seq (tax/props tax :irreflexive)) (sequential? chk)
               (tuple/self-tuple? {:sentence (seq chk)}))
      (when-let [q (first (tuple/convicting tax :irreflexive [(nm/functor chk)] context))]
        {:type :irreflexive :sentence chk :pred q
         :clashes-with [] :opposing-handles (mark-handles kb :irreflexive q context)
         :message (str "irreflexive: " (nm/print-key chk) " relates a term to itself, and "
                       q " is irreflexive")}))))

(defn- converse-conflict
  "The `:anti-symmetric` violation for the ground binary tuple `chk` (`tuple/binary-tuple`)
  of two distinct arguments whose believed converses under an `anti_symmetric` mark
  `context` sees (`antisymmetric-converses`) do not merge the two
  (`collision-merges?`, the write `:monotonic` at `strength` or as a forced-monotonic
  literal), naming each such
  converse in `:opposing-handles` in content order, or nil.  `assert` stores the tuple and
  the settle places the pair."
  [kb chk context strength]
  (let [tax (reasoning/taxonomy kb)]
    (when (and (seq (tax/props tax :anti-symmetric)) (sequential? chk))
      (when-let [[a b] (tuple/binary-tuple {:sentence (seq chk)})]
        (when (not= a b)
          (let [tms   (reasoning/tms kb)
                recs  (:records kb)
                mono? (or (= :monotonic strength) (decide/forced-literal? kb chk))
                hits  (->> (antisymmetric-converses kb chk context)
                           (remove (fn [[h]] (collision-merges?
                                              kb :converse
                                              {:a a :b b :h-mono? mono?
                                               :o-mono? (tuple/monotonic-member? tms h)})))
                           (nm/sort-by-content-key
                            (fn [[h via]] (let [x (p/get-sentex recs h)]
                                            (nm/print-key [(:sentence x) (:context x) via])))
                            compare))]
            (when-let [[h via] (first hits)]
              {:type :anti-symmetric :sentence chk :pred via
               :clashes-with [] :opposing-handles (mapv first hits)
               :message (str "anti_symmetric: " (nm/print-key chk) " and "
                             (nm/print-key (:sentence (p/get-sentex recs h)))
                             " relate two distinct terms both ways, and " via
                             " is anti_symmetric")})))))))

(def fact-clash-checks
  "The checks `try-assert` asks of a fact a declaration constrains, as `[violation check]`
  in the order asked, each `(check kb sentence context strength)` answering a violation or
  nil.  A grammar entry's `:clash-checks` `:fact` names one by its violation
  (`predicates/clash-checks`)."
  [[:arity length-conflict]
   [:irreflexive self-tuple-conflict]
   [:anti-symmetric converse-conflict]])

(def ^:private positional-declaration-functors
  "The declarations `declared-positions` reads positions off, less the projections
  `arg1`…`arg5`, each stored beside its `arg` twin."
  '[arg genlArg interArg interArgEqual argArg])

(defn- stranding-conflict
  "The `:arg-position` violation for a write that binds a relation's length so that
  stored, believed declarations on it name a position past that length
  (`arity/write-lengths`), each convicted under the length the write gives and not under
  the stored one, as `arg-position-problem` reads a declaration.  It names up to ten in
  `:clashes-with` and their number in `:count`, or nil.  A relation's length is read the
  same at every context, so a declaration in any context counts, and the declaring
  predicates are read off the KB-wide `tax/props` sets, each declaration then read for
  belief (`believed-reader`)."
  [kb chk mono?]
  (let [tax     (reasoning/taxonomy kb)
        idx     (:index kb)
        recs    (:records kb)
        held?   (believed-reader kb)
        memo    (volatile! {})
        readers (fn [c] (or (get @memo c)
                            (let [r (kb/membership-reader kb c)] (vswap! memo assoc c r) r)))
        props   (mapv #(tax/props tax (tax/arg-declaration-props %)) positional-declaration-functors)
        stranded
        (for [[f b] (arity/write-lengths kb chk mono? (fn [f] (some #(contains? % f) props)))
              :when (:exact b)
              k     positional-declaration-functors
              h     (reads/as-stored-with-args idx k {1 f})
              :let  [sx (p/get-sentex recs h)]
              :when (and (sx/positive-fact? sx) (held? [h] (:context sx)))
              :let  [d     (:sentence sx)
                     types (readers (:context sx))]
              :when (and (some #(false? (provers/admits-position? (unbounded-arity? types f) (:exact b) %))
                               (declared-positions d))
                         (nil? (position-problem kb d types)))]
          {:handle h :sentence d :context (:context sx)})
        n (count stranded)]
    (when (pos? n)
      (let [named (take named-tuple-count
                        (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)])
                                                compare stranded))]
        {:type :arg-position :sentence chk :count n :clashes-with (vec named)
         :message (str "arg constraint: " (nm/print-key chk) " binds a length that strands " n
                       " stored declaration" (when (< 1 n) "s") ", among them "
                       (nm/print-key (:sentence (first named))))}))))

(defn- relation-kind-conflict
  "The `:arg-constraint-kind` violation for a write `chk` in `context` that completes a
  pair of a `genlArg` declaration on a predicate `P` and a membership `(T P)` with `T` at
  or below `instance_relation_predicate`, or nil.  The write is the membership, the
  declaration, or a `genl` edge `(genl A B)` with `B` at or below
  `instance_relation_predicate` and `T` at or below `A`.  The other members are stored
  and believed, each stated in a context `context` sees or one that sees `context`.  It
  names up to ten of the memberships for a declaration, else of the declarations, in
  `:clashes-with`, and their number in `:count`.  `try-assert` asks this
  (`*refuse-clashes?*`); `assert` stores the write.  See docs/taxonomy.md."
  [kb chk context]
  (let [tax     (reasoning/taxonomy kb)
        irp     'instance_relation_predicate
        sym?    #(and (symbol? %) (not (sx/variable? %)))
        [f a b] (when (sequential? chk) chk)
        k       (when (sequential? chk) (nm/arity chk))
        ;; declarers and the types below irp are KB-wide supersets; `stored` keeps the
        ;; candidates that are IN, and `hits` those `believed-reader` reads as believed
        declarers (tax/props tax (tax/arg-declaration-props 'genlArg))
        write   (cond
                  (and (= 1 k) (sym? f) (sym? a) (contains? declarers a))   :membership
                  (and (= 'genlArg f) (= 3 k) (sym? a) (pos-int? b))       :declaration
                  (and (= 'genl f) (= 2 k) (sym? a) (sym? b) (seq declarers)
                       (or (= irp b) (contains? (set (tax/specs-global tax irp)) b))) :edge)]
    (when write
      (let [recs    (:records kb)
            idx     (:index kb)
            tms     (reasoning/tms kb)
            held?   (believed-reader kb)
            seen    (when-not (tax/root-context? context)
                      (into (set (tax/context-up tax context)) (tax/context-down tax context)))
            in-seen (fn [pred m] (if seen
                                   (reads/as-stored-with-args-in idx pred m seen)
                                   (reads/as-stored-with-args idx pred m)))
            stored  (fn [hs keep?]
                      (for [h hs
                            :let [sx (p/get-sentex recs h)]
                            :when (and (sx/positive-fact? sx)
                                       (keep? (:sentence sx)) (jtms/in? tms h))]
                        {:handle h :sentence (:sentence sx) :context (:context sx)}))
            decls   (fn [q] (stored (in-seen 'genlArg {1 q})
                                    (fn [[_ _ n]] (pos-int? n))))
            members (fn [q] (stored (in-seen nil {1 q})
                                    #(and (= 1 (nm/arity %)) (sym? (nm/functor %)))))
            under?  (if (= :edge write)
                      (fn [t v] (and (or (= a t) (tax/genl? tax t a v))
                                     (or (= irp b) (tax/genl? tax b irp v))))
                      (fn [t v] (or (= irp t) (tax/genl? tax t irp v))))
            ;; each pair as [membership declaration], nil standing for the write
            pairs   (case write
                      :membership  (for [d (decls a)] [nil d])
                      :declaration (for [m (members a)] [m nil])
                      :edge        (for [q declarers
                                         m (members q)
                                         d (decls q)]
                                     [m d]))
            hits    (for [[m d] pairs
                          :let  [t (if m (nm/functor (:sentence m)) f)
                                 v (tax/seeing-member tax (into #{context} (keep :context) [m d]))]
                          :when (and v (under? t v)
                                     (held? (keep :handle [m d]) v))]
                      (if (= :declaration write) m d))
            hs      (distinct hits)
            n       (count hs)]
        (when (pos? n)
          (let [named (take named-tuple-count
                            (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)])
                                                    compare hs))
                q     (if (= :edge write) (second (:sentence (first named))) a)]
            {:type :arg-constraint-kind :sentence chk :predicate q :count n
             :clashes-with (vec named)
             :message (str (nm/print-key chk) " makes " q " an instance_relation_predicate"
                           " constrained by genlArg, against " n " stored "
                           (if (= :declaration write) "membership" "genlArg declaration")
                           (when (< 1 n) "s") ", among them "
                           (nm/print-key (:sentence (first named))))}))))))

(def ^:private related-disjoint-named
  "The members a `:disjoint-related` violation names in `:clashes-with`."
  10)

(defn- disjoint-declaration?
  "`[a b]` for a positive `(disjoint a b)` sentence over two distinct plain symbols, else
  nil."
  [sentence]
  (when (and (seq? sentence) (= 3 (count sentence)) (= 'disjoint (first sentence)))
    (let [[_ a b] sentence]
      (when (and (sx/plain-symbol? a) (sx/plain-symbol? b) (not= a b)) [a b]))))

(defn- related-disjoint-conflict
  "The `:disjoint-related` violation for a write `chk` in `context` that relates a type to
  a `genl` ancestor beside a believed `disjoint`.  It covers a `(disjoint a b)` a `genl`
  path relates at `context` or below it, and a `genl` edge or cover completing a path
  between a stored, believed `disjoint`'s arguments at a reader seeing both.
  `:clashes-with` names the route's edges or the stored declaration.  The closure is read
  scoped at the reader (`related/interval-supporters`, `tax/genl?`).  `try-assert` asks
  this (`*refuse-clashes?*`); `assert` stores the write.  See docs/nmtms.md."
  [kb chk context]
  (let [tax  (reasoning/taxonomy kb)
        recs (:records kb)]
    (if-let [[a b] (disjoint-declaration? chk)]
      (let [readers (cons context (remove #{context} (sort (tax/context-down tax context))))]
        (some (fn [r]
                (let [is (into (related/interval-supporters tax a b r)
                               (related/interval-supporters tax b a r))]
                  (when (seq is)
                    (let [ms (nm/sort-by-content-key
                              #(nm/print-key [(:sentence %) (:context %)]) compare
                              (keep #(p/get-sentex recs %) is))
                          n  (count ms)]
                      {:type :disjoint-related :sentence chk :types [a b] :count n
                       :clashes-with (mapv (fn [s] {:handle (:id s) :sentence (:sentence s)
                                                    :context (:context s)})
                                           (take related-disjoint-named ms))
                       :message (str "related types: " (nm/print-key chk)
                                     " is disjoint over types a genl path relates at " r
                                     ", through " n " edge" (when (< 1 n) "s")
                                     ", among them " (nm/print-key (:sentence (first ms))))}))))
              readers))
      (when-let [edges (when (and (sequential? chk)
                                  (pos? (reads/stored-count-with-functor (:index kb) 'disjoint)))
                         (seq (tax/installed-edges chk)))]
        (let [down  (tax/context-down tax context)
              seen  (into #{} (mapcat #(tax/context-up tax %)) down)
              sub?  (fn [u v r] (or (= u v) (tax/genl? tax u v r)))
              rel-edge? (fn [[x y] [s t] r]
                          (or (and (sub? x s r) (sub? t y r))
                              (and (sub? y s r) (sub? t x r))))
              hits  (for [h (sort (reads/as-stored-with-functor-in (:index kb) 'disjoint seen))
                          :let [sx (p/get-sentex recs h)
                                ab (some-> sx :sentence disjoint-declaration?)]
                          :when ab
                          :let [[x y] ab
                                reader (some (fn [r]
                                               (when (and (tax/sees? tax r (:context sx))
                                                          (res/supporter-visible? kb h r)
                                                          (not (or (tax/genl? tax x y r)
                                                                   (tax/genl? tax y x r)))
                                                          (some #(rel-edge? ab % r) edges))
                                                 r))
                                             (sort down))]
                          :when reader]
                      {:handle h :sentence (:sentence sx) :context (:context sx)
                       :types ab :reader reader})
              named (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)])
                                            compare hits)
              n     (count named)]
          (when (pos? n)
            (let [one (first named)]
              {:type :disjoint-related :sentence chk :types (:types one) :count n
               :clashes-with (mapv #(select-keys % [:handle :sentence :context])
                                   (take related-disjoint-named named))
               :message (str "related types: " (nm/print-key chk)
                             " completes a genl path relating the types of "
                             (nm/print-key (:sentence one)) ", at " (:reader one))})))))))

(defn- length-declaration-conflict
  "The violation for a write that moves a relation's length (`arity/write-lengths`, the
  write `:monotonic` at `strength` or as a forced-monotonic literal): a length binding, a
  `genl` edge, or a `:monotonic` metatype membership or edge.  `:arity` where stored
  tuples, each believed as its own context reads it (`exc/believed-own?`), break the
  length (`arity/write-breaks`), naming each shape in `:shapes` with its believed count,
  the tuples in `:count` and the relations in `:relations`; for an `except` of a stored
  length binding, `:arity` naming the binding in `:opposing-handles`; else
  `:arg-position` where it strands stored declarations (`stranding-conflict`).  Else nil.
  `assert` stores the write: the settle holds the tuples inert, an except of a binding
  leaves the length bound, and a stranded declaration constrains nothing."
  [kb chk _context strength]
  (if-let [h (kb/except-target chk)]
    (when (arity/binding-handle? kb h)
      {:type :arity :sentence chk :excepted h :clashes-with [] :opposing-handles [h]
       :message (str "arity: " (nm/print-key chk) " hides the length binding "
                     (nm/print-key (:sentence (p/get-sentex (:records kb) h)))
                     ", and a relation's length stays bound at every context")})
    (when (sequential? chk)
      (let [mono?  (or (= :monotonic strength) (decide/forced-literal? kb chk))
            tms    (reasoning/tms kb)
            hid    (exc/own-hidden-fn kb)
            shapes (arity/write-breaks kb (seq chk) mono?
                                       #(and (jtms/in? tms %) (not (and hid (hid %)))))]
        (if (seq shapes)
          (let [n    (transduce (map :count) + shapes)
                rels (count (into #{} (map :relation) shapes))
                {:keys [relation arguments]} (first shapes)]
            {:type :arity :sentence chk :count n :relations rels :shapes shapes :clashes-with []
             :message (str "arity: " (nm/print-key chk) " breaks the length of " n " stored tuple"
                           (when (< 1 n) "s") " of " rels " relation" (when (< 1 rels) "s")
                           ", among them " relation " at " arguments " arguments")})
          (stranding-conflict kb (seq chk) mono?))))))

(defn- self-tuple-declaration-conflict
  "The `:irreflexive` violation for the mark `(irreflexive P)` written in `context` over
  the believed self tuples (`reads/as-stored-self-tuples`) of `P` and of each predicate
  below it as seen from the tuple's vantage, stated in a context `context` sees or one
  that sees `context`, every context for a mark in CxUniverse.  The predicates below are
  read over every context (`tax/specs-global`), since a `genl` edge stated below `context`
  relates them there.  It names up to ten in `:clashes-with` and their number in `:count`.
  Else nil.  `assert` stores the mark, and the settle places each tuple as a one-member
  nogood."
  [kb chk context _strength]
  (when (and (sequential? chk) (= 'irreflexive (first chk)) (= 2 (count chk))
             (symbol? (second chk)) (not (sx/variable? (second chk))))
    (let [q    (second chk)
          tax  (reasoning/taxonomy kb)
          held? (believed-reader kb)
          idx  (:index kb)
          up   (set (tax/context-up tax context))
          seen (when-not (tax/root-context? context) (into up (tax/context-down tax context)))
          recs (:records kb)
          ;; a tuple's predicate is tested below `q` from its vantage, as
          ;; `declaration-conflict` tests it
          hs   (into #{} (comp (mapcat #(if seen
                                          (reads/as-stored-self-tuples idx % seen)
                                          (reads/as-stored-self-tuples-global idx %)))
                               (filter #(let [sx (p/get-sentex recs %)
                                              f  (nm/functor (:sentence sx))
                                              v  (if (contains? up (:context sx)) context (:context sx))]
                                          (and (or (= f q) (tax/genl? tax f q v))
                                               (held? [%] v)))))
                     (tax/specs-global tax q))]
      (when (seq hs)
        (let [named (->> hs
                         (keep #(p/get-sentex (:records kb) %))
                         (nm/sort-by-content-key #(nm/print-key [(:sentence %) (:context %)]) compare)
                         (take named-tuple-count))]
          {:type :irreflexive :sentence chk :pred q :count (count hs)
           :clashes-with (mapv (fn [s] {:handle (:id s) :sentence (:sentence s) :context (:context s)})
                               named)
           :message (str "irreflexive: " (nm/print-key chk) " convicts " (count hs)
                         " stored self tuple" (when (< 1 (count hs)) "s") ", among them "
                         (nm/print-key (:sentence (first named))))})))))

(def declaration-clash-checks
  "The checks `try-assert` asks of a declaration that constrains stored facts, as
  `[violation check]` in the order asked, each `(check kb sentence context strength)`
  answering a violation or nil.  A grammar entry's `:clash-checks` `:declaration` names
  one by its violation (`predicates/clash-checks`)."
  [[:arity length-declaration-conflict]
   [:irreflexive self-tuple-declaration-conflict]])

(def existence-marks-stored?
  "`existence/existence-marks-stored?`: can a predicate be non-eternal?"
  existence/existence-marks-stored?)

(def existence-checked?
  "`existence/existence-checked?`: can the existence checks apply to `sentence` in `context`?"
  existence/existence-checked?)

(def existence-bounded-positions
  "`existence/existence-bounded-positions`: the argument positions of `pred` whose
  argument's existence bounds a tuple of it, read from `context`."
  existence/existence-bounded-positions)

(defn- existence-bound-handles
  "The handles of the believed facts that state `value`'s existence in `context`
  (`existence/existence-bound-facts`), each of which a violation rests on."
  [kb value context]
  (into [] (map first) (existence/existence-bound-facts kb value context false)))

(defn- time-outside-existence?
  "True when some moment of the time `t` provably falls outside the value's existence
  `factors` (`existence/existence-factors`), read through the point order.  The meet of `t` and
  the factors (`existence/meet-pieces`) gives the moments they share: an empty meet is no
  moment, and a piece of the meet that is not a piece of `t` is a factor `t` extends
  beyond.  A meet the order does not place (a `TimeIntersectionFn`) and a value with no
  factor prove nothing, so the fact is not defeated on them.  So a named interval, an
  `IntervalAfterFn`/`IntervalBeforeFn` and an intermittent time are compared as
  `existence/existence-visible?` compares them."
  [kb t factors context]
  (let [meet (existence/meet-pieces kb (cons t factors) context)
        t-ps (set (existence/meet-pieces kb [t] context))]
    (boolean
     (or (empty? meet)
         (some #(and (not (t-ps %))
                     (not (and (seq? %) (= 'TimeIntersectionFn (first %)))))
               meet)))))

(defn existence-classification-handles
  "The handles of the facts an existence-bounded classification of `pred` at `positions`
  (`existence-bounded-positions`' answer) rests on in `context`: its `unary_predicate`,
  `time_invariant_relation` and `existenceBoundedInArg` memberships, and its stated
  separation from `sempiternal`."
  [kb pred positions context]
  (into []
        (map first)
        (concat (res/matches-visible kb (list 'unary_predicate pred) context false)
                (res/matches-visible kb (list 'time_invariant_relation pred) context false)
                (res/matches-visible kb (list 'time_varying_relation pred) context false)
                (mapcat (fn [n]
                          (res/matches-visible kb (list 'existenceBoundedInArg pred n) context false))
                        positions)
                (res/matches-visible kb (list 'disjoint pred 'sempiternal) context false))))

(defn existence-violation
  "The existence violation a positive literal `sentence` carries in `context`, as a value,
  or nil.  The fact violates when the context's stated time is `Forever`, or when some
  bounded time the context covers provably extends beyond the argument's stated existence
  (`startDate`/`endDate`/`timeOf`).  A context that states no time (no `cxTimeOf` stored)
  and is no slice violates nothing, and so does CxUniverse.  Answers `{:type :existence
  :sentence :context :time :position :value :because}`, `:because` the facts the answer
  rests on.  Value-first: it never throws.  A caller asks `existence-checked?` first.  See
  docs/time.md."
  [kb sentence context]
  (when (and (seq? sentence) (not (sx/negation? sentence)) (symbol? (first sentence))
             (not (tax/root-context? context))
             (or (existence/stores-below? kb 'cxTimeOf) (provers/slice-parts kb context false)))
    (let [{:keys [stated] :as parts} (provers/context-time-parts kb context context false)
          map-time (:map parts)
          bounded  (cond-> (vec stated) map-time (conj map-time))
          times    (remove #{'Forever} bounded)
          forever? (boolean (some #{'Forever} stated))]
      (when (or forever? (seq times))
        (let [chk       (checked-sentence kb sentence)
              pred      (nm/functor chk)
              positions (existence-bounded-positions kb pred context false)
              varying?  (boolean (and (symbol? pred)
                                      (seq (res/matches-visible kb
                                                                (list 'time_varying_relation pred)
                                                                context false))))
              time-hs   (into (map first (res/matches-visible kb (list 'cxTimeOf context '?t) context false))
                              (when-let [nf (nth (provers/slice-parts kb context false) 2 nil)] [nf]))
              args      (vec (nm/args chk))]
          (cond
            (and forever? varying? (empty? positions))
            {:type     :existence
             :sentence sentence
             :context  context
             :time     'Forever
             :because  (vec (distinct (concat time-hs
                                              (existence-classification-handles
                                               kb pred positions context))))}

            (seq positions)
            (some (fn [n]
                    (when-let [value (nth args (dec n) nil)]
                      (let [factors  (existence/existence-factors kb value context)
                            outside  (when (seq times) ; read beside one another: differing times are a contradiction
                                       (some #(when (time-outside-existence? kb % factors context) %)
                                             times))]
                        (when (or forever? outside)
                          {:type     :existence
                           :sentence sentence
                           :context  context
                           :time     (if forever? 'Forever outside)
                           :position n
                           :value    value
                           :because  (vec (distinct (concat time-hs
                                                            (existence-classification-handles
                                                             kb pred positions context)
                                                            (existence-bound-handles
                                                             kb value context))))}))))
                  (sort positions))))))))

(defn existence-clash
  "The `:existence` violation that refuses a positive literal of a non-eternal predicate
  in a context that states `Forever`, as `existence-violation` answers it when the context
  states `Forever`, or nil.  `try-assert` asks it; `assert` stores the fact and
  `deduce-existence-defeat` defeats it, so the belief is the same whichever order the fact
  and the `Forever` arrive.  See docs/time.md."
  [kb sentence context]
  (when-let [v (existence-violation kb sentence context)]
    (when (= 'Forever (:time v))
      (assoc v :message (str (pr-str sentence) " holds at Forever in " context
                             ", which a non-eternal predicate cannot")))))

(defn- states-forever?
  "Does `c` state the time `Forever`, as `c` sees it?"
  [kb c]
  (boolean (some (fn [[_ b]] (= 'Forever (get b '?t)))
                 (res/matches-visible kb (list 'cxTimeOf c '?t) c false))))

(defn- time-slice-premise?
  "Is `c` a believed `time_slice_context` stated as a premise, as `c` sees it?  An
  inferred membership is not a premise: a stated `Forever` defeats the fact it rests on
  and the inference withdraws."
  [kb c]
  (let [tms (reasoning/tms kb)]
    (boolean (some (fn [[h _]] (jtms/premise? tms h))
                   (res/matches-visible kb (list 'time_slice_context c) c false)))))

(defn- non-eternal-slice-premise?
  "Is `c` a believed `non_eternal_time_slice_context` stated as a premise, as `c` sees
  it?  An inferred membership is not a premise: a stated `Forever` defeats the fact it
  rests on and the inference withdraws."
  [kb c]
  (let [tms (reasoning/tms kb)]
    (boolean (some (fn [[h _]] (jtms/premise? tms h))
                   (res/matches-visible kb (list 'non_eternal_time_slice_context c) c false)))))

(defn check-time-slice-clash
  "Throw `:not-well-formed` when a write would put a time-slice classification and a
  stated `Forever` on one context.  The two shapes are a direct `(time_slice_context C)`
  or `(non_eternal_time_slice_context C)` where `C` states `Forever`, and `(cxTimeOf C
  Forever)` where `C` holds a `time_slice_context` or `non_eternal_time_slice_context`
  premise.  The check runs on both writes, so the refusal does not depend on which arrives
  first.  An inferred membership is not a premise, so the `Forever` write defeats the fact
  it rests on and the inference withdraws.  `assert` and `check` read it.  See
  docs/time.md."
  [kb sentence context]
  (when (and (seq? sentence) (symbol? (first sentence)) (not (sx/negation? sentence)))
    (let [[f & args] sentence]
      (cond
        (and (contains? '#{time_slice_context non_eternal_time_slice_context} f)
             (= 1 (count args)))
        (let [c (first args)]
          (when (and (symbol? c) (states-forever? kb c))
            (throw (ex-info (str c " states Forever, which clashes with " f)
                            {:type :not-well-formed :sentence sentence :context context}))))

        (and (= 'cxTimeOf f) (= 2 (count args)) (= 'Forever (second args)))
        (let [c (first args)]
          (when (and (symbol? c)
                     (or (time-slice-premise? kb c)
                         (non-eternal-slice-premise? kb c)))
            (throw (ex-info (str c " is a time slice, which clashes with a stated Forever")
                            {:type :not-well-formed :sentence sentence :context context}))))))))

(defn constraint-checks
  "Throw the first definitional violation that `refuses-assert?`, as typed ex-info: the
  assert path.  Under `*refuse-clashes?*`, the first violation of any kind (`refusal`),
  `fact-clash-checks` and `declaration-clash-checks` asked first, with `strength` the
  write's (`:default` when not given), then `spelled-class-conflict`.

  A violation naming the other believed members of its nogood does not refuse: the sentence
  is stored and `settle` decides the nogood.  An argument conviction `assert` holds inert
  (`held-inert?`) does not refuse either; it is returned under `:conviction` and the caller
  holds the stored fact in the `:out` forced set (`argument-conviction`).

  Returns `{:entailments [...] :conviction v}`: the entailments the argument constraints draw
  over an admissible sentence (`constraint-entailments`), empty unless
  `*assertive-arg-types?*`, and the held conviction or nil.  With the entailment on, the
  sentence and everything it entails (`entailment-check`) must be admissible, the second
  asked only when the sentence itself passed."
  ([kb sentence context] (constraint-checks kb sentence context :default))
  ([kb sentence context strength]
   (let [chk   (checked-sentence kb sentence)
         types (kb/membership-reader kb context)
         decls (declaration-reader kb (nm/functor chk) context)
         p     (or (when *refuse-clashes?*
                     (or (some (fn [[_ check]] (check kb chk context strength))
                               (concat fact-clash-checks declaration-clash-checks))
                         (spelled-class-conflict kb chk context types)))
                   (constraint-problem kb chk context types decls entry-refuses?)
                   (when *refuse-clashes?*
                     (or (existence-clash kb chk context)
                         (below-declaration-conflict kb chk context)
                         (declaration-conflict kb chk context)
                         (relation-kind-conflict kb chk context)
                         (related-disjoint-conflict kb chk context)
                         (rule-declaration-conflict kb chk context)
                         (complement-conflict kb sentence context))))
         ;; an argument conviction `assert` holds inert, and a later arm's refusal behind it
         held  (when (and (not *refuse-clashes?*) (held-inert? p)) p)
         p     (if held (constraint-problem kb chk context types decls fact-refuses?) p)]
     (if p
       (throw (refusal kb context p))
       (let [ec (entailment-check kb chk context types decls)]
         (if-let [p (:refusal ec)]
           (throw (refusal kb context p))
           {:entailments (:entailments ec) :conviction held}))))))

(defn check-length-binding
  "Throw when the length binding `sentence` states (`sx/arity-binding`) disagrees with
  what the sentence alone shows.  For an engine grammar term, a binding that does not
  admit every length its shape admits (`arity/admits-shape?`) is `:length-against-shape`,
  carrying `:relation` and `:shape`, whatever `policy`.  For any other relation, a
  binding against its spelling is `nm/check-binding!`'s, under the `:naming` policy
  `policy`."
  [policy sentence context]
  (when-let [[q kind v] (sx/arity-binding sentence)]
    (if-let [shape (arity/shape-length q)]
      (when-not (arity/admits-shape? q kind v)
        (throw (ex-info (str (pr-str sentence) " binds " q " to " v
                             (case kind
                               (:exact :declared) (if (= 1 v) " argument" " arguments")
                               :min   " arguments or more")
                             ", but " q " is engine vocabulary whose shape takes "
                             (if (:exact shape)
                               (:exact shape)
                               (str (:min shape) " or more")))
                        {:type :length-against-shape :sentence sentence :context context
                         :relation q :shape (select-keys shape [:exact :min])})))
      (nm/check-binding! policy sentence context))))

(defn check-application-inputs
  "Throw the first violation of a function's argument declarations inside `sentence` in
  `context` — `application-input-problem`, asked of a fact **before** the reify pass.

  The constant `assert` mints carries the function's result types and not the inputs, so
  the assert path asks this over the sentence as written, from the writer's vantage, and a
  refused sentence leaves no constant behind.  `check`, which does not mint, asks it too.
  A head application's inputs are read as an argument application's are, and the
  arguments meet the declarations of the term the head reifies to
  (`nat/heads-for-check`).  A stored denial's conviction (`:denied?`) throws only where the
  entry point refuses or reports it: `try-assert` refuses it and `check` reports it, and
  `assert` stores the sentence."
  [kb sentence context]
  ;; the raw sentence's arguments first: a fact with no compound argument has none under
  ;; any `not` either, and asking this before `checked-sentence` keeps the common fact
  ;; off the canonicalization that reads through its negations
  (when (and (sequential? sentence)
             (or (application-term? (first sentence)) (some application-term? (rest sentence))))
    (let [chk (checked-sentence kb sentence)
          f   (nm/functor chk)
          hd? (application-term? f)]
      (when (or hd? (and (symbol? f) (some application-term? (nm/args chk))))
        (let [p (application-input-problem kb chk context
                                           (kb/membership-reader kb context)
                                           (declaration-reader
                                            kb (if hd? (nm/functor (nat/heads-for-check kb chk context)) f)
                                            context))]
          (when (and (entry-refuses? p)
                     (or (not (:denied? p)) *refuse-clashes?* *report-denied-input?*))
            (throw (refusal kb context p))))))))

(defn constraint-admission
  "The derivation path's `constraint-checks`: one pass over the definitional checks,
  answering both halves as values, `{:violation v}` when `sentence` is inadmissible in
  `context`, else `{:entailments [...]}`.  Forward chaining must not throw.

  An arbitrable violation is not a violation here: the conclusion is placed and `settle`
  weighs the pair.  Only what cannot be represented is reported: a malformed sentence, or
  an argument constraint whose conviction rests on the absence of a fact.  An argument
  conviction `assert` holds inert (`held-inert?`) is not a violation either, unless it
  convicts a function application's input (`check-application-inputs`).  The answer then
  carries it under `:conviction` as a `{:violation :detail}` map, and the caller stores and
  holds the conclusion (`hold-argument-conviction!`).  A stored denial's input conviction
  (`:denied?`) is not a violation: the firing stores and believes the conclusion."
  [kb sentence context]
  (let [chk     (checked-sentence kb sentence)
        types   (kb/membership-reader kb context)
        decls   (declaration-reader kb (nm/functor chk) context)
        held?   #(and (held-inert? %) (not (:application %)))
        denied? #(and (:denied? %) (:application %))
        p       (constraint-problem kb chk context types decls
                                    #(and (refuses-assert? %) (not (denied? %))))
        held  (when (held? p) p)
        p     (if held
                (constraint-problem kb chk context types decls #(and (refuses-assert? %) (not (held? %))))
                p)]
    (if p
      {:violation {:violation (:type p) :detail (dissoc p :type :sentence)}}
      (cond-> {:entailments (constraint-entailments kb chk context types decls)}
        held (assoc :conviction {:violation (:type held) :detail (dissoc held :type :sentence)})))))

(defn derivation-violation
  "`constraint-admission`'s violation half alone: nil when `sentence` is admissible in
  `context` or its only violation is arbitrable, else the `{:violation :detail}` map.
  The argument-type mint reads this, so a mint clashing with a believed membership is
  placed and weighed at settle as a rule's conclusion is (docs/argtypes.md)."
  [kb sentence context]
  (let [chk (checked-sentence kb sentence)]
    (when-let [p (constraint-problem kb chk context (kb/membership-reader kb context)
                                     (declaration-reader kb (nm/functor chk) context)
                                     refuses-assert?)]
      {:violation (:type p) :detail (dissoc p :type :sentence)})))

(defn constraint-violation
  "The definitional checks as a value alone: nil when `sentence` is admissible in
  `context`, else `{:violation :arg-type|:arg-genl|:arg-position
  |:arg-constraint-kind|:disjoint|:diachronic|:asymmetric|:functional|:anti-transitive
  :detail {...}}`.

  **Every** violation, arbitrable ones included — which is what separates this from
  `constraint-admission`.  The callers are the checks on content that is never stored
  when it fails: `special/inadmissible`'s default arity, read by what `abduce` may assume
  and by a context-valued function's computed `genlCx` edge.  Content the engine stores
  on its own behalf (a lift's copy, a merge's twin, an argument-type mint) asks
  `derivation-violation` instead, so its arbitrable clash is stored and decided at each
  reader."
  [kb sentence context]
  (let [chk   (checked-sentence kb sentence)
        types (kb/membership-reader kb context)
        decls (declaration-reader kb (nm/functor chk) context)]
    (when-let [p (constraint-problem kb chk context types decls some?)]
      {:violation (:type p) :detail (dissoc p :type :sentence)})))

(defn arg-position-violation
  "The `:arg-position` violation the **stored declaration** `sentence` commits in
  `context`, or nil — a constraint on a position its predicate does not have
  (`position-problem`, through `checked-sentence` as at the entry point).  The reader is
  `vaelii.impl.integrity`'s `stranded-declarations`: a stranded declaration constrains
  nothing and mints nothing, so it is a sweep question rather than a settle one
  (docs/taxonomy.md)."
  ([kb sentence context]
   (arg-position-violation kb sentence context (kb/membership-reader kb context)))
  ([kb sentence _context types]
   (position-problem kb (checked-sentence kb sentence) types)))

(defn check-sentex-ground
  "`check-ground` over `s`, the sentex already built from `sentence` in `context`: throw
  `:not-ground` when `s` is not a rule and has a free variable, unless `sentence` is a
  schematic equation or a `defn*` definition.  A variable inside a `(Quote …)` or bound
  by a quantifier is not free (`sx/closed?`)."
  [s sentence context]
  (when (and (nil? (:antecedent s)) (not (sx/closed? s))
             (not (rewrite/schematic-equation? sentence))
             ;; a `defn*` collection definition carries the member variable `?x` in
             ;; its condition argument, the way a schematic equation carries its schema
             ;; variables — it is stored to retract and belief-follow, and it expands
             ;; into the rules where those variables belong (docs/defns.md)
             (not (sx/defn-sentence? sentence)))
    (throw (ex-info (str "not ground: " (pr-str sentence)
                         " contains a variable — a fact must be ground"
                         " (write a universal claim as a rule)")
                    {:type :not-ground :sentence sentence :context context}))))

(defn check-ground
  "Reject a non-rule sentence that still contains pattern variables: `(mortal ?x)` is an
  open formula, and stored as a premise `unify` would match it against any goal.  Universal
  claims are written as rules (`check-range-restricted`).

  Rule-ness is read off the canonicalized record, since `implies`, `set/*Rule` wrappers and
  their nesting all canonicalize into `:antecedent`.  A schematic equation
  `(equals (fatherOf (fatherOf ?x)) (grandfather_of ?x))` is the exception: its variables
  belong to a term-rewriting schema and it is stored as an oriented rewrite rule
  (docs/equality.md).  `check-sentex-ground` is the same check over a built sentex, as a dump
  import holds."
  [kb sentence context]
  (check-sentex-ground (res/kb-sentex kb sentence context) sentence context))

(defn check-except-target
  "Refuse an `except` whose argument is not a `(sentexHandle H)` (`:not-well-formed`),
  whatever argument declarations the KB holds.  Refuse an `(except (sentexHandle H))` when
  no sentex is stored under H (`:unknown-handle`), and when H stores a rule of
  `kv/mint-rules` (`:mint-rule`, `kb/mint-rule-refusal`).  Handles are allocated in assertion order, so every except this
  admits names a handle below its own, and the except graph `assert` builds is acyclic.
  A target retracted after its except leaves the except naming nothing, and a handle is
  never reissued (docs/contexts.md, except)."
  [kb sentence]
  (when (and (sequential? sentence) (= sx/except-functor (first sentence))
             (not (sx/sentex-handle? (second sentence))))
    (throw (ex-info (str "not well-formed: except takes the (sentexHandle H) of the sentex it"
                         " hides, not " (pr-str (second sentence)))
                    {:type :not-well-formed :sentence sentence})))
  (when-let [h (kb/except-target sentence)]
    (when (nil? (p/get-sentex (:records kb) h))
      (throw (ex-info (str "except names handle " h ", and no sentex is stored under it")
                      {:type :unknown-handle :handle h :sentence sentence})))
    (when-let [r (kb/mint-rule-refusal (kb/mint-kind kb h) h "except" "is not excepted")]
      (throw (ex-info (:message r) (assoc (dissoc r :message) :sentence sentence))))))

;; ---- the forced-monotonic set ------------------------------------------

(def uncleared-forcing
  "The forcing declarations whose retraction is refused, each with the semantics the
  declared predicate has no unforced reading of: `[declaration-functor predicate]` ->
  missing semantics (docs/nmtms.md, \"The forced-monotonic set\").  The
  `forced_decontextualized_predicate` of an arity binding is among them: its retraction
  would leave the records it placed in CxUniverse there (docs/contexts.md)."
  (into {['forced_monotonic_between_predicates 'genl] :unforced-predicate-genl
         ['forced_monotonic_predicate 'genlCx]        :unforced-context-edge
         ['forced_monotonic_predicate 'except]        :unforced-except
         ['forced_monotonic_predicate 'exceptWhen]    :unforced-exception}
        (concat
         (for [[missing preds]
               {:unforced-relation-mark
                '[irreflexive anti_symmetric asymmetric functional functionalInArg
                  anti_transitive]
                :unforced-arity-binding
                '[arity unary binary ternary quaternary quinary unary_predicate
                  binary_predicate ternary_predicate quaternary_predicate quinary_predicate
                  unary_function binary_function ternary_function quaternary_function
                  quinary_function unbounded_arity unbounded_arity_predicate
                  unbounded_arity_function arityMin]
                :unforced-equality '[rewriteOf sameAs equals]}
               p preds]
           [['forced_monotonic_predicate p] missing])
         (for [p '[arity arityMin unary binary ternary quaternary quinary unary_predicate
                   binary_predicate ternary_predicate quaternary_predicate quinary_predicate
                   unary_function binary_function ternary_function quaternary_function
                   quinary_function unbounded_arity unbounded_arity_predicate
                   unbounded_arity_function]]
           [['forced_decontextualized_predicate p] :unforced-arity-placement]))))

(def ^:private declaration-kind
  "The taxonomy property each forcing declaration functor maintains."
  '{forced_monotonic_predicate          :forced-monotonic
    forced_monotonic_between_predicates :forced-between-predicates
    forced_decontextualized_predicate   :forced-decontextualized})

(defn forced-monotonic?
  "Is `literal` in the forced-monotonic set (`decide/forced-literal?`, docs/nmtms.md,
  \"The forced-monotonic set\"): over every reader, or under the forced-monotonic reading
  `on?`."
  ([kb literal] (decide/forced-literal? kb literal))
  ([kb literal on?] (decide/forced-literal? kb literal on?)))

(defn union-reading
  "The forced-monotonic reading over every reader: `decide/forced-monotonic?` on the
  taxonomy of `kb`."
  [kb]
  (partial decide/forced-monotonic? (reasoning/taxonomy kb)))

(defn firing-bindings
  "The bindings of the stored firing `jid`, read off its record: the network keeps none
  (`jtms/graph-just`).  nil when no record is stored."
  [kb jid]
  (:bindings (p/get-justification (:records kb) jid)))

(defn forced-conclusion-violation
  "The `:forced-conclusion` violation of a firing of the rule at `rule-handle` concluding the
  ground `conseq`, or nil when the firing is admitted.  A firing concluding a denial of a
  `forced-monotonic?` literal is convicted.  A firing concluding a forced-monotonic literal
  is convicted unless its rule is a `decide/forced-rule?` at the firing's `bindings` and antecedent
  handles `antes` with no believed `exceptWhen`.  A convicted firing is held void (the
  `:void` forced set), and the violation names the antecedents not forced-monotonic at the
  firing (docs/nmtms.md).  The 3-arity reads the conclusion over every reader and the rule as stored; `on?` is the
  forced-monotonic reading of the conclusion (`network-void?`)."
  ([kb rule-handle conseq]
   (forced-conclusion-violation kb rule-handle conseq (union-reading kb) nil nil))
  ([kb rule-handle conseq on?]
   (forced-conclusion-violation kb rule-handle conseq on? nil nil))
  ([kb rule-handle conseq on? bindings antes]
   (let [neg? (sx/negation? conseq)
         body (if neg? (second conseq) conseq)]
     (when (forced-monotonic? kb body on?)
       (let [rsx (p/get-sentex (:records kb) rule-handle)]
         (when (or neg? (nil? rsx) (not (decide/forced-rule? kb rsx (union-reading kb) bindings antes))
                   (seq (provers/rule-exception-entries kb rule-handle)))
           (let [off (if rsx (decide/unforced-antecedents kb rsx (union-reading kb) bindings antes) [])]
             {:violation :forced-conclusion
              :detail    {:not-forced-monotonic off
                          :message    (str (pr-str conseq) " is not concluded: " (nm/functor body)
                                           " is forced-monotonic, and a rule concludes a"
                                           " forced-monotonic literal only from forced-monotonic"
                                           " antecedents, with no unknown, exceptWhen or"
                                           " set/defaultRule"
                                           (when (seq off)
                                             (str "; the antecedents that are not forced-monotonic are "
                                                  (str/join ", " off))))}})))))))

(defn network-void?
  "Is a firing of the rule at `rule-handle` concluding `conseq` held void in the network
  (the `:void` forced set): convicted with the conclusion read on the baseline set
  (`decide/global-reading`) and the antecedents on the union over every reader.  A
  conclusion forced-monotonic only by a declaration stated outside CxUniverse is valid in the
  network, and the read walk voids the firing at a reader that sees the declaration
  (`exc/forced-void`).  `bindings` and `antes` are the firing's (`forced-conclusion-violation`)."
  ([kb rule-handle conseq] (network-void? kb rule-handle conseq nil nil))
  ([kb rule-handle conseq bindings antes]
   (some? (forced-conclusion-violation kb rule-handle conseq
                                       (decide/global-reading (reasoning/taxonomy kb)) bindings antes))))

(defn forced-premise?
  "Does a premise mark on the stored sentex `sx` confer `:monotonic` in the labeller (the
  `:mono` forced set): `sx` is a `genlCx` edge, which caps no firing's class
  (docs/reference.md, decisions 1 and 9).  Every other forced-monotonic literal keeps the
  strength it was written at and is never a loser (`decide/verdict`)."
  [sx]
  (and (not (rules/rule? sx)) (= 'genlCx (nm/functor (:sentence sx)))))

(defn forced-out?
  "Is the stored sentex `sx` held in the `:out` forced set: a fact or a rule the argument
  family holds (`argument/held?`, `argument-conviction`), a tuple whose length breaks
  its functor's (`arity/inert-tuple?`, docs/taxonomy.md, \"Arity\"), or a literal or denial
  of a predicate a believed `(not_assertible P)` marks?  The mark is read KB-wide: it is
  forced decontextualized and forced monotonic, so no reader sees it otherwise."
  [kb sx]
  (boolean (or (argument/held? kb (:id sx))
               (and (not (rules/rule? sx))
                    (or (arity/inert-tuple? kb sx)
                        (let [s (:sentence sx)
                              f (nm/functor (if (sx/negation? s) (second s) s))]
                          (and (symbol? f)
                               (tax/has-prop? (reasoning/taxonomy kb) :not-assertible f))))))))

(defn force-sentex!
  "Write the `:mono`, `:out` and `:held` memberships of the stored sentex `sx` into the
  network: `:held` for a rule holding an open application its own context respells
  nowhere (`nat/held-application?`, docs/nat.md).  The assert path calls it before the
  premise mark, so a forced-out fact is never IN, even for one relabel.  A membership
  already right writes nothing."
  [kb sx]
  (let [tms (reasoning/tms kb)
        h   (:id sx)
        put (fn [kind on?]
              (when (not= on? (jtms/forced? tms kind h))
                (jtms/set-forced tms kind [h] on?)))]
    (put :mono (forced-premise? sx))
    (put :out (forced-out? kb sx))
    (when (rules/rule? sx)
      (put :held (nat/held-application? kb sx)))))

(defn- rule-sentex
  "The stored rule at `h` whose justifications are firings, or nil when `h` names no stored
  rule or a rule of `kv/mint-rules`, which no engine fires (`kv/mint-rule-kind`)."
  [kb h]
  (when (integer? h)
    (let [sx (p/get-sentex (:records kb) h)]
      (when (and (rules/rule? sx) (nil? (kv/mint-rule-kind sx))) sx))))

(defn- concluded-literal
  "The literal the rule consequent `c` concludes, its `not` wrappers peeled."
  [c]
  (if (= 'not (nm/functor c)) (recur (second c)) c))

(defn- declared-firings
  "The ids of the firings of every stored rule that can conclude a predicate a declaration
  makes forced-monotonic (`decide/declared`), or its denial, whose conclusion a reader that
  sees an IN declaration of its predicate sees (`tax/contexts-seen-with-global`).  The
  rules are those filed under the predicate's consequent key or the variable-consequent
  key, and the rules under `not` whose concluded literal has that functor or a variable
  one.  Read off the rule index and the unscoped `genlCx` closure in every context, since
  `vaelii.core/violations` is a whole-KB report, so the cost is those rules' firings and
  not the predicates' fact extent."
  [kb]
  (let [tax   (reasoning/taxonomy kb)
        tms   (reasoning/tms kb)
        decls (reduce-kv (fn [m [_ pred] hcs]
                           (update m pred (fnil into #{})
                                   (keep (fn [[h c]] (when (jtms/in? tms h) c))) hcs))
                         {} (decide/declared tax))]
    (when (seq decls)
      (let [idx     (:index kb)
            recs    (:records kb)
            by-key  #(reads/as-stored-rules-by-consequent-global idx %)
            negated (filter #(let [f (some->> (rule-sentex kb %) :consequent
                                              concluded-literal nm/functor)]
                               (or (sx/variable? f) (contains? decls f)))
                            (by-key 'not))
            rules   (-> #{}
                        (into (mapcat by-key) (keys decls))
                        (into (remove #(kb/mint-kind kb %)) (by-key p/var-consequent-key))
                        (into negated))
            ;; `[jid pred context]` of each firing concluding a declared predicate
            firings (into [] (mapcat (fn [rh]
                                       (keep #(let [j (jtms/justification tms %)
                                                    c (when (= rh (:informant j))
                                                        (p/get-sentex recs (:consequence j)))
                                                    f (some-> c sx/sentence-of concluded-literal nm/functor)]
                                                (when (contains? decls f) [% f (:context c)]))
                                             (jtms/dependents tms rh))))
                          rules)
            seen    (into {} (map (fn [[f fs]]
                                    (let [xs (into #{} (map peek) fs)]
                                      [f (into #{} (mapcat #(tax/contexts-seen-with-global tax % xs))
                                               (decls f))])))
                          (group-by second firings))]
        (into [] (keep (fn [[jid f x]] (when (contains? (seen f) x) jid))) firings)))))

(defn forced-conclusion-entries
  "The `:forced-conclusion` violations `forced-conclusion-violation` reads over every reader
  of the firings in the `:void` forced set and the `declared-firings`.  A firing has none
  when its rule concludes the same sentex through a valid firing it does not convict
  (`jtms/justification-confers`) whose handles the conclusion's context believes.  Each
  entry is the violation with `:sentence` the conclusion's stored spelling, `:context` its
  context and `:rule` the rule's handle, and carries no `:run`.  Equal entries are one; the
  order is content order of the conclusion, its context and the rule's sentence, never a
  handle's."
  [kb]
  (let [tms       (reasoning/tms kb)
        recs      (:records kb)
        on        (union-reading kb)
        convicted (into {} (keep (fn [jid]
                                   (let [j  (jtms/justification tms jid)
                                         rh (:informant j)
                                         c  (some->> (:consequence j) (p/get-sentex recs))]
                                     ;; a mint held void is no firing (`special/hold-type-mints!`)
                                     (when (and c (integer? rh) (not (kb/mint-informant? kb rh)))
                                       (let [s (sx/sentence-of c)]
                                         (when-let [v (when (forced-conclusion-violation kb rh s on nil (:antecedents j))
                                                        (forced-conclusion-violation kb rh s on (firing-bindings kb jid)
                                                                                     (:antecedents j)))]
                                           [jid (assoc v :sentence s :context (:context c) :rule rh)]))))))
                        (into (set (jtms/forced-members tms :void)) (declared-firings kb)))
        hidden    (memoize #(exc/belief-hidden-fn kb %))
        twin?     (fn [[jid {cx :context}]]
                    (let [j (jtms/justification tms jid)]
                      (some #(let [k (jtms/justification tms %)]
                               (and (not (contains? convicted %)) (= (:informant j) (:informant k))
                                    (jtms/justification-confers tms %)
                                    (not-any? (hidden cx) (jtms/rests-on k))))
                            (jtms/supports tms (:consequence j)))))]
    (->> convicted
         (into #{} (comp (remove twin?) (map val)))
         (nm/sort-by-content-key (fn [e] [(:sentence e) (:context e)
                                          (some-> (p/get-sentex recs (:rule e)) sx/sentence-of)]))
         vec)))

(defn- put-forced
  "`acc` with `id` under `[kind on?]` when its membership in forced set `kind` moves."
  [tms acc kind id on?]
  (let [on? (boolean on?)]
    (if (= on? (jtms/forced? tms kind id))
      acc
      (update acc [kind on?] (fnil conj []) id))))

(defn- put-void
  "`acc` with the `:void` membership of the firing `jid` of the rule at `rh`, concluding
  the stored `conclusion`, put (`put-forced`)."
  [kb acc jid rh conclusion]
  (let [tms   (reasoning/tms kb)
        s     (:sentence conclusion)
        antes (:antecedents (jtms/justification tms jid))
        v?    #(and (forced-conclusion-violation kb rh s (union-reading kb) % antes)
                    (network-void? kb rh s % antes))]
    (put-forced tms acc :void jid (and (v? nil) (v? (firing-bindings kb jid))))))

(defn- forcing-moves
  "Add to `acc` the forced memberships that move for the stored sentex `sx` and for the
  firings that conclude it or that its rule informs, as `{[kind on?] [id …]}`.  With
  `matched?`, the firings citing `sx` as an antecedent are read as well."
  [kb matched? acc sx]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)
        h    (:id sx)
        acc  (put-forced tms acc :mono h (forced-premise? sx))]
    (cond
      ;; a mint is no firing, so a rule of `kv/mint-rules` holds none void
      (kv/mint-rule-kind sx) acc
      ;; a firing is read only when its conclusion can be forced-monotonic now, or when it
      ;; is held void now and the forced-monotonic set may have released it
      (rules/rule? sx)
      (let [c       (:consequent sx)
            body    (if (sx/negation? c) (second c) c)
            reach?  (let [f   (nm/functor body)
                          tax (reasoning/taxonomy kb)]
                      (or (sx/variable? f)
                          (and (symbol? f)
                               (or (decide/forced-monotonic? tax :forced-monotonic f)
                                   (decide/forced-monotonic? tax :forced-between-predicates f)))))]
        (reduce (fn [acc jid]
                  (let [j (jtms/justification tms jid)]
                    (if (and (= h (:informant j)) (or reach? (jtms/forced? tms :void jid)))
                      (if-let [conclusion (p/get-sentex recs (:consequence j))]
                        (put-void kb acc jid h conclusion)
                        acc)
                      acc)))
                acc (sort (jtms/dependents tms h))))
      :else
      (let [acc (reduce (fn [acc jid]
                          (let [rh (:informant (jtms/justification tms jid))]
                            (if (rule-sentex kb rh) (put-void kb acc jid rh sx) acc)))
                        (put-forced tms acc :out h (forced-out? kb sx))
                        (sort (jtms/supports tms h)))]
        (if-not matched?
          acc
          (reduce (fn [acc jid]
                    (let [j  (jtms/justification tms jid)
                          rh (:informant j)
                          c  (when (rule-sentex kb rh) (p/get-sentex recs (:consequence j)))]
                      (if c (put-void kb acc jid rh c) acc)))
                  acc (sort (jtms/dependents tms h))))))))

(defn- set-moves!
  "Write the forced memberships `moves`, `{[kind on?] [id …]}`, into the network, and answer
  whether any moved."
  [kb moves]
  (doseq [[[kind on?] ids] moves]
    (jtms/set-forced (reasoning/tms kb) kind ids on?))
  (boolean (seq moves)))

(defn force-sentexes!
  "Rewrite the network's forced memberships for the stored sentexes `sxs` and the
  firings each concludes or informs, from the forced-monotonic set as it stands.  It logs nothing: the
  chainer logs a convicted firing once, as its justification is added.  The relabel each
  set change runs is the whole recompute: nothing stored is written or deleted.  Answers
  whether any membership moved.  With `matched?` false, the firings citing each sentex as an
  antecedent are left out; `force-stored!` reads each through its forced conclusion."
  ([kb sxs] (force-sentexes! kb sxs true))
  ([kb sxs matched?]
   (set-moves! kb (reduce #(forcing-moves kb matched? %1 %2) {} sxs))))

(defn- released-moves
  "The `:void` moves of the firings held void that cite a stored literal of `pred` among
  their antecedent handles, each read again (`put-void`): a predicate joining the
  forced-monotonic set releases no firing outside the `:void` set."
  [kb pred]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)]
    (reduce (fn [acc jid]
              (let [j  (jtms/justification tms jid)
                    rh (:informant j)]
                (if (and (rule-sentex kb rh)
                         (some #(and (integer? %) (= pred (some-> (p/get-sentex recs %) :sentence nm/functor)))
                               (:antecedents j)))
                  (if-let [c (p/get-sentex recs (:consequence j))] (put-void kb acc jid rh c) acc)
                  acc)))
            {} (sort (jtms/forced-members tms :void)))))

(defn force-reach!
  "Rewrite the forced memberships over what `pred` reaches after it joins or leaves the
  forced-monotonic set (docs/nmtms.md, \"The forced-monotonic set\"), and answer the
  handles of the rules in that reach, which a re-join restores a swept void firing from.
  `global?` names a move of the baseline set (`decide/global?`): the reach is every stored
  sentex mentioning `pred` and their firings.  A declaration elsewhere moves no denial's
  `:out` membership, so its reach is the rules reading or concluding `pred`, the rules with
  a variable consequent among them, their firings, and the firings citing a literal of
  `pred`: read off `pred`'s literals on a leave, and the `released-moves` on a join
  (`joined?`).  Both read every context, since the forced sets are network state."
  ([kb pred global?] (force-reach! kb pred global? false))
  ([kb pred global? joined?]
   (let [idx  (:index kb)
         join (and joined? (not global?))
         sxs  (if global?
                (into [] (kb/find-sentexes kb pred))
                (into [] (comp (distinct) (keep #(p/get-sentex (:records kb) %)))
                      (concat (reads/as-stored-rules-by-antecedent-global idx pred)
                              (res/concluding-rule-handles kb pred)
                              (when-not join (reads/as-stored-with-functor idx pred)))))]
     (set-moves! kb (reduce #(forcing-moves kb true %1 %2) (if join (released-moves kb pred) {}) sxs))
     (into [] (comp (filter rules/rule?) (map :id)) sxs))))

(defn force-stored!
  "Write every forced membership the stored content takes under the forced-monotonic set
  and the KB-wide `not_assertible` marks: `recover`'s pass, run once the taxonomy replay
  has rebuilt the properties.  A stored denial of a forced-monotonic literal with no premise
  mark and no support is the record an older store kept inert, and it takes the
  `:default` premise mark it was written with
  (docs/nmtms.md, \"The forced-monotonic set\").  A stored rule `nat/held-application?`
  holds is forced `:held` again (docs/nat.md, \"The corresponding predicate\")."
  [kb]
  (let [tax  (reasoning/taxonomy kb)
        tms  (reasoning/tms kb)
        preds (sort (into (set (tax/props tax :not-assertible))
                          (mapcat #(decide/forced-predicates tax %)) decide/forced-kinds))
        by-h (with-open [r (progress/start ::force-read "recover: read the forced predicates' sentexes"
                                           nil)]
               ;; `kb/find-sentexes` of each atom, the records hinted a chunk ahead
               (into {} (comp (keep #(p/get-sentex (:records kb) %)) (map (juxt :id identity)))
                     (cap/hinting (cap/prefetcher (:records kb)) cap/recovery-hint-chunk
                                  (progress/each r (distinct (mapcat #(reads/as-stored-with-term (:index kb) %)
                                                                     preds))))))
        sxs  (vals by-h)]
    (with-open [r (progress/start ::force-stored "recover: write the forced memberships"
                                  (count by-h))]
      (force-sentexes! kb (progress/each r sxs) false))
    (run! #(force-sentex! kb %) (nat/held-application-rules kb))
    (doseq [{h :id s :sentence} sxs
            :when (and (sx/negation? s) (forced-monotonic? kb (second s))
                       (not (jtms/premise? tms h))
                       (empty? (jtms/supports tms h)))]
      (p/mark-premise (:records kb) h :default)
      (jtms/add-premise tms h :default))))

;; ---- an argument that fails its declared type is held inert ---------------------
;;
;; `assert` stores a fact whose argument an argument declaration convicts and holds it in
;; the `:out` forced set (docs/argtypes.md, "An argument that fails its declared type is
;; held inert").  The verdict is `argument-conviction` of the stored fact, decided at its
;; write (`constraint-checks`' `:conviction`) and again at the settle for every fact a
;; queued write can move (`refresh-argument-holds!`).

(defn argument-conviction
  "The argument conviction `assert` holds the stored sentex `sx` inert under, as a
  violation value, or nil.  For a fact, the first violation of `argument-problem`'s arms
  and then `args-quoted-problem` that `held-inert?` accepts, read from `sx`'s own context
  as `constraint-checks` reads a written fact.  For a rule, `rule-conviction`.  Nil for a
  denial."
  [kb sx]
  (if (some? (:antecedent sx))
    (rule-conviction kb sx)
    (when (and sx (not (sx/negative? sx)))
      (binding [*refuse-clashes?* false]
        (let [context (:context sx)
              chk     (checked-sentence kb (:sentence sx))
              pred    (nm/functor chk)]
          (when (symbol? pred)
            (let [types (kb/membership-reader kb context)
                  decls (declaration-reader kb pred context)]
              (or (argument-problem kb chk context types decls held-inert?)
                  (let [q (args-quoted-problem kb chk context types decls)]
                    (when (held-inert? q) q))))))))))

(defn hold-argument-conviction!
  "Record the fact at `h`, of functor `f`, as held for an argument conviction, before its
  forced memberships are written (`force-sentex!`): the assert path's half of the verdict
  `constraint-checks` answered under `:conviction`."
  [kb h f]
  (argument/set-held! kb h f true))

(defn hold-rule-conviction!
  "Record the new rule `sx` as held when `rule-conviction` convicts it, and write its
  `:out` membership: the rule entry points' half of the verdict, run before the rule is
  premised or justified, so a convicted rule is never IN."
  [kb sx]
  (when (rule-conviction kb sx)
    (argument/set-held! kb (:id sx) nil true)
    (jtms/set-forced (reasoning/tms kb) :out [(:id sx)] true)))

(defn held-conviction
  "The argument conviction the stored sentex `sx` is held inert under
  (`argument-conviction`), or nil when the argument family does not hold it."
  [kb sx]
  (when (and sx (argument/held? kb (:id sx)))
    (argument-conviction kb sx)))

(defn argument-constrained?
  "Does a stored argument declaration bind `pred`'s tuples in `context` — is a predicate in
  `pred`'s visible `genl` closure marked as declaring one?  The push-time presence check a
  backward chainer asks before it checks a conclusion's arguments, so a conclusion no
  declaration reaches pays one closure read and no conviction read.  False for a variable
  functor."
  [kb pred context]
  (and (sx/plain-symbol? pred)
       (let [tax (reasoning/taxonomy kb)]
         (and (argument/declares-any? tax)
              (boolean (some #(seq (tax/props-over tax % pred context))
                             (vals tax/arg-declaration-props)))))))

(defn conclusion-conviction
  "The argument conviction that holds the conclusion `sentence` derived in `context` inert,
  or nil when the forward chainer believes the conclusion.  The arms are
  `argument-conviction`'s, asked of a sentence and a context rather than a stored sentex.
  `readers`, when given, is a volatile map the caller keeps for one search; it memoizes the
  membership and declaration reads the search's conclusions share.  The backward chainers
  drop a rule's answer when this answers, as the forward chainer holds the same conclusion
  inert (docs/argtypes.md, \"An argument that fails its declared type is held inert\")."
  ([kb sentence context] (conclusion-conviction kb sentence context nil))
  ([kb sentence context readers]
   (binding [*refuse-clashes?* false]
     (let [chk  (checked-sentence kb sentence)
           pred (nm/functor chk)]
       (when (sx/plain-symbol? pred)
         (let [types (if readers
                       (caches/get-or! readers [::memberships context]
                                       #(kb/membership-reader kb context))
                       (kb/membership-reader kb context))
               decls (if readers
                       (caches/get-or! readers [::declarations pred context]
                                       #(declaration-reader kb pred context))
                       (declaration-reader kb pred context))]
           (or (argument-problem kb chk context types decls held-inert?)
               (let [q (args-quoted-problem kb chk context types decls)]
                 (when (held-inert? q) q)))))))))

(defn conclusion-check
  "A `{:constrained? :convicted?}` pair over the conclusions one backward search derives in
  `context`.  `:constrained?` takes a conclusion predicate and answers whether a visible
  argument declaration binds its tuples (`argument-constrained?`); `:convicted?` takes a
  ground conclusion and answers the conviction the forward chainer would hold it inert
  under (`conclusion-conviction`).  Both memoize for the run: a query writes nothing, so a
  predicate's declaration read stands for the whole search.  `prove-from` and the node
  engine read the pair off their bounds."
  [kb context]
  (let [memo (volatile! {})]
    {:constrained? (fn [pred]
                     (caches/get-or! memo [::constrained pred]
                                     #(argument-constrained? kb pred context)))
     :convicted?   (fn [sentence]
                     (conclusion-conviction kb sentence context memo))}))

(defn- generated-only?
  "Is the stored rule `h` no premise, with every justification a generator's firing
  (`rules/generator-sentex?` of its informant)?"
  [kb h]
  (let [tms (reasoning/tms kb)
        js  (jtms/supports tms h)]
    (and (seq js) (not (jtms/premise? tms h))
         (every? #(let [inf (:informant (jtms/justification tms %))]
                    (and (integer? inf) (rules/generator-sentex? (p/get-sentex (:records kb) inf))))
                 js))))

(defn held-argument-entries
  "The violations of the stored sentexes the argument family holds, read off the stored
  state: `:inert-argument` for a fact and `:inert-rule` for a rule a generator alone did not
  conclude (`generated-only?`), `:sentence` the
  stored spelling, `:context` its context and `:detail` its conviction
  (`held-conviction`).  The order is content order of the sentence and context, never a
  handle's.  The records are hinted a chunk ahead, and the convictions share one
  `*pass-reads*`, as `refresh-argument-holds!` decides them."
  [kb]
  (let [recs (:records kb)]
    (binding [*pass-reads*         (volatile! {})
              exc/*reader-states* (or exc/*reader-states* (volatile! nil))]
      (->> (cap/hinting (cap/prefetcher recs) cap/recovery-hint-chunk (sort (keys (argument/held kb))))
           (into [] (keep (fn [h]
                            (let [sx (p/get-sentex recs h)]
                              (when-let [v (and (not (and (rules/rule? sx) (generated-only? kb h)))
                                                (held-conviction kb sx))]
                                (if (rules/rule? sx)
                                  {:violation :inert-rule :sentence (sx/sentence-of sx)
                                   :context (:context sx) :detail v}
                                  {:violation :inert-argument :sentence (sx/sentence-of sx)
                                   :context (:context sx) :detail v}))))))
           (nm/sort-by-content-key (juxt :sentence :context))
           vec))))

(defn- constrained-functor
  "`(fn [f])`: does some stored argument declaration name `f` or a predicate above it
  (`tax/arg-declaration-props`, over the unscoped closure)?  Memoized per functor.  The
  answer filters candidates over every reader, and each candidate is decided again from
  its own context (`argument-conviction`)."
  [tax]
  (let [prop-sets (into [] (comp (map #(tax/props tax %)) (filter seq)) (vals tax/arg-declaration-props))
        memo      (volatile! {})]
    (fn [f]
      (if-some [b (get @memo f)]
        b
        (let [b (boolean (and (symbol? f) (seq prop-sets)
                              (let [up (tax/genls-global tax f)]
                                (some (fn [r] (or (contains? r f) (some r up))) prop-sets))))]
          (vswap! memo assoc f b)
          b)))))

(defn- declared-functor
  "`(fn [f])`: does some stored argument declaration name `f` itself, in any context?  A
  candidate filter, as `constrained-functor` is."
  [tax]
  (let [prop-sets (into [] (comp (map #(tax/props tax %)) (filter seq)) (vals tax/arg-declaration-props))]
    (fn [f] (boolean (some #(contains? % f) prop-sets)))))

(defn- constrained-functors
  "Every predicate `constrained-functor` accepts: each predicate a stored argument
  declaration names, and every predicate below one, over the unscoped closure.  Sorted
  by print key."
  [tax]
  (->> (vals tax/arg-declaration-props)
       (mapcat #(tax/props tax %))
       (mapcat #(tax/specs-global tax %))
       (filter symbol?)
       distinct
       (sort-by nm/print-key)))

(def ^:private compound-kinds
  "Every expression kind `provers/shape-kinds` can give a compound."
  '[non_atomic_expression ill_formed_expression open_expression closed_expression
    open_formula sentence])

(defn- held-demand-test
  "`{:atom? (fn [x]) :test (fn [types x context]) :values-convict? (fn [types-of xs
  contexts])}` for the demand `dm`, with `:atoms-convict?` beside them for `quotedArg`,
  answering only for a conviction `assert` holds rather than weighs (`held-inert?`): under
  the entailing reading only a value, a `genlArg` individual and a `quotedArg` term can be
  held.  `:atom?` says whether an indexed atom can be held at all.  A test that reads only the
  term's kinds and the context is memoized for the pass (`*pass-reads*`) under the demand's
  kind and type; a value's test is memoized per value where a `:monotonic` definition can
  decide it (`provers/value-definition-reaches?`).  `:values-convict?` and `:atoms-convict?`
  answer whether the test convicts some term of `xs` from some context of `contexts`.  The
  individual floor is a global read, as in `genls-problem` (E17_ALLOW)."
  [kb {:keys [kind type] :as dm} tax]
  (let [constraint? (not *assertive-arg-types?*)
        memo        (pass-read [::held-tests kind type] #(volatile! {}))
        cached      (fn [k f] (caches/get-or! memo k #(boolean (f))))
        reach?      (let [m (pass-read [::value-reach type] #(volatile! {}))]
                      (fn [c] (caches/get-or! m c #(provers/value-definition-reaches? kb type c))))
        ;; the memo key of a value's test: its kinds, or the value itself where a
        ;; definition can decide it
        value-key   (fn [x c]
                      (if (and (reach? c) (provers/literal-value-kind x)) [::value x c] [(value-kinds x) c]))
        ;; whether a test convicts some term of `xs` from some context of `cs`: one term
        ;; per memo key (`by` of the term, and the context), every term from a context a
        ;; definition reaches
        grouped     (fn [test by]
                      (fn [types-of xs cs]
                        (let [reps (delay (vals (into {} (map (juxt by identity)) xs)))]
                          (boolean (some (fn [c] (some #(test (types-of c) % c) (if (reach? c) xs @reps)))
                                         cs)))))
        ;; the same question asked of every term from every context
        each        (fn [test]
                      (fn [types-of xs cs]
                        (boolean (some (fn [c] (some #(test (types-of c) % c) xs)) cs))))
        sep-in      (let [m (pass-read [::disjointness type] #(volatile! {}))]
                      (fn [c] (or (get @m c)
                                  (let [f (tax/disjointness-test tax type c)] (vswap! m assoc c f) f))))
        ;; `separated-type`'s test, true of a symbol believing a type separated from `type`
        separated?  (fn [types x c] (some? (held-separation kb tax (sep-in c) (:types (types x)) type c)))
        ;; the individual floor: a symbol with no `genl` edge in any context is outside the
        ;; hierarchy, and only one with an edge pays the walk
        floor?      (fn [x] (cached [::floor x]
                                    #(or (empty? (tax/direct-genls-global tax x))
                                         (not (tax/genl?-global tax x 'thing)))))]
    (case kind
      :arg-type
      (let [test (fn [types x c]
                   (if (checkable-term? x)
                     (and constraint? (separated? types x c))
                     (cached (value-key x c) #(outside-declared-type? kb tax types x type c))))]
        {:atom?           (fn [_] constraint?)
         :test            test
         :values-convict? (grouped test value-kinds)})
      :inter-arg-type
      (let [test (fn [types x c]
                   (and constraint? (checkable-term? x) (separated? types x c)))]
        {:atom?           (fn [_] constraint?)
         :test            test
         :values-convict? (each test)})
      :arg-genl
      (let [test (fn [_ x c]
                   (and (checkable-term? x)
                        (or (and constraint? ((sep-in c) x))
                            (and (nm/individual? x) (floor? x)))))]
        {:atom?           (fn [x] (or constraint? (nm/individual? x)))
         :test            test
         :values-convict? (each test)})
      :quoted-arg-type
      (let [test     (fn [_ x c]
                       (cached (if (value-kind x) (into [(value-kind x)] (value-key x c)) [nil (provers/shape-kinds x) c])
                               #(breaks-demand? kb dm tax nil x c)))
            convict? (grouped test (juxt value-kind value-kinds))]
        {:atom?           (fn [_] true)
         :test            test
         :values-convict? convict?
         :atoms-convict?  convict?}))))

(defn- declaration-candidates
  "The handles of the stored facts the argument declaration `d` (a stored sentex) can hold
  inert among the tuples of the predicates `preds`, stated in a context that sees `d`'s.  For
  a declaration with per-argument demands (`declaration-demand`, `covering-demands`), the
  distinct atoms at each position it types are tested (`held-demand-test`) and only a
  convicted atom's tuples are read.  A value at the position is read off the functor and
  tested from its fact's context, only when some value convicts from a context stating the
  predicate.  A compound is read for a `quotedArg` demand alone, when one is stored there
  (`reads/as-stored-tokens-at-global`) and the declared type is separated from some compound
  kind (`compound-kinds`).  A position a covering form types runs to the longest stored tuple
  (`reads/as-stored-shape-lengths`).  Any other declaration makes every stored tuple of
  `preds` a candidate.  The atoms are read over every context, a superset
  `argument-conviction` decides again.  A predicate with no stored fact
  (`reads/stored-count-with-functor`) is dropped first."
  [kb d preds]
  (let [tax   (reasoning/taxonomy kb)
        idx   (:index kb)
        preds (filterv #(pos? (long (reads/stored-count-with-functor idx %))) preds)
        seen  (when-not (tax/root-context? (:context d))
                (pass-read [::context-down (:context d)] #(set (tax/context-down-global tax (:context d)))))
        chk   (:sentence d)]
    (when (seq preds)
      (if-let [dm (or (declaration-demand chk) (covering-demands chk))]
        (let [memo    (pass-read ::membership-readers #(volatile! {}))
              readers (fn [c] (or (get @memo c)
                                  (let [r (kb/membership-reader kb c)] (vswap! memo assoc c r) r)))
              recs    (:records kb)
              {atom? :atom? test :test :keys [values-convict? atoms-convict?]} (held-demand-test kb dm tax)
              compounds? (and (= :quoted-arg-type (:kind dm))
                              (pass-read [::compound-separated (:type dm)]
                                         ;; read unscoped: a context below `d`'s can separate
                                         ;; the type from a compound kind
                                         #(boolean (some (tax/disjointness-test tax (:type dm) nil (constantly false))
                                                         compound-kinds))))]
          (for [p     preds
                pos   (if-let [n (:pos dm)]
                        [n]
                        (range (:from dm) (inc (reduce max 0 (reads/as-stored-shape-lengths idx p)))))
                :let  [ts (pass-read [::tokens-at p pos] #(reads/as-stored-tokens-at-global idx p pos))
                       xs (pass-read [::atoms-at p pos] #(into #{} (remove sx/subterm-mark?) ts))
                       ;; a value has no argument root, so its tuples are read off the
                       ;; functor and tested from each fact's context: a context below
                       ;; `d`'s can convict a value `d`'s context does not
                       vs (into #{} (remove sx/indexable-term?) xs)
                       ;; an atom's contexts and the functor are read only when a test
                       ;; convicts some term there from a context stating `p`, and the
                       ;; compounds only when one stands at `pos`
                       cs  (delay (first (if seen
                                           (reads/as-stored-contexts-with-functor idx p seen)
                                           (reads/as-stored-contexts-with-functor-global idx p))))
                       as  (filterv #(and (sx/indexable-term? %) (atom? %)) xs)
                       as? (or (nil? atoms-convict?) (and (seq as) (atoms-convict? readers as @cs)))
                       vs? (and (seq vs) (values-convict? readers vs @cs))
                       cs? (and compounds? (boolean (some sx/subterm-mark? ts)))]
                h     (concat
                       (for [x     (when as? as)
                             c     (if seen
                                     (reads/as-stored-contexts-with-arg-in idx p pos x seen)
                                     (reads/as-stored-contexts-with-arg-global idx p pos x))
                             :when (test (readers c) x c)
                             h     (reads/as-stored-with-args-in idx p {pos x} #{c})]
                         h)
                       (when (or vs? cs?)
                         (filter (fn [h]
                                   (let [sx (p/get-sentex recs h)
                                         a  (some-> sx :sentence nm/args vec (arg-at pos))]
                                     (or (and vs? (contains? vs a)
                                              (test (readers (:context sx)) a (:context sx)))
                                         (and cs? (sequential? a)
                                              (test nil a (:context sx))))))
                                 (reads/as-stored-with-functor-in idx p seen))))]
            h))
        (for [p preds h (reads/as-stored-with-functor-in idx p seen)] h)))))

(defn- declarations-of
  "The stored argument declarations naming `p` at argument 1, in the contexts `ctxs` or in
  every context when `ctxs` is nil."
  [kb p ctxs]
  (let [idx  (:index kb)
        recs (:records kb)]
    (into [] (comp (mapcat #(if ctxs
                              (reads/as-stored-with-args-in idx % {1 p} ctxs)
                              (reads/as-stored-with-args idx % {1 p})))
                   (keep #(p/get-sentex recs %))
                   (filter #(nil? (:antecedent %))))
          (sort argument/declaration-functors))))

(def ^:private spec-walk-limit
  "The most specializations of a moved type the refresh walks before reading every stored
  declaration instead (`lattice-candidates`)."
  512)

(defn- value-kind-moved?
  "Does the moved type `e` stand at or above a kind a value or a compound carries, so a
  `genl` edge or a separation at `e` can move what a value argument is (`value-kinds`) or
  which kind of a compound is separated (`compound-kind-against`)?  Read over every
  context's edges, since the answer widens a candidate set."
  [tax e]
  (boolean (some #(tax/genl?-global tax % e)
                 (concat syntactic-roots compound-kinds
                         '[positive_integer negative_integer
                           non_negative_integer non_positive_integer]))))

(defn- all-declarations
  "Every stored argument declaration, as sentexes."
  [kb]
  (let [idx  (:index kb)
        recs (:records kb)]
    (with-open [r (progress/start ::all-declarations "settle: read the argument declarations" nil)]
      (into [] (comp (keep #(p/get-sentex recs %))
                     (filter sx/positive-fact?))
            (progress/each r (mapcat #(reads/as-stored-with-functor idx %)
                                     (sort argument/declaration-functors)))))))

(defn- declared-types
  "The types the stored argument declaration `d` names: each symbol argument after its
  predicate."
  [d]
  (into #{} (filter #(and (symbol? %) (not (sx/variable? %)))) (drop 2 (:sentence d))))

(defn- declarations-naming
  "The stored argument declarations naming one of the types `ts` as a declared type, at
  argument 2, 3 or 5, read over every context."
  [kb ts]
  (let [idx (:index kb)]
    (into [] (comp (mapcat (fn [t] (mapcat #(reads/as-stored-with-arg-global idx % t) [2 3 5])))
                   (distinct)
                   (keep #(p/get-sentex (:records kb) %))
                   (filter #(contains? argument/declaration-functors (nm/functor (:sentence %)))))
          (sort-by nm/print-key ts))))

(defn- members-below
  "The symbols a stored membership in the type `t` or a type below it names, read over
  every context, sorted by print key.  The read covers every context because the symbols
  name candidate rules, each decided again from its own context (`rule-conviction`)."
  [kb tax t]
  (let [idx  (:index kb)
        recs (:records kb)]
    (->> (cons t (tax/specs-global tax t))
         (mapcat #(reads/as-stored-with-functor idx %))
         (keep #(let [s (:sentence (p/get-sentex recs %))]
                  (when (and (seq? s) (= 2 (count s)) (symbol? (second s))) (second s))))
         distinct
         (sort-by nm/print-key))))

(defn- type-level-rules
  "The handles of the rules whose variables a type-level position can constrain: the
  rules on a predicate a `genlArg` declaration names or below one, and on a
  `type_relation_predicate` (`literal-variable-constraints`).  The read covers every
  context because the handles are a candidate superset, each decided again from its own
  context (`rule-conviction`)."
  [kb tax]
  (rules-on kb (concat (mapcat #(tax/specs-global tax %) (tax/props tax (get tax/arg-declaration-props 'genlArg)))
                       (members-below kb tax 'type_relation_predicate))))

(defn- declarations-below
  "The stored argument declarations naming a type at or below one of the types `ends`,
  read in one pass over every stored declaration.  The ends above each declared type are
  read off one memo (`tax/genls-global-among`), so the types above many declared types
  are walked once for all of them and for every end.  Read over every context's edges: a
  superset `argument-conviction` decides again from each sentex's own context."
  [kb tax ends]
  (let [among (set ends)
        memo  (volatile! {})
        decls (all-declarations kb)]
    (with-open [r (progress/start ::declarations-below
                                  "settle: find the declarations below the moved types with many specializations"
                                  (count decls))]
      (into [] (filter (fn [d] (some #(seq (tax/genls-global-among tax % among memo)) (declared-types d))))
            (progress/each r decls)))))

(defn- end-candidates
  "The handles a `genl` edge or a separation moved at the type or predicate `e`, whose
  specializations are `below` (nil when more than `spec-walk-limit`), can move the
  verdict of, apart from the tuples under the declarations naming a type at or below `e`
  (`lattice-candidates`): the tuples at or below `e` under a declaration on a predicate at
  or above it, held (`(held-under preds)`) or not, with the rules on those predicates
  (`rules-on`); the rules on the members of `e` when `e` is at or below
  `type_relation_predicate`; and, with `symbols?`, every stored fact naming a term a type
  at or below `e` holds.  Read over every context's edges and tuples, as
  `lattice-candidates` reads."
  [kb tax e below symbols? constrained? held-under]
  (let [idx   (:index kb)
        preds (when (constrained? e) (vec (sort-by nm/print-key (tax/specs-global tax e))))]
    (concat
     (when preds
       (concat
        (held-under preds)
        (rules-on kb preds)
        (mapcat #(declaration-candidates kb % preds)
                (mapcat #(declarations-of kb % nil) (filter (declared-functor tax) (tax/genls-global tax e))))))
     (when (or (= 'type_relation_predicate e) (tax/genl?-global tax e 'type_relation_predicate))
       (rules-on kb (members-below kb tax e)))
     (when symbols?
       (for [t     (sort-by nm/print-key below)
             m     (reads/as-stored-with-functor idx t)
             :let  [s (:sentence (p/get-sentex (:records kb) m))]
             :when (and (seq? s) (= 2 (count s)) (symbol? (second s)))
             h     (reads/as-stored-with-term idx (second s))]
         h)))))

(defn- lattice-candidates
  "The handles the `genl` edges or separations moved at the types or predicates `ends`
  can move the verdict of, as a set, or `::whole` when every declaration is owed a read:
  an end sits at or above a value kind, or, with `symbols?`, has more specializations
  than `spec-walk-limit`.  The handles are each end's `end-candidates`; the tuples under
  each declaration naming a type at or below an end, held or not (`held` is
  `argument/held`), with the rules on its predicates, each declaration read once however
  many ends it is below; and the rules `type-level-rules` names when an end is at or
  above `unary_predicate`.  The declarations below an end with more specializations than
  `spec-walk-limit` are read in one pass (`declarations-below`), the others off the index
  (`declarations-naming`).  Read over every context's edges and tuples: a superset
  `argument-conviction` decides again from each sentex's own context.  Each loop reports
  progress lines, and a shutdown can stop the write before each end and each declaration
  (`dur/check-abort!`)."
  [kb ends symbols? constrained? held]
  (let [tax   (reasoning/taxonomy kb)
        ends  (vec (sort-by nm/print-key ends))
        below (into {} (map (juxt identity #(tax/specs-global-within tax % spec-walk-limit))) ends)
        many  (filterv (comp nil? below) ends)]
    (if (or (some #(value-kind-moved? tax %) ends) (and symbols? (seq many)))
      ::whole
      (let [by    (delay (reduce-kv (fn [m h f] (cond-> m f (update f (fnil conj []) h))) {} held))
            held-under (fn [ps] (mapcat #(get @by %) ps))
            decls (into (sorted-map)
                        (map (juxt :id identity))
                        (concat (when (seq many) (declarations-below kb tax many))
                                (declarations-naming kb (into #{} (mapcat below) ends))))
            hs    (with-open [r (progress/start ::lattice-ends "settle: read what the moved genl ends reach"
                                                (count ends))]
                    (into #{} (mapcat #(do (dur/check-abort!) (end-candidates kb tax % (below %) symbols? constrained? held-under)))
                          (progress/each r ends)))
            hs    (with-open [r (progress/start ::lattice-declarations
                                                "settle: read the tuples under the declarations below the moved genl ends"
                                                (count decls))]
                    (into hs (mapcat #(let [_  (dur/check-abort!)
                                            ps (sort-by nm/print-key (tax/specs-global tax (second (:sentence %))))]
                                        (concat (held-under ps) (rules-on kb ps) (declaration-candidates kb % ps))))
                          (progress/each r (vals decls))))]
        (cond-> hs
          (some #(or (= collection-type %) (tax/genl?-global tax collection-type %)) ends)
          (into (type-level-rules kb tax)))))))

(def ^:dynamic *whole-move-sweeps?*
  "True reads every `genlCx` move whole, as before the moves were split by what each
  reader gains (`tax/context-move`'s `:gains`): the settle's merge and argument-type
  sweeps (`special/move-groups`), its mint withdrawal, and the argument holds
  (`gained-ends-candidates`) over every reader under a moved edge.  The reference
  `genlcx_move_gain_test` holds the split against."
  false)

(def gain-side-blockers
  "The functors whose sentex, stated in a context a `genlCx` move gives a reader, changes
  what the content the reader already saw means to it: a cached relation (a mark, a
  declaration, a `genl` edge, an equality), an arity binding, a function's result
  declaration (`nat/result-types`, which types every application of the function), an
  `except`, a `defeat` and a definition (`sx/defn-predicates`).  A gain stating none of
  them shows the reader facts alone, and a sweep may read what those facts meet in place
  of what the reader saw (`plain-gain?`)."
  (-> (set pr/cached)
      (into '[arity result genlResult resultArg])
      (conj sx/except-functor sx/defeat-functor)
      (into sx/defn-predicates)))

(defn plain-gain?
  "May a sweep of a group of readers a `genlCx` move gives the contexts `gain`
  (`tax/context-move`'s `:gains`) read what the facts of `gain` meet in place of what the
  readers saw?  When `gain` states none of the `gain-side-blockers`, and no context the
  readers see, `seen`, states an `except`: then every pair, meeting or verdict the move
  changes for such a reader holds a fact stored in `gain` and visible to the reader.  An
  `except` the readers see can hide a fact of `gain` from them, which a sweep from
  `gain`'s side would read past."
  [kb gain seen]
  (let [idx (:index kb)
        states? (fn [fs cs] (some #(seq (reads/as-stored-with-functor-in idx % cs)) fs))]
    (not (or (states? gain-side-blockers gain)
             (states? [sx/except-functor] seen)))))

(def ^:private gain-term-posting-limit
  "The most postings a term named in a `genlCx` move's gain may hold for the argument holds
  to read the term's postings (`gained-ends-candidates`); past it the group's readers'
  constrained tuples are read instead."
  4096)

(defn- gained-ends-candidates
  "The stored facts and rules whose argument hold the `genlCx` edges `edges` entering the
  active set can move, their lower ends having only gained edges since the hold was last read
  (`tax/shrinks-since`, `tax/grows-since`), or nil when the moves are read whole: while an
  `except` the edge's readers see reaches a `genlCx` supporter, or past `tax/move-gain-readers`.

  Each edge is read as a move beside every other (`tax/context-move`'s `:gains`, with `edges`
  as `off`).  A verdict moves only at a reader the move gives a context.  Per group of such
  readers: when the gain states facts alone (`plain-gain?`), the sentexes in a reader's
  context naming a term a membership stored there types, each term read off its postings up
  to `gain-term-posting-limit`; else the tuples of `functors` and the rules stored in the
  readers' contexts."
  [kb tax edges functors]
  (let [idx    (:index kb)
        recs   (:records kb)
        sups   {:supports? #(= 'genlCx (nm/functor (some-> (p/get-sentex recs %) sx/body)))
                :count     (reads/stored-count-with-functor idx 'genlCx)
                :handles   #(reads/as-stored-with-functor idx 'genlCx)}
        edges  (vec (sort-by #(mapv nm/print-key %) edges))
        shared (tax/pass-reach tax edges)
        usable? (fn [a b] (not (reads/stored-opposed? idx (list 'genlCx a b))))]
    (when-not *whole-move-sweeps?*
      (let [groups  (reduce (fn [acc [l p :as e]]
                              (if (nil? acc)
                                acc
                                (let [seen (delay ((:seen-of shared) e))
                                      ex   (exc/genlCx-except-contexts kb sups @seen)]
                                  (when-let [gs @(:gains (tax/context-move tax l p ex usable? edges seen))]
                                    (into acc gs)))))
                            [] edges)]
        (when groups
          (for [{:keys [gain readers seen]} (distinct groups)
                :let [rs    (sort-by nm/print-key readers)
                      terms (when (plain-gain? kb gain seen)
                              (into (sorted-set-by #(compare (nm/print-key %1) (nm/print-key %2)))
                                    (comp (mapcat #(reads/as-stored-in-context idx %))
                                          (keep #(p/get-sentex recs %))
                                          (filter #(and (nil? (:antecedent %))
                                                        (= 1 (nm/arity (:sentence %)))))
                                          (mapcat #(rest (:sentence %)))
                                          (mapcat #(tree-seq sequential? seq %))
                                          (filter symbol?)
                                          (remove sx/variable?))
                                    (sort-by nm/print-key gain)))
                      wide? (or (nil? terms)
                                (some #(> (bounded-count (inc gain-term-posting-limit)
                                                         (reads/as-stored-with-term idx %))
                                          gain-term-posting-limit)
                                      terms))]
                h (if wide?
                    (concat (for [f functors
                                  h (reads/as-stored-with-functor-in idx f (set rs))]
                              h)
                            (reads/as-stored-rules-in idx :rule (set rs)))
                    (let [in? (set rs)]
                      (for [t terms
                            h (reads/as-stored-with-term idx t)
                            :when (some-> (p/get-sentex recs h) :context in?)]
                        h)))]
            h))))))

(defn- definition-candidates
  "The handles a definition of the type `t` stored, removed or relabelled can move the
  verdict of (`provers/value-definition`): under each declaration naming a type at or
  below `t`, which inherits `t`'s necessary condition, or at or above `t`, which holds
  the values `t`'s sufficient condition admits, the held facts of the declared predicates
  and the tuples the declaration convicts.  A type at or above every syntactic root is
  skipped, since every value kind is at or below it.  `held` is `argument/held`.  Read
  over every context."
  [kb t held]
  (let [tax   (reasoning/taxonomy kb)
        types (remove (fn [u] (every? #(tax/genl?-global tax % u) syntactic-roots))
                      (into (set (tax/specs-global tax t)) (tax/genls-global tax t)))]
    (for [d     (declarations-naming kb types)
          :let  [preds (sort-by nm/print-key (tax/specs-global tax (second (:sentence d))))
                 under (set preds)]
          h     (concat (keep (fn [[h f]] (when (contains? under f) h)) held)
                        (declaration-candidates kb d preds))]
      h)))

(defn- redecide-holds!
  "Decide `argument-conviction` again for each stored sentex among the handles `hs`, and
  write the moved holds and `:out` memberships (`forced-out?` for a fact no longer held).
  Answers the handles taken out of `:out`, in handle order."
  [kb hs]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)
        out  (volatile! {true [] false []})
        ;; `hs` is lazy, and realizing it reads the candidates
        hs   (with-open [r (progress/start ::hold-candidates "settle: gather the argument hold candidates"
                                           nil)]
               (sort (distinct (progress/each r hs))))]
    (with-open [r (progress/start ::redecide-holds "settle: decide the argument holds again"
                                  (count hs))]
      (doseq [h (cap/hinting (cap/prefetcher recs) cap/recovery-hint-chunk hs)]
        (let [sx  (p/get-sentex recs h)
              on? (some? (argument-conviction kb sx))]
          (when (not= on? (argument/held? kb h))
            (argument/set-held! kb h (some-> sx :sentence nm/functor) on?))
          (when sx
            (let [out? (forced-out? kb sx)]
              (when (not= out? (jtms/forced? tms :out h))
                (vswap! out update out? conj h)))))
        (progress/tick! r)))
    (doseq [[on? ids] @out :when (seq ids)]
      (jtms/set-forced tms :out ids on?))
    (get @out false)))

(defn refresh-argument-holds!
  "Decide the argument holds again for every stored fact and rule a queued write can move
  (`argument/take!`), with `read-under` the taxonomy generations a conviction is read under
  (`special/conviction-generations`).  The candidates are the tuples and rules a moved
  declaration, definition, `type_relation_predicate` membership, `genl` edge, separation or
  `genlCx` edge reaches (`rules-on`, `lattice-candidates`, `constrained-functors`,
  `definition-candidates`), and under the constraint-only reading the facts naming a term
  whose membership moved.  A recover, a rebuilt relation, or a move at a value kind reads
  every declaration whole.  The candidates are read over every context, and each is decided
  from its own (`argument-conviction`).  The queue is taken once the lattice candidates are
  read, so a shutdown that stops the write there leaves it in place.  Answers the handles
  taken out of `:out` (`redecide-holds!`), or nil when nothing was queued."
  [kb read-under]
  (let [tax (reasoning/taxonomy kb)]
    (when (argument/moved? tax @(reasoning/nogood-candidates kb) read-under)
      ;; one memo for the pass's reads, the candidates' and the decisions' (`pass-read`)
      (binding [*pass-reads*         (volatile! {})
                exc/*reader-states* (or exc/*reader-states* (volatile! nil))]
        (let [{:keys [decls terms kinds defns seps from owed?]} (argument/queued kb read-under)
              idx          (:index kb)
              symbols?     (not *assertive-arg-types?*)
              constrained? (constrained-functor tax)
              held         (argument/held kb)
              ;; a KB whose taxonomy holds no declaration reads no declaration extent
              whole-scan   (fn [] (concat (keys held)
                                          (when (argument/declares-any? tax)
                                            (concat
                                             (mapcat #(declaration-candidates
                                                       kb % (sort-by nm/print-key (tax/specs-global tax (second (:sentence %)))))
                                                     (all-declarations kb))
                                             (rules-on kb (constrained-functors tax))
                                             (type-level-rules kb tax)))))
              whole?       (or owed? (nil? from) (not= (first from) (first read-under)))
              lattice      (when (and (not whole?) (or (not= from read-under) (seq seps)))
                             (let [[_ g gc sep] from
                                   [_ g' gc' sep'] read-under
                                   ends (cond-> (set seps)
                                          (not= g g')            (into (tax/moves-since tax :genl g))
                                          (not (identical? sep sep')) (into (tax/separation-moves sep sep')))
                                   cxs  (when (not= gc gc') (tax/moves-since tax :genlCx gc))
                                   hs   (lattice-candidates kb ends symbols? constrained? held)]
                               (if (= ::whole hs)
                                 ::whole
                                 (concat hs
                                         ;; the constrained tuples alone: a context's other
                                         ;; facts are dropped by the filter below
                                         (when (seq cxs)
                                           ;; an end that only gained edges is read by what
                                           ;; its readers gain, the others whole
                                           (let [shrunk (tax/shrinks-since tax :genlCx gc)
                                                 grows  (tax/grows-since tax :genlCx gc)
                                                 edges  (into [] (filter (fn [[a b]] (and (contains? cxs a)
                                                                                          (not (contains? shrunk a))
                                                                                          (contains? (tax/context-parents-global tax a) b))))
                                                              grows)
                                                 gained (when (and grows (seq edges))
                                                          (gained-ends-candidates kb tax edges (constrained-functors tax)))
                                                 ;; an end no grown edge names moved some other way
                                                 shrunk (into shrunk (remove (into #{} (map first) edges)) cxs)
                                                 wide   (if (some? gained) (filterv shrunk cxs) cxs)
                                                 below  (into #{} (mapcat #(tax/context-down-global tax %)) wide)]
                                             (concat
                                              gained
                                              (for [f (constrained-functors tax)
                                                    h (reads/as-stored-with-functor-in idx f below)]
                                                h)
                                              (reads/as-stored-rules-in idx :rule below))))))))
              ;; taken past the lattice read, where a shutdown can stop the write with the
              ;; queue in place
              _            (argument/take! kb read-under)
              hs           (if (or whole? (= ::whole lattice))
                             (whole-scan)
                             (concat
                              lattice
                              (for [[p dc] (sort-by #(nm/print-key (vec %)) decls)
                                    :let   [preds (sort-by nm/print-key (tax/specs-global tax p))
                                            under (set preds)]
                                    h      (concat (keep (fn [[h f]] (when (contains? under f) h)) held)
                                                   (rules-on kb preds)
                                                   (mapcat #(declaration-candidates kb % preds)
                                                           (declarations-of kb p #{dc})))]
                                h)
                              (rules-on kb (sort-by nm/print-key kinds))
                              (mapcat #(definition-candidates kb % held) (sort-by nm/print-key defns))
                              (when symbols?
                                (mapcat #(reads/as-stored-with-term idx %) (sort-by nm/print-key terms)))))]
          (redecide-holds! kb (filter (fn [h] (let [sx (p/get-sentex (:records kb) h)]
                                                (or (argument/held? kb h)
                                                    (rules/rule? sx)
                                                    (and sx (constrained? (nm/functor (:sentence sx)))))))
                                      hs)))))))

(def ^:private declaration-functor
  "The forcing declaration functor of each taxonomy property `declaration-kind` names."
  (into {} (map (fn [[functor kind]] [kind functor])) declaration-kind))

(defn forcing-retraction-problem
  "The `:uncleared-forcing` refusal of retracting the sentex at `handle`, as a value, or
  nil: the handle states a forcing declaration whose predicate has no established unforced
  semantics (`uncleared-forcing`).  The test reads the taxonomy keys the handle installs,
  one read through the supporter cache, and fetches no record: a declaration installs the
  `[:prop kind predicate]` key its sentence names.  A KB storing no `declaration-kind`
  functor answers nil off one count read per functor.  `where` names the entry point."
  [kb handle where]
  (let [ix (:index kb)]
    (when (some #(pos? (long (reads/stored-count-with-functor ix %))) (keys declaration-kind))
      (some (fn [k]
              (when (and (vector? k) (= 3 (count k)) (= :prop (first k)))
                (let [[_ kind pred] k
                      functor (declaration-functor kind)
                      missing (when functor (get uncleared-forcing [functor pred]))]
                  (when missing
                    {:type :uncleared-forcing :handle handle :predicate pred :missing missing
                     :operation where
                     :message (str (pr-str (list functor pred)) " is not retracted: " pred
                                   " has no unforced semantics yet (" (name missing)
                                   "), so its declaration stays")}))))
            (tax/installed-keys (reasoning/taxonomy kb) handle)))))

;; ---- storable values ----------------------------------------------------
;; A sentence's leaves must survive the durable log.  Symbols and keywords (the
;; vocabulary), strings/numbers/chars (the values), and booleans/nil — everything a
;; sentence is built from — always do, and are cleared without a freeze so the assert
;; hot path pays one type-check per leaf and no serialization.  Anything else (a
;; function, an atom/ref, an open stream, a Serializable object off nippy's thaw
;; allowlist) is put through the freeze/thaw pair the on-disk backends run, and refused
;; if either throws — so a value stores in every backend or none, rather than in memory
;; and then throwing at write time on the first disk backend.

(defn- storable-scalar?
  "A leaf nippy always round-trips, recognised without a freeze.  Ordered by how often
  a sentence's leaves are each — the vocabulary (symbols, keywords) and values
  (strings, numbers) first, the rarer nil/boolean/char last."
  [v]
  (or (symbol? v) (keyword? v) (string? v) (number? v)
      (nil? v) (boolean? v) (char? v)))

(defonce ^{:private true
           :tag java.util.concurrent.ConcurrentHashMap
           :doc "Storability memoized by class.  Every value that reaches the freeze probe is a leaf
  that is neither a scalar nor a collection, and for those it is a property of the
  *class* — a `Date` always freezes and thaws, a function never does, and nippy's own
  thaw allowlist is class-keyed — so the probe runs once per class, not once per value.
  A bulk load of dated facts or facts carrying an id then pays one freeze/thaw for the type, not
  one per fact.  Bounded by the distinct non-scalar leaf classes a process ever asserts,
  which is a handful."}
  storable-class-cache
  (java.util.concurrent.ConcurrentHashMap.))

(defn- nippy-storable?
  "Does a value of `v`'s class survive a nippy freeze *and* thaw without throwing, the pair
  the durable log runs on write and read?  Not a `=` round-trip and not freeze alone.  The
  thaw is the one the durable readers run (`vaelii.impl.io.thaw`).  Memoized by class
  (`storable-class-cache`).  Only an `Exception` is a verdict: an `Error` such as an
  `OutOfMemoryError` says nothing about the class, so it propagates uncached and does not
  refuse every later value of that class until the process exits."
  [v]
  (let [c      (class v)
        cached (.get storable-class-cache c)]
    (cond
      (identical? Boolean/TRUE cached)  true
      (identical? Boolean/FALSE cached) false
      :else (let [ok (try (safe/thaw (nippy/freeze v)) true
                          (catch Exception _ false))]
              (.put storable-class-cache c (if ok Boolean/TRUE Boolean/FALSE))
              ok))))

(defn- first-unstorable
  "The first value anywhere in `x` a stored sentence may not carry, as `[kind value]`, or
  nil.  Sequentials are descended and a scalar is cleared without a freeze.  Two kinds:

  - `:uncanonical`: a map or set (a record is a map).  `sentex/canon` has nothing to do to an
    unordered collection, so two `=` sentences could freeze to different nippy bytes
    (docs/canonicalization.md), and `nm/form-rank` has no rank for one.
  - `:unserializable`: a leaf whose class does not survive a nippy freeze and thaw
    (`nippy-storable?`).

  The uncanonical test comes first, as the more specific complaint: a map is refused for
  being a map whatever its atoms.  With no order over such a sentence, a content-keyed
  tie-break (`compare-form`) falls back to arrival order."
  [x]
  (cond
    (storable-scalar? x)   nil
    (or (map? x) (set? x)) [:uncanonical x]
    (sequential? x)        (some first-unstorable x)
    :else                  (when-not (nippy-storable? x) [:unserializable x])))

(defn check-encodable
  "Reject a sentence carrying a value a stored sentence may not carry
  (`first-unstorable`).  An unserializable value stores in the in-memory backend and throws
  at the first on-disk write, so refusing it makes the backends agree.  A map or a set has no
  canonical form and no content order, so it is refused and not canonicalized.  Both throw
  `:not-encodable`, carrying the offending value under `:value`."
  [sentence]
  (when-let [[kind v] (first-unstorable sentence)]
    (throw (ex-info (if (= :uncanonical kind)
                      (str "value cannot be stored: " (pr-str v) " — a sentence's content"
                           " is EDN scalars and sequentials, and a map or set has no"
                           " canonical form, so it has neither stable durable bytes nor a"
                           " content order to tie-break on (write a sequential — a vector"
                           " of pairs — or reify the structure as a term)")
                      (str "value cannot be stored: " (pr-str v) " of type "
                           (.getName (class v)) " does not round-trip through the durable"
                           " log (nippy) — a sentence's values must be serializable"))
                    {:type :not-encodable :sentence sentence :value v}))))

(defn- clashing-keys?
  "Does map term `form` name one key with two values: two ground `(EntryFn k v)` entries,
  identical keys, different values?"
  [form]
  (let [kvs (keep (fn [e] (when (and (seq? e) (= 'EntryFn (first e)) (= 3 (count e))
                                     (sx/ground-term? e))
                            (rest e)))
                  (rest form))]
    (some (fn [[_ vs]] (< 1 (count (distinct (map second vs))))) (group-by first kvs))))

(defn term-shape-problem
  "The `:not-well-formed` problem a structural term with malformed content is refused
  with, or nil: a non-finite measure magnitude, or a `MapFn` term giving one key two values.
  `##Inf` and `##NaN` are `number?`s, and a stored `(QuantityIntervalFn 0 ##Inf Second)`
  makes every duration and metric goal in its context throw a NumberFormatException out
  of the magnitude arithmetic, with no `:type`.  A variable magnitude or entry stays
  legal, since a rule antecedent binds it.  `assert`, `check` and an import read it."
  [sentence]
  (when (sequential? sentence)
    (let [bad (fn [x] (and (number? x) (not (Double/isFinite (double x)))))
          q?  #{'QuantityFn 'QuantityIntervalFn}]
      (if-some [t (sx/some-form (fn [form]
                                  (and (sequential? form) (seq form)
                                       (q? (first form)) (some bad (rest form))))
                                sentence)]
        {:type :not-well-formed :sentence sentence
         :message (str "not well-formed: a measure magnitude must be finite, got "
                       (pr-str t))}
        (when-some [m (sx/some-form (fn [form]
                                      (and (seq? form) (= 'MapFn (first form))
                                           (clashing-keys? form)))
                                    sentence)]
          {:type :not-well-formed :sentence sentence
           :message (str "not well-formed: a map gives each key one value, and "
                         (pr-str m) " gives one key two")})))))

(defn empty-meet-problem
  "The `:not-well-formed` problem a meet over a time order whose arguments share no time is
  refused with, or nil: an application of a function `(meetFunctionOf F R)` declares, `R`
  an order with a calendar comparator (`res/meet-order`), two of whose arguments, nested
  applications of `F` flattened, are `datetime/disjoint?`.  Read in `sentence`, in the
  context slot as it folds (`nat/context-form`), and in the time the context covers
  (`provers/cx-time-of`, which intersects a slice's time with the time the context it
  slices states).  `assert`, `assert-inert` and `check` read it."
  [kb sentence context]
  (let [timed? (res/meet-order (reasoning/taxonomy kb))
        args   (fn args [f t] (mapcat #(if (and (seq? %) (= f (first %))) (args f %) [%]) (rest t)))
        no-time? (fn [t]
                   (and (seq? t) (symbol? (first t)) (timed? (first t))
                        (let [as (vec (args (first t) t))]
                          (some (fn [i] (some #(datetime/disjoint? (as i) %) (subvec as (inc i))))
                                (range (count as))))))
        covered (when (and (seq? context) (= 'CxTimeFn (first context)))
                  (some no-time? (provers/cx-time-of kb context
                                                     (provers/monad-of kb context))))]
    (when-some [t (or (sx/some-form no-time? sentence)
                      (sx/some-form no-time? (nat/context-form kb context))
                      covered)]
      {:type :not-well-formed :sentence sentence :context context
       :message (str "not well-formed: " (pr-str t) " is the meet of times that share no time,"
                     " and it denotes no time")})))

(defn- present-slice
  "The context the real world's present from the instant `t` on is stored in: the `cx/`
  constant of `(CxTimeFn CxRealWorld (IntervalAfterFn t))`, minted or not."
  [kb t]
  (nat/context-for-check kb (list 'CxTimeFn 'CxRealWorld (list 'IntervalAfterFn t))))

(defn- present-start
  "The instant `t` when the context `k` is `(present-slice kb t)` and minted, else nil."
  [kb k]
  (when (nat-read/reified-context-symbol? k)
    (get (res/unify '(CxTimeFn CxRealWorld (IntervalAfterFn ?t)) (nat/nat-expression kb k) {})
         '?t)))

(defn- no-end?
  "Is the time `x` one with no end, read from `context`: `Forever`, an `IntervalAfterFn`
  application, or a term a believed `(intervalAfterOf t x)` visible from `context` names?"
  [kb x context]
  (or (= 'Forever x)
      (and (seq? x) (= 'IntervalAfterFn (first x)))
      (boolean (seq (res/matches-visible kb (list 'intervalAfterOf '?t x) context)))))

(def ^:private bounding-starts
  "Each functor a fact states an exact start, a date or an upper bound with, and the
  argument positions whose instant it fixes or bounds from above."
  {'instantEqual [1 2] 'includesInstant [2] 'instantBefore [1] 'instantNotAfter [1]
   'instantAfter [2] 'instantNotBefore [2]})

(defn- fixed-starts
  "The instants a fact in `context` states exactly, dates or bounds from above: the
  arguments `bounding-starts` names, over two distinct terms, and the instant of an
  `(includesInstant x w)` whose `x` has an end (`no-end?`)."
  [kb sentence context]
  (when (and (seq? sentence) (= 3 (count sentence)))
    (let [[f a b] sentence]
      (case f
        includesInstant (when-not (no-end? kb a context) [b])
        (when (and (contains? bounding-starts f) (not= a b))
          (mapv #(nth sentence %) (bounding-starts f)))))))

(defn- exposed-start
  "For a `(genlCx sub super)` write, `[sentex present]`, or nil.  The sentex is the
  content-least stored fact in a context at or below `sub` that states exactly, dates or
  bounds from above the start of a present that `super` sees and neither `sub` nor the
  fact's context sees."
  [kb tax sub super]
  (let [starts #(into #{} (keep (partial present-start kb)) (tax/context-up tax %))
        new    (remove (starts sub) (starts super))]
    (when (seq new)
      (let [down (set (tax/context-down tax sub))]
        (nm/min-by-content-key
         (fn [[s _]] (list (:sentence s) (:context s)))
         (for [t     new
               :let  [k (present-slice kb t)]
               [pred ps] bounding-starts
               pos   ps
               h     (reads/as-stored-with-args-in (:index kb) pred {pos t} down)
               :let  [s (p/get-sentex (:records kb) h)]
               :when (and s (some #{t} (fixed-starts kb (:sentence s) (:context s)))
                          (not (tax/sees? tax (:context s) k)))]
           [s k]))))))

(defn check-exact-present
  "Throw `:exact-present` when a write states exactly, dates or bounds from above the
  start `t` of the real world's present, `(CxTimeFn CxRealWorld (IntervalAfterFn t))`, at
  or below the present.  The write is a fact `fixed-starts` names `t` of in a context that
  sees the present, or a `genlCx` edge that places a context holding such a fact under
  it.  Any other functor returns nil unread.  `:fact` names the fact and its context, `:present`
  the slice.  `assert` and `check` read it.  See docs/time.md, \"The real world's
  present\"."
  [kb sentence context]
  (when (seq? sentence)
    (let [[fact present]
          (case (first sentence)
            (instantEqual includesInstant instantBefore instantNotAfter instantAfter instantNotBefore)
            (some (fn [t]
                    (let [k (present-slice kb t)]
                      (when (tax/sees? (reasoning/taxonomy kb) context k)
                        [{:sentence sentence :context context} k])))
                  (fixed-starts kb sentence context))
            genlCx
            (when (and (= 3 (count sentence))
                       (some #(pos? (reads/stored-count-with-functor (:index kb) %))
                             (keys bounding-starts)))
              (when-let [[s k] (exposed-start kb (reasoning/taxonomy kb)
                                              (second sentence) (nth sentence 2))]
                [{:sentence (:sentence s) :context (:context s)} k]))
            nil)]
      (when present
        (throw (ex-info (str "the start of the real world's present " present " is read from"
                             " clock readings, and " (pr-str (:sentence fact)) " in "
                             (:context fact) " states it exactly, dates it or bounds it"
                             " from above: state a clock reading as (instantNotBefore"
                             " <start> <time>)")
                        {:type :exact-present :sentence sentence :context context
                         :present present :fact fact}))))))

;; ---- stratification -----------------------------------------------------
;; The rule-set half of well-formedness: a rule whose `exceptWhen` exception closes
;; a cycle through negation is refused, the way a `genl` cycle is.  The graph itself
;; and the search live in `vaelii.impl.wff`; what lives here is reaching the stored
;; rules, which is the rule index's job — `reads/as-stored-rules-by-consequent-in`
;; answers "what could conclude P?" whatever a rule's direction, so no scan is needed.
;;
;; **Three things can close a cycle**: a *rule* arriving, a *taxonomy edge* arriving
;; underneath stored rules (both kinds of edge fan out over the genl **spec** closure),
;; and a *closed-extent grant* making a stored rule's closed `(not (P …))` NAF.  An
;; exception on `flightless` is reached by a stored `(penguin Opus)` the moment
;; `(genl penguin flightless)` holds, whichever of the two arrived last.  So:
;;
;;   `check-stratified`               a rule is being asserted              -> throw
;;   `check-fact-stratified`          an edge or a grant is being asserted  -> throw
;;   `fact-stratification-violation`  an edge or a grant is being *derived* -> report
;;
;; Only *additions* can close a cycle: `specs` grows monotonically with the edge set,
;; so removing an edge only removes graph edges and a retraction needs no check.

(def ^:private different-negatives
  "The predicates a `different` antecedent depends on negatively: the relations a fact on
  which withdraws it (`negative-predicates`)."
  (into #{'indeterminate_term 'genl} kb/equality-predicates))

(defn- negative-predicates
  "The predicates a rule depends on **negatively**.

  Three things put a predicate here.  An `exceptWhen` exception and an `(unknown S)`
  antecedent arrive already collected as `neg-query-preds` (docs/exceptions.md, docs/naf.md).
  A `different` antecedent is negation as failure over the equality closure
  (docs/equality.md, \"Interactions — Stratification\"), and its negative edge runs to every
  relation that can withdraw it: the three that assert a merge, and the relations that make
  a term an `indeterminate_term` (docs/predall.md).

  Two names carry the indeterminacy half.  `indeterminate_term` is the category, and a
  subkind needs no name because `wff/negation-walk` reaches the readers of every predicate
  in its `genls-global` closure.  `genl` is the second: a rule concluding `genl` mints a
  subkind the taxonomy does not hold yet.  This over-approximation refuses a rule set that
  reads `different` and concludes any `genl`.  The edges run to the concluding relation,
  because nothing concludes `different`.  A rule that only reads `different` closes no cycle
  and is stored; `rules/rechecked?` registers it in the re-check index (docs/predall.md)."
  [antecedent-preds neg-query-preds]
  (concat neg-query-preds
          (when (some #(= 'different %) antecedent-preds)
            (nm/sort-by-content-key identity different-negatives))))

(defn- closure-only-predicates
  "The predicates of `negative-predicates` a rule reads only through a `different`
  antecedent: `different-negatives` less its antecedent predicates and `neg-query-preds`.
  `different` reads the stored merges, the stored `indeterminate_term` memberships and
  the stored `genl` edges, so only a rule whose conclusions are stored withdraws it, and
  `wff/negation-walk` takes no edge into such a predicate from a backward-only rule."
  [antecedent-preds neg-query-preds]
  (when (some #(= 'different %) antecedent-preds)
    (reduce disj different-negatives (concat antecedent-preds neg-query-preds))))

(defn- backward-only?
  "Does only the backward chainer run this rule sentex, so that no conclusion of it is
  stored?"
  [sentex]
  (= #{:backward} (disj (:engines sentex) :one-justification)))

(defn- negative-edge-rules
  "Handles of every **stored** rule a negative edge leaves: the presence check on walking
  at all.  With none, the stored graph has no negative edge and no cycle through negation.

  Two indexes.  The re-check index holds a rule carrying an `exceptWhen`, an `(unknown S)`
  antecedent, an aggregate, a closed-extent negative or a `different` antecedent
  (`rules/rechecked?`).  The antecedent index under `different` (`rules/antecedent-key`) keeps
  the answer right for a rule indexed before the re-check registration existed and not yet
  rebuilt by `reindex`; without the `different` read, a KB whose only negative edge is one
  rule's `different` would skip the walk and store a cycle.  Belief is unread, as in
  `stratification-readers`.  The `different`
  lookup sits behind `reads/stored-rule-key?`, so a KB with no `different` antecedent reads no
  rule posting for it."
  [kb]
  (let [index (:index kb)]
    (cond-> (set (reads/watched-rules index))
      (reads/stored-rule-key? index 'different)
      (into (reads/as-stored-rules-by-antecedent-global index 'different)))))

(defn- rule-graph-node
  "A stored rule as a node of the stratification graph: what it depends on, positively (its
  antecedent predicates) and negatively (the predicates its exceptWhen exceptions and its
  `unknown` antecedents mention, the predicate of a `(not (P …))` a closed-extent grant reads
  as NAF, plus the equality relations when it reads `different`).  The exceptWhen predicates
  come from the rule's believed meta-sentexes (`provers/rule-exceptions`), read through the
  query frames (`rules/watched-predicates`): a cycle runs through what an exception reads,
  and an exception that is an `(unknown S)` is a negative dependency on `S`'s predicate.

  Antecedents are read as dependency predicates, not index keys
  (`rules/dependency-predicates`).  The consequent is `:concludes-any?` for a rule concluding
  `(?p …)` that chains (`rules/consequent-index-pred`).  An inert rule concludes nothing."
  ([kb handle rule-sentex]
   (rule-graph-node kb handle rule-sentex (provers/rule-exceptions kb handle)))
  ([kb handle rule-sentex exceptions]
   (let [antes   (rules/dependency-predicates (sx/sentence-of rule-sentex))
         ;; an `:inert` rule with a variable consequent keeps the canonical variable, and
         ;; concludes nothing
         conseq  (rules/consequent-index-pred rule-sentex)
         tx      (reasoning/taxonomy kb)
         ;; `recheck-predicates` less its `different` half, which `negative-predicates`
         ;; adds back and `closure-only-predicates` keeps apart
         negs    (concat (mapcat rules/watched-predicates exceptions)
                         (rules/naf-predicates rule-sentex)
                         (rules/aggregate-predicates rule-sentex)
                         (rules/closed-extent-recheck-predicates-of
                          tx (sx/sentence-of rule-sentex))
                         (rules/closed-extent-query-predicates
                          tx (mapcat identity exceptions)))]
     {:id               handle
      :label            (str "rule#" handle)
      :content          [(sx/sentence-of rule-sentex) (:context rule-sentex)]
      :consequent-pred  (when (and (seq (:engines rule-sentex)) (symbol? conseq))
                          (when-not (sx/variable? conseq) conseq))
      :concludes-any?   (= p/var-consequent-key conseq)
      :antecedent-preds antes
      :exception-preds  (negative-predicates antes negs)
      :closure-only     (closure-only-predicates antes negs)
      :backward-only?   (backward-only? rule-sentex)})))

(defn- reads-predicate?
  [node g]
  (or (some #(= g %) (:antecedent-preds node))
      (some #(= g %) (:exception-preds node))))

(defn- stored-rule-node
  "The graph node for a stored rule handle — nil if the handle names something that is
  not a rule, which the rule index should never hand back but which a stale posting
  could.  Puts each exceptWhen meta-sentex naming the rule into `believed`, a map, with
  whether it is believed."
  ([kb handle believed]
   (stored-rule-node kb handle believed #(p/get-sentex (:records kb) %)))
  ([kb handle ^java.util.Map believed record-of]
   (when-let [rsx (record-of handle)]
     (when (rules/rule? rsx)
       (let [tms   (reasoning/tms kb)
             metas (provers/stored-exception-metas kb handle)]
         (doseq [m metas] (.put believed (:id m) (jtms/in? tms (:id m))))
         (rule-graph-node kb handle rsx
                          (into [] (comp (filter #(jtms/in? tms (:id %)))
                                         (map #(sx/exception-query-conjuncts (:sentence %))))
                                metas)))))))

(defn- stored-stratification-graph
  "The stored rules' half of `stratification-readers`: `{:readers f :starts s …}`, where
  `f` maps a predicate to the stored rule nodes reading it in content order, and with no
  argument answers every stored rule node, and `s` maps an upward closure to the starts of
  a `genl` edge's walk (`wff/negation-starts`).  Each is memoized: the node per rule
  handle and shared rule shape, readers per predicate, starts per closure. The rest is what
  `stratification-graph-current?` compares: the index and taxonomy it read, the two
  closed-extent mark sets, and `:believed`, each exceptWhen meta-sentex a node read with
  whether it was believed.  It reads every context and the marks unscoped: the graph is a
  property of every rule the KB stores (`stratification-readers`)."
  [kb]
  (let [index    (:index kb)
        tx       (reasoning/taxonomy kb)
        believed (java.util.HashMap.)
        records  (java.util.HashMap.)
        record-of (fn [h]
                    (if (.containsKey records h)
                      (.get records h)
                      (let [r (some-> (p/get-sentex (:records kb) h) (assoc :strength nil))]
                        (.put records h r) r)))
        nodes    (java.util.HashMap.)
        node     (fn [h]
                   (if (.containsKey nodes h)
                     (.get nodes h)
                     (let [n (stored-rule-node kb h believed record-of)] (.put nodes h n) n)))
        ;; content order, since `wff/negation-walk` returns the first cycle it closes, and a
        ;; set of handles iterates in an order the handles decide
        ordered  (fn [handles keep?]
                   (nm/sort-by-content-key :content (filter keep? (keep node (set handles)))))
        by-pred  (java.util.HashMap.)
        every    (delay (ordered (concat (reads/as-stored-rules-in-global index :rule)
                                         (reads/watched-rules index))
                                 some?))
        readers  (fn
                   ([] @every)
                   ([g]
                    (if (.containsKey by-pred g)
                      (.get by-pred g)
                      (let [ante-keys (if (= sx/not-functor g)
                                        (cons g (filter rules/negation-key? (reads/as-stored-rule-keys index)))
                                        [g])
                            found     (ordered (concat (mapcat #(reads/as-stored-rules-by-antecedent-global index %)
                                                               ante-keys)
                                                       (reads/watched-rules-on index g)
                                                       (when (contains? different-negatives g)
                                                         (reads/as-stored-rules-by-antecedent-global index 'different))
                                                       (when (and (symbol? g) (rules/closed-extent-declared? tx g))
                                                         (reads/as-stored-rules-by-antecedent-global index [:not g])))
                                               #(reads-predicate? % g))]
                        (.put by-pred g found)
                        found))))
        starts   (java.util.HashMap.)]
    {:index      index
     :records    (:records kb)
     :record-of  record-of
     :taxonomy   tx
     :closed     (tax/props tx :closed-extent)
     :closed-arg (tax/props tx :closed-extent-arg)
     :believed   believed
     :readers    readers
     :starts     (fn [above]
                   (or (.get starts above)
                       (let [s (wff/negation-starts readers above)] (.put starts above s) s)))}))

(defn- stratification-graph-current?
  "Does the stored graph `g` still answer for `kb`?  A rule or a re-check posting written
  since, or a rule's slots moving, empties the memo it sits in
  (`rules/*stratification-memo*`); what else a node or a reader read is compared here:
  the stores and the taxonomy, the closed-extent mark sets by identity, unscoped as the
  graph reads them, and the belief of each exceptWhen meta-sentex a node read."
  [kb g]
  (let [tx  (reasoning/taxonomy kb)
        tms (reasoning/tms kb)]
    (and (identical? (:index kb) (:index g))
         (identical? (:records kb) (:records g))
         (identical? tx (:taxonomy g))
         (identical? (tax/props tx :closed-extent) (:closed g))
         (identical? (tax/props tx :closed-extent-arg) (:closed-arg g))
         (every? (fn [[h in?]] (= in? (jtms/in? tms h))) (:believed g)))))

(defn- stratification-graph
  "The stored graph `stratification-readers` reads: the one `rules/*stratification-memo*`
  holds while it is current, else a new one, held there when a pass bound it."
  [kb]
  (let [memo rules/*stratification-memo*
        g    (some-> memo deref)]
    (if (and g (stratification-graph-current? kb g))
      g
      (let [g (stored-stratification-graph kb)]
        (when memo (vreset! memo g))
        g))))

(defn rule-shape-reader
  "A rule-shape reader for one read-only call, sharing the write's stratification graph.
  Acquire again after writes: rule-index and rule-slot changes retire that graph. Premise
  strength is nil, not a shape field. Without a bound memo, each read goes to the store."
  [kb]
  (if rules/*stratification-memo*
    (:record-of (stratification-graph kb))
    #(some-> (p/get-sentex (:records kb) %) (assoc :strength nil))))

(defn- stratification-readers
  "Predicate -> the rule nodes reading it, positively or negatively, in content order;
  with no argument, every rule node.  `wff/negation-walk` steps from a rule to the readers
  of each predicate at or above its consequent.

  A reader is found through the rule index: the antecedent postings under the predicate
  (every `[:not f]` key for `not`), the re-check postings under it, and the antecedent
  postings under `different` or `[:not P]` where a `different` antecedent or a closed extent
  makes the predicate negative.  Belief is unread: refusing a stratified rule set is
  annoying and accepting an order-dependent one is a correctness hole.  The two-arity adds `pending`, the rule or
  exception being added, after the stored readers of each predicate it reads, in place of
  any stored node with its id, so a one-rule cycle through an exception is seen.

  Stored nodes and readers are memoized (`stratification-graph`) for one check, or, where
  `rules/*stratification-memo*` is bound, until a rule, a re-check posting, a closed-extent
  mark or an exception's belief moves (docs/exceptions.md, \"The search\").  The
  `closed_extent` mark is read unscoped."
  ([kb] (stratification-readers kb nil))
  ([kb pending]
   (let [readers (:readers (stratification-graph kb))]
     (if-not pending
       readers
       (let [pid  (:id pending)
             with (fn [nodes keep?]
                    (cond-> (filterv #(not= pid (:id %)) nodes)
                      (keep? pending) (conj pending)))]
         (fn
           ([] (with (readers) some?))
           ([g] (with (readers g) #(reads-predicate? % g)))))))))

(defn- joined-rule-node
  "The graph node of the rule stored at the handle `sentence` re-asserts in `context`, as
  the re-assertion leaves it, or nil when no rule is stored there or the re-assertion moves
  no engine.  The stored rule keeps its handle and its stored exceptions, and its engines
  become the union of the two spellings' (`assert-entry/join-engines`), so the node is
  checked whole: `negatives`, the re-assertion's own, join the stored node's."
  [kb sentence inner context negatives]
  (when-let [h (kb/find-sentex-handle kb inner context)]
    (let [stored (p/get-sentex (:records kb) h)
          joined (when (rules/rule? stored)
                   (sx/canonical-engines (into (:engines stored)
                                               (:engines (sx/sentex sentence context)))))]
      (when (and joined (not= joined (:engines stored)))
        (let [node (rule-graph-node kb h (assoc stored :engines joined))
              negs (distinct (concat (:exception-preds node) negatives))]
          (assoc node
                 :label (str "rule#" h " (as re-asserted)")
                 :exception-preds negs
                 :closure-only (reduce disj (set (:closure-only node)) negatives)))))))

(defn check-stratified
  "Throw unless adding this rule leaves the rule set stratified — see
  docs/exceptions.md.  Runs before anything is stored, so a refused rule leaves no
  partial state behind.

  Fast path: with no negative edge on the rule being added and none on any stored rule
  (`negative-edge-rules`), the graph has no negative edge at all and no cycle through
  negation is possible, so the walk is skipped entirely.  That is every rule in an
  ontology that uses no negative dependency — no exception, no `unknown`, no aggregate,
  no closed-extent negative and no `different` — which is most of them."
  [kb sentence inner context]
  (let [[_ _ exception] (sx/peel-rule-wrapper sentence)
        ;; dependency spelling, not the index key: `rule-graph-node` says why
        antes             (rules/dependency-predicates inner)
        ;; negatives: the exception's predicates, the `unknown` antecedents', the
        ;; **aggregate** bodies' *and* the predicate of a `(not (P …))` a closed extent
        ;; reads as NAF, as an antecedent or inside either kind of query.  All four read
        ;; what the KB believes rather than a fact the firing names, so a cycle through any
        ;; of them is unstratified — a rule whose count is over a relation the rule itself
        ;; concludes has no settled answer, and which one it lands on would depend on
        ;; arrival order.
        tx                (reasoning/taxonomy kb)
        neg-queries       (concat (rules/watched-predicates exception)
                                  (rules/naf-predicates-of inner)
                                  (rules/aggregate-predicates-of inner)
                                  (rules/closed-extent-recheck-predicates-of tx inner)
                                  (rules/closed-extent-query-predicates tx exception))
        negatives         (negative-predicates antes neg-queries)]
    ;; The fast path skips the walk when the graph has no negative edge at all — and a
    ;; `different` antecedent counts as one on both sides, so a rule that reads the
    ;; equality closure is walked, and a *stored* one keeps the walk alive for a rule
    ;; arriving above it that carries no negative edge of its own.
    (when (or (seq negatives) (seq (negative-edge-rules kb)))
      (let [conseq  (rules/consequent-predicate inner)
            ;; an inert rule concludes nothing, as its stored node does (`rule-graph-node`)
            open?   (and (sx/variable? conseq) (rules/chains? (sx/sentex sentence context)))
            pending (or (joined-rule-node kb sentence inner context negatives)
                        {:id               ::pending
                         :label            "the rule being asserted"
                         :antecedent-preds antes
                         :exception-preds  negatives
                         :closure-only     (closure-only-predicates antes neg-queries)
                         :backward-only?   (backward-only? (sx/sentex sentence context))
                         :consequent-pred  (when (seq (:engines (sx/sentex sentence context)))
                                             (when-not (sx/variable? conseq) conseq))
                         :concludes-any?   open?})]
        (when-let [cycle (wff/negation-cycle (reasoning/taxonomy kb)
                                             (stratification-readers kb pending)
                                             pending)]
          (throw (ex-info (str "not stratified: " (pr-str inner) " would close a cycle"
                               " through negation: " (wff/cycle-description cycle)
                               " — a rule set is stratified when no predicate reaches"
                               " itself through a negative edge, so break the cycle at"
                               " one of the rules named, or conclude into a predicate"
                               " off that path")
                          {:type :not-stratified :sentence inner :context context
                           :cycle cycle})))))))

(defn check-no-imperative
  "Refuse a `do/` imperative anywhere inside a rule — antecedent, consequent, or
  `exceptWhen` query.

  A rule is evaluated inside the forward-chaining fixpoint, and an imperative there
  would run a number of times that depends on firing order while mutating the KB the
  fixpoint is still computing over.  Order independence and locality are the two
  invariants the TMS is built on (docs/nmtms.md); a side effect inside the fixpoint
  breaks both at once.  So a `do/` form is legal only at the top level of an `assert`,
  where the caller decided when it happens (docs/labeling.md).

  Walks the whole form rather than the three slots, so a nesting cannot smuggle one
  past — the check is about a fixpoint reaching it, not about where it was written."
  [sentence]
  (when-let [bad (sx/some-form sx/do-form? sentence)]
    (throw (ex-info (str "a do/ imperative cannot appear in a rule: " (pr-str bad)
                         " — a rule is evaluated inside the forward-chaining fixpoint,"
                         " where an imperative runs a number of times that depends on"
                         " firing order.  Assert it on its own, at the top level of an"
                         " assert, where the caller decides when it runs")
                    {:type :not-assertible :form bad :sentence sentence}))))

(defn check-no-defeat
  "Refuse a `defeat` literal anywhere `nm/literals` descends: a fact, a `not`, a rule's
  antecedents and consequent, an `exceptWhen` query.  Throws `:derived-only`.

  The engine derives every `(defeat (sentexHandle H))` (docs/nmtms.md): a placed nogood
  stores one for its unique weakest member.  A defeat written as a premise would remove a
  handle from belief whatever its class, and a rule reading one would fire on a read-time
  verdict.  The check reads the sentence alone, so it refuses the same sentence in every
  KB and every arrival order.  Matching and asking `(defeat ?h)` are reads and pass no
  check."
  [sentence]
  (when-let [[_ lit] (first (filter #(= sx/defeat-functor (nm/functor (second %)))
                                    (nm/literals sentence)))]
    (throw (ex-info (str "defeat is derived by the engine and cannot be asserted: "
                         (pr-str lit) " in " (pr-str sentence)
                         " — a placed nogood stores the defeat of its weakest member")
                    {:type :derived-only :form lit :sentence sentence}))))

;; ---- generators: the refusals a rule concluding a rule owes ---------------
;; A generator is a rule and passes everything a rule passes.  What follows is what it
;; owes *as* a generator, and every one of them is asked of each nesting level, since a
;; generated rule may generate one in turn and each level reaches the store as a rule in its
;; own right (docs/generators.md).

(defn- stored-generators
  "Every stored generator, as `[handle sentex]` pairs, from one index lookup.  A generator
  concludes a rule, so `rules/consequent-predicate` files every generator under `implies`
  and nothing else is filed there.

  The list is content-ordered, because `generator-cycle` names one in its refusal message and
  the index cell is a set.  It is read as stored and includes a defeated generator, because a
  cycle is a property of what the KB has written: a refusal that moved with belief would
  accept a program and refuse it after a retraction revives the rule that closes the loop."
  [kb]
  (nm/sort-by-content-key
   (fn [[_ s]] [(sx/sentence-of s) (:context s)])
   (into []
         (comp (keep (fn [h] (when-let [s (p/get-sentex (:records kb) h)] [h s])))
               (filter (fn [[_ s]] (rules/generator-sentex? s))))
         (reads/as-stored-rules-by-consequent-global (:index kb) sx/rule-functor))))

(defn- generated-conclusion-predicate
  "The predicate a generator eventually concludes — the **innermost** rule's, through
  however many levels of generation stand between.  The levels in between conclude rules,
  and nothing reads a sentence under the `implies` key as a fact; what reaches the fact
  store is the innermost conclusion, so that is the predicate a cycle can run through.
  Nil for a variable functor, whose name is local to the one rule."
  [sentence]
  (let [p (rules/consequent-predicate (rules/innermost-rule sentence))]
    (when-not (sx/variable? p) p)))

(defn- generator-read-literals
  "The literals whose arrival makes this generator generate, as written, with the variables
  each typed read restricts: `[literals {variable #{type …}}]`.  The antecedents of every
  level but the innermost: they trigger the rule that was generated, which concludes a
  fact, and a fact is not what makes the rule set grow.  A typed read is a unary literal
  `(T ?v)` of a constant `T` on a level the literals come from."
  [sentence]
  (let [antes (into [] (mapcat :antecedents) (butlast (rules/nesting sentence)))]
    [(filterv #(let [f (nm/functor %)] (and f (not (sx/variable? f)))) antes)
     (reduce (fn [m a]
               (let [[f v & more] (when (sequential? a) a)]
                 (if (and (nil? more) (symbol? f) (not (sx/variable? f)) (sx/variable? v))
                   (update m v (fnil conj #{}) f)
                   m)))
             {} antes)]))

(defn- separated-everywhere?
  "Does every reader deny an instance of the type `a` membership of the type `b`?  True
  for a separation route (`tax/separation-routes`) that CxUniverse reads through
  `:monotonic` supporters alone (`tax/monotonic-route-witness`), and that no stored
  `siblingDisjointException` exempts.  Every context sees CxUniverse, so no reader below
  reads less of the route, and no exception a reader below sees spares the pair."
  [kb a b]
  (let [tax (reasoning/taxonomy kb)]
    (boolean
     (when (and (symbol? a) (symbol? b) (tax/pair-separated? tax a b))
       (let [held (decide/holding-class kb)
             cls  #(when (= :monotonic (held %)) :monotonic)]
         (some #(and (not (tax/route-exempted? tax % nil))
                     (tax/monotonic-route-witness tax % 'CxUniverse cls))
               (tax/separation-routes-held tax a b)))))))

(defn- unsatisfiable-argument?
  "Is `c`, an argument of a generated conclusion, never a value of the read variable `r`?
  True when `c` is an application whose function has a `result` type visible at
  CxUniverse that is `separated-everywhere?` from a type `types` reads of `r`.  An
  application denotes an instance of each result type of its function, at `:monotonic`
  since `result` is forced-monotonic (core.txt).  A reader denies the application each
  type separated from that result everywhere."
  [kb types c r]
  (boolean
   (when (and (sx/variable? r) (seq (types r)) (sequential? c) (symbol? (first c))
              (not (sx/variable? (first c))))
     (some (fn [res] (some #(separated-everywhere? kb res %) (types r)))
           (nat/result-types kb (first c) 'CxUniverse)))))

(defn- predicates-above
  "`[straight swapped]`: the predicates a conclusion of `p` arrives as, through the `genl`
  and swap edges of every context as a forward trigger walks them (`rules/signed-reach`),
  a `swapped` one with arguments 1 and 2 exchanged.  A generator fires at every context."
  [kb p]
  (let [[st sw] (tax/signed-closure (reasoning/taxonomy kb) :up p nil)]
    [(set st) (set sw)]))

(defn- swap-first-two
  "`literal` with its arguments 1 and 2 exchanged, as a swap edge reads it."
  [literal]
  (let [v (vec literal)] (assoc v 1 (v 2) 2 (v 1))))

(defn- forward-steps
  "The `[handle patterns]` steps one forward-rule expansion from the literal pattern `c`
  makes: for each stored forward rule whose antecedent unifies with `c`, at the
  arrangements `c`'s own commuting groups licence, the rule's consequent under the
  bindings.  Every context, as `stored-generators` reads them, since a generator fires at
  every context.  `res/match1-readings` supplies the `genl` fan and the swap edges, as it
  does at the forward trigger.  A rule whose consequent is a rule is a generator, and the
  generator graph (`generator-cycle`) carries that feed, so this walk skips it.  A
  variable antecedent functor is possibly related and not probed."
  [kb c]
  (let [tax   (reasoning/taxonomy kb)
        index (:index kb)
        lit   (sx/read-literal c)
        f     (nm/functor lit)
        comps (rules/commuting-components-of (reasoning/taxonomy kb) c)]
    (when (and (symbol? f) (not (sx/variable? f)))
      (into []
            (comp (mapcat #(reads/as-stored-rules-by-antecedent-global index %))
                  (distinct)
                  (keep (fn [h]
                          (when-let [sx (p/get-sentex (:records kb) h)]
                            (when (and (rules/forward-sentex? sx)
                                       (not (rules/generator-sentex? sx)))
                              (let [bs (into []
                                             (comp (mapcat (fn [ante]
                                                             (let [a (sx/read-literal ante)]
                                                               (when-not (sx/variable? (nm/functor a))
                                                                 (mapcat #(res/match1-readings kb % c)
                                                                         (if comps
                                                                           (sx/arrangements-over a comps)
                                                                           [a]))))))
                                                   (remove nil?)
                                                   (distinct))
                                             (:antecedent sx))]
                                (when (seq bs)
                                  [h (into [] (distinct (map #(res/substitute (:consequent sx) %) bs)))])))))))
            (rules/trigger-keys tax lit index)))))

(defn- forward-reach
  "The literal patterns `concl` reaches through stored forward rules, `concl` included:
  the walk `forward-steps` makes, each stored rule expanded at most once per frontier
  pattern it matches.  A pattern nested deeper than `res/default-max-term-growth` is
  reached but not expanded, so a rule that grows a term ends the walk.  The visited set
  and the bound read content, so the reach is a function of the stored rules rather than
  of their handle order."
  [kb concl]
  (let [bound res/default-max-term-growth]
    (loop [frontier [concl], expanded #{}, out [concl]]
      (if-let [c (peek frontier)]
        (let [frontier (pop frontier)]
          (if (> (long (res/term-depth c)) (long bound))
            (recur frontier expanded out)
            (let [steps (remove (fn [[h _]] (contains? expanded [h c])) (forward-steps kb c))]
              (recur (into frontier (mapcat second steps))
                     (into expanded (map (fn [[h _]] [h c])) steps)
                     (into out (mapcat second steps))))))
        out))))

(defn- feeds?
  "Can the generated conclusion reach one of the read `literals` of a generator whose typed
  reads are `types`?  `reach` is the conclusion and the patterns stored forward rules carry
  it to (`forward-reach`).  A pattern arrives as a read of a predicate it arrives as
  (`predicates-above`) at each arrangement its own commuting groups licence, when no
  argument is `unsatisfiable-argument?` or the lengths differ.  A swapped read meets it
  with arguments 1 and 2 exchanged.  It meets only a binary pattern against a binary read.
  A type read of a predicate the pattern arrives as cuts nothing: the pattern arrives as
  that read."
  [kb reach [literals types]]
  (let [up      (memoize #(predicates-above kb %))
        forms   (memoize (fn [c]
                           (if-let [comps (rules/commuting-components-of (reasoning/taxonomy kb) c)]
                             (sx/arrangements-over c comps)
                             [c])))
        arrives (fn [c l]
                  (let [[st sw] (up (nm/functor c))
                        types'  (update-vals types #(into #{} (remove st) %))
                        ok?     (fn [cc]
                                  (or (not= (count cc) (count l))
                                      (not-any? (fn [[a r]] (unsatisfiable-argument? kb types' a r))
                                                (map vector (rest cc) (rest l)))))
                        g       (nm/functor l)]
                    (or (and (st g) (some ok? (forms c)))
                        (and (sw g) (= 3 (count c) (count l)) (ok? (swap-first-two c))))))]
    (boolean (some (fn [c] (some #(arrives c %) literals)) reach))))

(defn- generated-conclusion
  "The literal a generator eventually concludes (`generated-conclusion-predicate`), as
  written, or nil when it is no sequential literal."
  [sentence]
  (let [c (rules/consequent (rules/innermost-rule sentence))]
    (when (sequential? c) c)))

(defn generator-cycle
  "A description of the cycle adding this generator would close in the rule set, or nil:
  the shortest path of feeds from `inner` over the stored generators back to `inner`, a
  self-feed included.  A generator feeds another when its innermost conclusion `feeds?` a
  literal the other generates from.  The walk is breadth-first, `via` mapping each
  generator reached to the one reaching it, from the arriving generator only, since every
  stored one passed it at its own arrival.  The `genl` and swap edges and a feed's cut
  are read at the arrival, so a later change to them can open a cycle no arrival refuses
  (docs/generators.md)."
  [kb inner context]
  (when (rules/generated-rule (rules/consequent inner))
    (when-let [concl (generated-conclusion-predicate inner)]
      (let [own   (generator-read-literals inner)
            node  (into {::arriving [concl (generated-conclusion inner)]}
                        (map (fn [[h s]]
                               (let [s (sx/sentence-of s)]
                                 [h [(generated-conclusion-predicate s) (generated-conclusion s)
                                     (generator-read-literals s)]])))
                        (stored-generators kb))
            gens  (into [] (comp (map first) (filter #(first (node %)))) (stored-generators kb))
            reach (memoize #(forward-reach kb %))
            fed?  (fn [n lits]
                    (let [[_ cl] (node n)]
                      (and (some? cl) (feeds? kb (reach cl) lits))))
            path  (loop [frontier [::arriving] via {::arriving nil}]
                    (if-let [hit (first (filter #(fed? % own) frontier))]
                      (reverse (take-while some? (iterate via hit)))
                      (let [steps (for [n frontier, h gens
                                        :when (and (not (contains? via h))
                                                   (fed? n (nth (node h) 2)))]
                                    [h n])
                            via'  (reduce (fn [m [h n]] (if (contains? m h) m (assoc m h n)))
                                          via steps)]
                        (when (seq steps)
                          (recur (into [] (comp (map first) (distinct)) steps) via')))))]
        (when path
          (str "the rule it generates concludes " concl
               (apply str (for [[from h] (partition 2 1 path)]
                            (str "; the generator at handle " h " reads " (first (node from))
                                 " and generates a rule concluding " (first (node h)))))
               "; this generator reads " (first (node (last path)))
               (when context (str " (asserting into " context ")"))))))))

(defn check-generator!
  "The three refusals that are a **generator**'s alone: a rule whose consequent is a rule
  (docs/generators.md).  Everything else it satisfies as a rule, through `check-rule!`,
  which both storage entry points call, so a generated rule owes what an authored one owes.

  - **Forward-only.**  A `set/backwardRule` generator is refused at every level, since no
    backward goal's answer is a rule; a wrapper around a middle level would otherwise be
    minted and refused one firing later, in the ledger.  `:inert` stays legal.
  - **No `exceptWhen` on a generated rule.**  An exception is a meta-sentex the assert path
    stores (`assert-exceptWhen-meta!`) and a firing does not, so the guard would be dropped.
    An `exceptWhen` on the outermost rule is legal.
  - **No generator cycle.**  A generator on a path of feeds back to itself is refused
    outright, as stratification refuses a cycle through negation."
  [kb sentence context]
  (let [inner  (rules/inner-rule sentence)
        levels (rules/nesting sentence)
        ;; `peel-rule-wrapper` reports the wrapper it found, and a bare rule has none —
        ;; the record's default is what nil means here, as it does at the constructor.
        ;; Every sentence this runs on is a generator, and a bare generator defaults to
        ;; :forward at the constructor (a backward generator is meaningless), so nil is
        ;; :forward here.  A level's own wrapper rides the consequent of the level above
        ;; it, which is where a generated rule's direction is written.
        dirs   (cons (or (first (sx/peel-rule-wrapper sentence)) :forward)
                     (map #(or (first (sx/peel-rule-wrapper (:consequent %))) :forward)
                          levels))]
    (doseq [[i level dir] (map vector (range) levels dirs)
            :when         (:generated level)]
      (when (seq (nth (sx/peel-rule-wrapper (:consequent level)) 2))
        (throw (ex-info (str "the rule a generator generates cannot carry an exceptWhen:"
                             " an exception is stored as a meta-sentex against the rule's"
                             " handle, and a firing has no way to split one off, so it"
                             " would be dropped in silence.  Put the condition in the"
                             " generated rule's antecedents as an (unknown …), or put the"
                             " exceptWhen on the outermost rule to say when not to"
                             " generate")
                        {:type :not-well-formed :sentence sentence :context context
                         :nesting-level (inc i)})))
      (when-not (contains? #{:forward :both :inert :forward-only} dir)
        (throw (ex-info (str "a rule generator is forward-only: its conclusion is a rule,"
                             " and no backward goal asks for one.  Drop the"
                             " set/backwardRule wrapper — the wrapper on the innermost"
                             " rule is what sets that rule's direction")
                        {:type :not-indexable :direction dir :sentence sentence
                         :nesting-level (inc i)}))))
    (when-let [cyc (generator-cycle kb inner context)]
      (throw (ex-info (str "a rule generator cannot close a cycle of generators: " cyc
                           " — each round of that loop generates the rules the next round"
                           " reads, so nothing bounds the rule set.  Assert one of those"
                           " rules directly instead of generating it")
                      {:type :not-stratified :sentence sentence :context context
                       :cycle cyc})))))

(defn check-rule-shape
  "The refusals of `check-rule!` that read nothing from the KB, in its order: a `do/`
  imperative anywhere in the rule, an `or` no expansion removes, a consequent variable no
  antecedent binds, an open NAF literal, and a variable antecedent functor on a rule that
  is not `:inert` (an inert rule runs in neither engine, so the index owes it nothing).
  `check-rule!` runs this first, and a dump import runs it over each rule frame, which
  may not read the KB: a declaration or rule the frame depends on may arrive later in
  the stream (docs/naming.md)."
  [sentence]
  (let [inner       (rules/inner-rule sentence)
        [direction] (sx/peel-rule-wrapper sentence)]
    ;; on the sentence **as written**, not on `inner`: `inner-rule` peels the
    ;; `exceptWhen` wrapper and takes the exception query with it, so guarding the
    ;; inner rule let an imperative through in the one rule slot that is re-evaluated
    ;; most often
    (check-no-imperative sentence)
    (check-no-defeat sentence)
    ;; An `or` the polycanonicalization can expand away is gone by the time `assert` or
    ;; the mint reaches here, since both store the *expansion*.  What is left is the rule
    ;; that could not be expanded: one over `rules/max-alternatives`, or one whose `or`
    ;; sits where nothing expands it.  The assert entry point refuses it at the shape
    ;; guard, before the split; the mint and the import have only this list.
    (rules/check-disjunction! sentence)
    (rules/check-range-restricted (rules/antecedents inner) (rules/consequent inner))
    ;; The NAF-literal checks — closure, quantifier locality, the reduction slot, a
    ;; quantified or empty conjunction.  The sentex constructor runs these too; here
    ;; they run before anything is built, so `core/check`, which constructs no sentex,
    ;; predicts them.
    (sx/check-naf-closed (rules/antecedents inner) (rules/consequent inner) nil)
    (when-not (= :inert direction)
      (rules/check-indexable-functors inner))))

(defn check-rule!
  "Every pre-storage check a rule must pass, as a step that writes nothing.

  Both storage entry points read this list: `core/assert` for an authored rule and a
  generator firing for a derived one (docs/generators.md), so neither drifts.  `assert` also
  runs it over all the conjuncts of a polycanonicalized rule before storing any of them,
  because `(implies A (and C1 C2))` is split into one rule per conjunct and a refusal on C2
  must not leave C1 stored.

  `check-variable-constraints!` refuses only under `*refuse-clashes?*` (`try-assert`);
  `assert` stores a rule it convicts and holds it inert (`hold-rule-conviction!`).  A
  generator owes three more checks (`check-generator!`), run last so the unbound-variable
  complaint comes first."
  [kb sentence context]
  (let [inner (rules/inner-rule sentence)]
    (check-rule-shape sentence)
    (nm/check! (:naming kb) inner context)
    ;; the argument constraints the rule's own variables carry, checked against each
    ;; other, refused under `try-assert` alone; `assert` stores the rule and holds it
    ;; inert.  After naming because it reads declarations off the functors naming just
    ;; passed.
    (check-variable-constraints! kb inner context)
    ;; the rule-set check, before anything is stored: an `exceptWhen` is negation as
    ;; failure, and a cycle through it would make the settled state depend on
    ;; arrival order (docs/exceptions.md)
    (check-stratified kb sentence inner context)
    (when (rules/generator? sentence)
      (check-generator! kb sentence context))))

(defn rule-violation
  "`check-rule!` as a **value** in the form the derivation path files — a
  `{:violation :detail}` map, or nil when the rule stands.

  The mint's form of the same list, and the reason it is a value is the reason every
  check on that path is: a firing runs inside the fixpoint, an exception escaping it
  would leave belief half-computed, and which rule happened to fire first would decide
  what the KB ends up believing.  So a mint that cannot stand is dropped and recorded
  (`violations/report`), never thrown.

  Read through the throwing form rather than restating it, so the two cannot drift —
  the same trick `core/check` plays to predict `assert`."
  [kb sentence context]
  ;; a mint the `:arg-variable` arm convicts is stored and held inert, also when a
  ;; `try-assert`'s write fires it
  (try (binding [*refuse-clashes?* false] (check-rule! kb sentence context)) nil
       (catch clojure.lang.ExceptionInfo e
         ;; `:sentence` and `:context` are dropped because the caller re-attaches its
         ;; own — the mint's, which is the rule that was actually refused — and a
         ;; stale copy under the same key would shadow it.  They come off in a step of
         ;; their own, and the type keyword last: the refusal-vocabulary scan reads
         ;; the token *following* a type keyword as a refusal type, so listing them in
         ;; one `dissoc` files whichever argument happened to sit there as caller-visible
         ;; vocabulary (`type_contract_test`).
         (let [d      (ex-data e)
               detail (dissoc d :sentence :context)]
           {:violation (get d :type :not-well-formed)
            :detail    (assoc (dissoc detail :type) :message (.getMessage e))}))))

(defn check-exceptWhen-stratified
  "Throw unless adding the exceptWhen exception with conjuncts `exc` to the stored rule
  `rule-handle` leaves the rule set stratified.

  The exception is a new negative edge from the rule to the predicates it reads
  (`rules/watched-predicates`, and the predicate of a `(not (P …))` a closed extent reads
  as NAF, `rules/closed-extent-query-predicates`), so it can close a cycle through
  negation exactly as a whole rule can (`check-stratified`).  The pending node is the
  rule's stored graph node augmented with the new negative edges;
  `stratification-readers` swaps it in for the stored rule so the walk sees the edge.
  Runs before the meta-sentex is stored, so a refused exception leaves nothing behind."
  [kb rule-handle exc context]
  (when-let [rsx (p/get-sentex (:records kb) rule-handle)]
    (let [new-exc-preds (distinct (concat (rules/watched-predicates exc)
                                          (rules/closed-extent-query-predicates
                                           (reasoning/taxonomy kb) exc)))
          base          (rule-graph-node kb rule-handle rsx)
          pending       (assoc base
                               :label           (str "rule#" rule-handle " (with the new exception)")
                               :exception-preds (concat (:exception-preds base)
                                                        (negative-predicates (:antecedent-preds base)
                                                                             new-exc-preds))
                               :closure-only    (reduce disj (:closure-only base) new-exc-preds))]
      (when (seq (:exception-preds pending))
        (when-let [cycle (wff/negation-cycle (reasoning/taxonomy kb)
                                             (stratification-readers kb pending)
                                             pending)]
          (throw (ex-info (str "not stratified: the exception on rule#" rule-handle
                               " reads " (pr-str (vec new-exc-preds)) " and would close a"
                               " cycle through negation: " (wff/cycle-description cycle)
                               " — a rule set is stratified when no predicate reaches"
                               " itself through a negative edge, so guard the rule with"
                               " an antecedent instead, or write the exception over a"
                               " predicate off that path")
                          {:type :not-stratified :rule rule-handle :context context
                           :exception-preds (vec new-exc-preds) :cycle cycle})))))))

(def ^:private closed-extent-grant-arities
  "The functors that grant a closed extent on their first argument's predicate, each with
  the length of its sentence: the whole-predicate grant, the per-argument grant, and the
  per-argument grant's binary spellings, which CxUniverse's forward rules turn into the
  ternary.  A binary spelling is checked as the ternary is, so it is refused or dropped
  before the forward rule derives the ternary."
  '{closed_extent_predicate 2
    closedExtentForArg      4
    closedExtentForArg1     3
    closedExtentForArg2     3
    closedExtentForArg3     3
    closedExtentForArg4     3
    closedExtentForArg5     3})

(defn cycle-closing-fact?
  "Is `sentence` a `genl` edge, a `reflexive` mark or a closed-extent grant: a fact whose
  storing can close a cycle through negation (`fact-negation-cycle`)?"
  [sentence]
  (and (sequential? sentence)
       (let [f (nm/functor sentence)]
         (or (and (= 'genl f) (= 3 (count sentence)))
             (and (= 'reflexive f) (= 2 (count sentence)))
             (= (get closed-extent-grant-arities f) (count sentence))))))

(defn grant-closable-predicates
  "The predicates a closed-extent grant would make a stored rule read as negation as failure
  (`provers/closed-extent-rules`): each a closed `(not (P …))` antecedent names, and each a
  rule watched under `not` re-checks.  Read as stored."
  [kb]
  (let [idx (:index kb)]
    (into (into (sorted-set-by nm/compare-form)
                (keep #(when (and (vector? %) (= :not (first %))) (second %)))
                (reads/as-stored-rule-keys idx))
          (comp (mapcat #(provers/negated-recheck-bodies kb %)) (map first))
          (reads/watched-rules-on idx 'not))))

(defn cycle-possible?
  "Can storing a `genl` edge or a grant close a cycle through negation among the stored
  rules: does a stored rule carry a negative edge (`negative-edge-rules`) or a predicate
  a grant would close (`grant-closable-predicates`)?"
  [kb]
  (boolean (or (seq (negative-edge-rules kb)) (seq (grant-closable-predicates kb)))))

(defn cycle-closing-rules
  "Handles of every **stored** rule concluding a `genl` edge, a `reflexive` mark, a
  closed-extent grant or a sentence whose functor is a variable: the rules a firing of which
  `fact-stratification-violation` can drop.  Empty where no cycle is possible
  (`cycle-possible?`).  Reads every context, as `stored-stratification-graph` does: the
  stratification check reads the stored rule set.  `chain/rerecord-refusals!` re-fires them
  at `recover`, so their drops re-record."
  [kb]
  (if-not (cycle-possible? kb)
    []
    (let [index (:index kb)]
      (into [] (comp (mapcat #(reads/as-stored-rules-by-consequent-global index %)) (distinct))
            (list* p/var-consequent-key 'genl 'reflexive (sort (keys closed-extent-grant-arities)))))))

(defn- cycle-members
  "The handles the cycle `cycle` (a `wff/negation-cycle` path) rests on, read over `tax`.
  These are each stored rule on it, each `exceptWhen` meta-sentex naming one, every
  supporter of the `genl` edges of one path per climb, and every closed-extent grant on a
  predicate one of its negative edges reads.  A climb with no `genl` path reads through
  `reflexive` marks (`wff/merge-reached`), unscoped, and adds the marks' supporters, their
  `genl` paths' and the path's from its conclusion up to an equality relation.  The cycle
  holds while each of these is stored and believed, so only a removal or a belief move of
  one can open it."
  [kb tax cycle]
  (let [{:keys [rules climbs negatives]} (meta cycle)
        rhs (filterv integer? rules)]
    (-> (set rhs)
        (into (comp (mapcat #(provers/stored-exception-metas kb %)) (map :id)) rhs)
        (into (comp (mapcat (fn [[c g]] (tax/genl-path-edges tax c g)))
                    (mapcat (fn [[a b]] (keys (tax/supporters tax [:genl a b]))))
                    (filter integer?))
              climbs)
        (into (comp (mapcat (fn [[c g]]
                              (when (empty? (tax/genl-path-edges tax c g))
                                (for [r (nm/sort-by-content-key identity (tax/props tax :reflexive))
                                      :when (contains? (tax/genls-global tax r) g)]
                                  [r g]))))
                    (mapcat (fn [[r g]]
                              (concat (tax/prop-supporters tax :reflexive r)
                                      (mapcat (fn [[a b]] (keys (tax/supporters tax [:genl a b])))
                                              (tax/genl-path-edges tax r g)))))
                    (filter integer?))
              climbs)
        (into (comp (mapcat (fn [[c g]]
                              (when (empty? (tax/genl-path-edges tax c g))
                                (some #(tax/genl-path-edges tax c %)
                                      (nm/sort-by-content-key identity rewrite/equality-relations)))))
                    (mapcat (fn [[a b]] (keys (tax/supporters tax [:genl a b]))))
                    (filter integer?))
              climbs)
        (into (comp (mapcat (fn [g] (concat (tax/prop-supporters tax :closed-extent g)
                                            (tax/prop-supporters tax :closed-extent-arg g))))
                    (filter integer?))
              negatives))))

(defn- concludes-merge?
  "Does a stored rule in any context conclude `(?p …)`, an equality relation or a spec of
  one?  Read unscoped, as the stratification graph reads every rule the KB stores."
  [kb]
  (let [index (:index kb)
        tax   (reasoning/taxonomy kb)]
    (boolean (some #(seq (reads/as-stored-rules-by-consequent-global index %))
                   (cons p/var-consequent-key
                         (mapcat #(tax/specs-global tax %)
                                 (nm/sort-by-content-key identity rewrite/equality-relations)))))))

(defn- reflexive-negation-cycle
  "The cycle through negation that storing the mark `(reflexive r)` would close among the
  **stored** rules, with `:members` in its metadata, or nil.  The mark makes every rule
  storing a merge reach the readers of `r` and of every predicate above it
  (`wff/merge-reached`), read unscoped.  The walk is skipped for a mark `r` already carries, and where no
  rule has a negative edge or concludes a merge (`concludes-merge?`).  It runs over a
  detached copy of the taxonomy holding the mark (`wff/reflexive-negation-cycle`)."
  [kb sentence]
  (when (and (= 'reflexive (nm/functor sentence)) (= 2 (count sentence)) (symbol? (second sentence)))
    (let [r   (second sentence)
          tax (reasoning/taxonomy kb)]
      (when-not (or (tax/has-prop? tax :reflexive r) (empty? (negative-edge-rules kb))
                    (not (concludes-merge? kb)))
        (let [probe (tax/detached-copy tax)
              graph (stratification-graph kb)]
          (tax/mark-prop probe :reflexive r ::probe)
          (when-let [cycle (wff/reflexive-negation-cycle probe (:readers graph) (:starts graph) r)]
            (vary-meta cycle assoc :members (cycle-members kb probe cycle))))))))

(defn- edge-negation-cycle
  "The cycle through negation that adding this `genl` sentence would create among the
  **stored** rules, with `:members` (`cycle-members`) in its metadata, or nil.  Nil for
  anything else: a `genlCx` edge moves no edge of the graph.

  `wff/genl-negation-cycle` walks once, from the rules the edge's added graph edges point to,
  over a detached copy of the taxonomy, so a refused edge leaves the cached closures
  untouched.  The walk is skipped where `b` is in `a`'s unscoped closure, where no stored
  rule has a negative edge, and where none concludes `(?p …)`, `a`, a spec of `a` or a merge
  over a `reflexive` mark at or below `a` (docs/exceptions.md, \"A taxonomy edge closes a
  cycle too\")."
  [kb sentence]
  (when (= 'genl (nm/functor sentence))
    (let [[_ a b]    sentence
          tax        (reasoning/taxonomy kb)
          index      (:index kb)
          concludes? #(seq (reads/as-stored-rules-by-consequent-global index %))
          below?     (fn []
                       (or (concludes? p/var-consequent-key)
                           (concludes? a)
                           (if-some [specs (tax/specs-global-within
                                            tax a (reads/stored-rule-count-global index))]
                             (boolean (some concludes? (disj specs a)))
                             true)
                           (and (wff/reflexive-at-or-below? tax a) (concludes-merge? kb))))]
      (when-not (or (tax/genl?-global tax a b) (empty? (negative-edge-rules kb)) (not (below?)))
        (let [probe (tax/detached-copy tax)
              graph (stratification-graph kb)]
          (tax/add-genl probe a b ::probe)
          (when-let [cycle (wff/genl-negation-cycle probe (:readers graph) (:starts graph) a b)]
            (vary-meta cycle assoc :members (cycle-members kb probe cycle))))))))

(defn- fact-negation-cycle
  "`{:cycle :rule :message :members}` for the cycle through negation that storing the fact
  `sentence` would close among the stored rules, or nil.  A `genl` edge is walked by
  `edge-negation-cycle`, a `reflexive` mark by `reflexive-negation-cycle`.  A grant `closed-extent-grant-arities` names is walked from each
  stored rule it governs (`provers/closed-extent-rules`) in content order, and `:rule` is
  the handle of the first rule whose walk closes a cycle, so two such rules give one
  answer.  `:members` is `cycle-members`'.  Nil for any other sentence (docs/naf.md,
  \"Stratification, from both arrival orders\")."
  [kb sentence]
  (let [found (if-let [c (edge-negation-cycle kb sentence)]
                [c nil (str "the edge fans each rule's negative dependencies over the specs"
                            " below it, so break the cycle at one of the rules named, or"
                            " place the edge under a type off that path")]
                (if-let [c (reflexive-negation-cycle kb sentence)]
                  [c nil (str "the mark lets a stored merge answer the predicate and the"
                              " predicates above it, so break the cycle at one of the rules"
                              " named, or leave the predicate unmarked")]
                  (when (and (sequential? sentence)
                             (= (get closed-extent-grant-arities (nm/functor sentence))
                                (count sentence)))
                    (let [pred (second sentence)]
                      (->> (provers/closed-extent-rules kb pred)
                           (keep (fn [rh] (some->> (p/get-sentex (:records kb) rh) (vector rh))))
                           (nm/sort-by-content-key (fn [[_ rsx]] [(sx/sentence-of rsx) (:context rsx)]))
                           (keep (fn [[rh rsx]]
                                   (let [base    (rule-graph-node kb rh rsx)
                                         pending (assoc base
                                                        :label (str "rule#" rh " (under the closed extent)")
                                                        :exception-preds
                                                        (concat (:exception-preds base)
                                                                (negative-predicates
                                                                 (:antecedent-preds base) [pred]))
                                                        :closure-only (disj (:closure-only base) pred))]
                                     (when-let [c (wff/negation-cycle (reasoning/taxonomy kb)
                                                                      (stratification-readers kb pending)
                                                                      pending)]
                                       [c rh (str "the grant reads every closed (not …) antecedent"
                                                  " on that path as negation as failure, so leave"
                                                  " the predicate open, or break the cycle at one"
                                                  " of the rules named")]))))
                           first)))))]
    (when-let [[cycle rule remedy] found]
      {:cycle   cycle
       :rule    rule
       :members (or (:members (meta cycle)) (cycle-members kb (reasoning/taxonomy kb) cycle))
       :message (str "not stratified: " (pr-str sentence) " would close a cycle through"
                     " negation: " (wff/cycle-description cycle) " — " remedy)})))

(defn check-fact-stratified
  "Throw `:not-stratified` when storing the fact `sentence` would close a cycle through
  negation among the stored rules (`fact-negation-cycle`): a `genl` edge or a closed-extent
  grant.  `:rule` names the governed rule a grant's walk closed at.  The assert entry point
  runs it before the sentex is created and the taxonomy touched, so a refusal leaves
  nothing behind.  The refusal keeps stored state stratified, and `check-stratified` relies
  on that state to look only for cycles through the rule being added."
  [kb sentence context]
  (when-let [{:keys [cycle rule message]} (fact-negation-cycle kb sentence)]
    (throw (ex-info message {:type :not-stratified :sentence sentence :context context
                             :rule rule :cycle cycle}))))

;; (`wff-violation` — structural well-formedness as a value, for derived content —
;; lives in `vaelii.impl.special` now: the per-functor wff dispatch is a column of
;; the special-predicate table, which sits a layer above this namespace.)

(defn fact-stratification-violation
  "`check-fact-stratified` as a value, for an edge or a grant the engine derives: nil when
  storing `sentence` closes no cycle, else a violation map in `constraint-violation`'s
  shape, with `:members`, the handles the cycle rests on (`cycle-members`).  The
  derivation path (`chain/fact-violation`, `special/inadmissible`, `special/store-restatement`)
  drops such a conclusion and records it as a refusal the members' moves re-decide, so no
  edge reaches the taxonomy and no grant marks its predicate.  It does not throw, since an
  exception escaping a firing would leave the fixpoint half-run."
  [kb sentence]
  (when-let [{:keys [cycle message members]} (fact-negation-cycle kb sentence)]
    {:violation :not-stratified
     :detail    {:cycle cycle :message message}
     :members   members}))

;; Negation is *not* a hard check.  `(not S)` and `S` co-existing is a soft,
;; prioritized contradiction resolved at settle time (`vaelii.impl.settle`):
;; the weaker-class belief is defeated, a default/default tie is a represented
;; dilemma, and an irreducible `:monotonic` clash is reported, never thrown.

;; ---- derived state (docs/caches.md, "The derived-state register") ----------------

(caches/register-derived
 {:id :K8 :label "Storable classes" :kind :cache :keyed-by :value :reads [] :retired-by {}
  :holds-content? false
  :computed :read :imaged? false :var #'storable-class-cache
  :value (fn [_] storable-class-cache)
  :note "class to whether a value of it can be stored; content-keyed, bounded by the classes seen"})
