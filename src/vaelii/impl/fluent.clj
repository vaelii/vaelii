;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.fluent
  "The fluent-lane audits: `functional_at_instant`, a moment where two fluent values of
  one subject hold, and the membership fluent, a moment where one subject holds two types
  a declaration separates, each read on demand.  `vaelii.core` delegates to it.  See
  docs/time.md, \"Functionality at an instant\" and \"Membership fluents\", and
  docs/namespaces.md, \"The layering\"."
  (:require [vaelii.impl.budget :as budget]
            [vaelii.impl.inference :as inference]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.quasiquote :as quasiquote]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.violations :as violations]))

(def ^:private holds-at-depth
  "The `:max-depth` of one `(holdsAt fluent instant)` read.  The event-calculus tests
  answer at depth 3."
  4)

(defn- holds-at?
  "Is `(holdsAt fluent instant)` provable in `ctx` within `holds-at-depth`?  The node
  engine expands the rule and the registry answers each leaf, as in `vaelii.core/query?`.
  The answer follows belief."
  [kb fluent instant ctx]
  (boolean
   (seq (inference/solutions
         kb
         [(quasiquote/prepare-goal-for-read kb (list 'holdsAt fluent instant) ctx)]
         ctx
         {:max-depth    holds-at-depth
          :max-results  1
          :leaf-solver  provers/solve-goal
          :est-override (provers/registry-est-override kb ctx)}))))

(defn- candidate-moments
  "Every moment the fluent audits ask `holdsAt` at in `context`: the `time_point` members
  `ask` answers there, the later moment of each `instantBefore` pair it answers there, and
  the moment of each `happens` fact."
  [kb context]
  (into #{}
        (concat (map #(get % '?t) (quasiquote/ask-prepared kb '(time_point ?t) context))
                (map #(get % '?b) (quasiquote/ask-prepared kb '(instantBefore ?a ?b) context))
                (map #(get % '?t) (quasiquote/ask-prepared kb '(happens ?e ?t) context)))))

(defn- fluent-facts
  "The fluent terms of the `initiates` and `initially` facts believed in `context`, as
  stored.  Each pull spends one work unit under a running meter."
  [kb context]
  (budget/checked-seq
   (concat (map (fn [[_ b]] (get b '?fluent))
                (res/matches-visible kb '(initiates ?e ?fluent ?t) context))
           (map (fn [[_ b]] (get b '?fluent))
                (res/matches-visible kb '(initially ?fluent) context)))))

(defn- fluent-fillers
  "Every `[subject value fluent]` a binary fluent function `f` carries in the `initiates`
  and `initially` facts believed in `context`.  A reified fluent's `(f subject value)` is
  read from its `nat-expression`; any other shape is skipped.  `fluent` is the term as
  stored, the form `holdsAt` is asked of."
  [kb f context]
  (let [from (fn [fl] (let [expr (if (nat-read/reified-nat-symbol? fl) (nat/nat-expression kb fl) fl)]
                        (when (and (seq? expr) (= f (first expr)) (= 3 (count expr)))
                          [(second expr) (nth expr 2) fl])))]
    (into #{}
          (comp (map from) (remove nil?))
          (fluent-facts kb context))))

(defn functional-at-instant-violations
  "The per-instant clashes of one `(functional_at_instant f)` declaration in `context`, as a
  set of maps `{:function f :subject s :instant t :values #{v …} :kind k}` — one per
  moment `t` at which more than one distinct value of `f` holds for one subject `s`.  `:kind`
  is `:merge` when every clashing value is a symbol (the pair `functional` would merge) and
  `:contradiction` otherwise (two numbers or strings `functional` refuses outright).  The
  candidate moments are the `time_point` members, the later moment of each `instantBefore`
  pair and the moment of each `happens` fact `ask` answers in `context` (docs/time.md,
  \"Functionality at an instant\").  `holdsAt` is asked of each filler at each.  The read
  follows belief and is scoped to `context`."
  [kb f context]
  (let [fillers  (fluent-fillers kb f context)
        subjects (into #{} (map first) fillers)
        moments  (candidate-moments kb context)]
    (into #{}
          (for [t moments
                s subjects
                :let [vals (into #{}
                                 (comp (filter (fn [[cs _ _]] (= s cs)))
                                       (filter (fn [[_ _ fl]] (holds-at? kb fl t context)))
                                       (map second))
                                 fillers)]
                :when (> (count vals) 1)]
            {:function f :subject s :instant t :values vals
             :kind (if (every? symbol? vals) :merge :contradiction)}))))

(defn all-functional-at-instant-violations
  "Every `(functional_at_instant f)` declaration visible in `context`, audited, as
  `{f #{violation …} …}`; a declaration that clashes nowhere is omitted."
  [kb context]
  (into {}
        (for [b     (quasiquote/ask-prepared kb '(functional_at_instant ?f) context)
              :let  [f  (get b '?f)
                     vs (functional-at-instant-violations kb f context)]
              :when (seq vs)]
          [f vs])))

(defn- binary-fluent-fillers
  "Every `[function subject value fluent]` a binary fluent application `(f subject value)`
  carries in the `initiates` and `initially` facts believed in `context`.  `fluent` is the
  term as stored, the form `holdsAt` is asked of.  An application whose expression is not
  a three-element list headed by a symbol is skipped."
  [kb context]
  (let [from (fn [fl]
               (let [expr (if (nat-read/reified-nat-symbol? fl) (nat/nat-expression kb fl) fl)]
                 (when (and (seq? expr) (= 3 (count expr)) (symbol? (first expr)))
                   [(first expr) (second expr) (nth expr 2) fl])))]
    (into []
          (comp (map from) (remove nil?))
          (fluent-facts kb context))))

(defn membership-fluent-functions
  "The binary fluent functions with a filler `(f subject value)` believed in `context`, in
  content order.  Every binary fluent function with a filler is a candidate; only the
  separation test decides which pairs of values are reported."
  [kb context]
  (nm/sort-by-content-key identity (distinct (map first (binary-fluent-fillers kb context)))))

(defn- separation-kind
  "The kind of separation `context` reads between the values `a` and `b`: `:disjoint` for a
  separation `tax/disjoint?` reads (`disjoint`, `disjoint_metatype`, `sibling_disjoint`, a
  `partition` or `separating` cover), else `:diachronic` for a `diachronicallyDisjoint`
  declaration, else nil.  Two values that are not distinct symbols are separated by
  nothing."
  [tax a b context]
  (when (and (symbol? a) (symbol? b) (not= a b))
    (cond
      (tax/disjoint? tax a b context) :disjoint
      (when-let [f (tax/diachronic-test tax a context)] (f b)) :diachronic)))

(defn- clash-pairs
  "Every unordered pair of the distinct values `vs`, in content order, that `context` reads
  a separation between, as `[a b kind]` triples."
  [tax vs context]
  (let [vs (vec (nm/sort-by-content-key identity (distinct vs)))]
    (for [i (range (count vs))
          j (range (inc i) (count vs))
          :let [a (nth vs i) b (nth vs j)]
          :let [_ (budget/spend!) k (separation-kind tax a b context)]
          :when k]
      [a b k])))

(defn- file-violation!
  "File the `:membership-fluent` ledger entry of the violation `v` at `context`, unless an
  equal entry already stands in the ledger or the bound sink."
  [kb context {:keys [function subject instant types kind]}]
  (violations/report-without-run-once
   kb
   {:violation :membership-fluent
    :context context
    :sentence nil
    :detail {:function function
             :subject subject
             :instant instant
             :types types
             :kind kind
             :message (str "membership fluent clash: " (nm/print-key subject)
                           " holds " (nm/print-key types) " at once at "
                           (nm/print-key instant) " (" (name kind) ")")}}))

(defn- membership-fluent-violations*
  "`membership-fluent-violations` for one function `f`, with the candidate `moments` a
  delay shared across the functions of one sweep."
  [kb f context moments]
  (let [fillers (fluent-fillers kb f context)]
    (if (empty? fillers)
      #{}
      (let [tax (reasoning/taxonomy kb)
            vs  (into #{}
                      (for [[s entries] (group-by first fillers)
                            t @moments
                            :let [held (into []
                                             (comp (filter (fn [[_ _ fl]]
                                                             (budget/spend!)
                                                             (holds-at? kb fl t context)))
                                                   (map second))
                                             entries)]
                            [a b k] (clash-pairs tax held context)]
                        {:function f :subject s :instant t
                         :types #{a b} :kind k}))]
        (doseq [v (nm/sort-by-content-key identity vs)]
          (file-violation! kb context v))
        vs))))

(defn membership-fluent-violations
  "The moments in `context` at which one subject holds two types a declaration separates,
  carried as membership fluents `(f subject type)`, as a set of maps
  `{:function f :subject s :instant t :types #{a b} :kind k}`.  `:kind` is `:disjoint`
  when a `disjoint`, `disjoint_metatype`, `sibling_disjoint`, `partition` or `separating`
  declaration `context` reads separates the two types, and `:diachronic` when only a
  `diachronicallyDisjoint` one does.  The subjects, types and fluent terms are the fillers
  `initiates` and `initially` state in `context`; the moments are `candidate-moments`.
  Each violation is filed in the `violations` ledger under `:membership-fluent` unless an
  equal entry stands there.  See docs/time.md, \"Membership fluents\"."
  [kb f context]
  (membership-fluent-violations* kb f context (delay (candidate-moments kb context))))

(defn membership-fluent-audit
  "Every binary fluent function with a filler `(f subject value)` believed in `context`,
  in content order, as `[f #{violation …}]` pairs: `membership-fluent-violations` for
  each function, with the candidate moments read once for the sweep."
  [kb context]
  (let [moments (delay (candidate-moments kb context))]
    (map (fn [f] [f (membership-fluent-violations* kb f context moments)])
         (membership-fluent-functions kb context))))

(defn all-membership-fluent-violations
  "Every binary fluent function with a filler believed in `context`, audited as
  `membership-fluent-violations` audits one, as `{f #{violation …} …}`; a function that
  clashes nowhere is omitted, so an empty map is a clean sweep."
  [kb context]
  (into {}
        (keep (fn [[f vs]] (when (seq vs) [f vs])))
        (membership-fluent-audit kb context)))
