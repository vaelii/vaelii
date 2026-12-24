;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.kv
  "`KvIndexStore` is the `IndexStore` written over the `p/KvBackend` substrate.  This
  namespace holds every index family's key shapes (`index-families` is the registry), the
  one batch that posts a sentex to all of them, and the reads.  The ops of a batch fold
  through `apply-op`.  See docs/indexing.md."
  (:require [clojure.set :as set]
            [taoensso.trove :as trove]
            [vaelii.impl.datetime :as dt]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.profile :as prof]
            [vaelii.impl.protocols :as p
             :refer [kv-batch kv-clear! kv-count kv-entries kv-get
                     kv-intersect kv-load kv-member? kv-members unknown-op!]]
            [vaelii.impl.sentex :as sx]))

(def index-layout-version
  "This number names the key shapes this build's index is written in (docs/indexing.md §7).
  Bump it whenever
  a key shape changes (a new family, a renamed tag, a different arity, a different value type
  at an existing key), when the set of sentences a family files changes, or when the test
  that files a body under one of two families changes."
  29)

(defn apply-op
  "Apply one `kv-batch` write op to map `m`, returning `[m' reply]`.  Only
  `:increment`/`:decrement` reply meaningfully (the post-op counter value); the rest reply nil.
  `:remove-from-set` drops the key when the set empties, so an absent key and an empty set are
  indistinguishable.  `:decrement` floors at zero, per the `KvBackend` contract.  An
  unrecognized op goes to `unknown-op!`."
  [m [op k a]]
  (case op
    :put  [(assoc m k a) nil]
    :delete  [(dissoc m k) nil]
    :increment (let [v (inc (long (get m k 0)))] [(assoc m k v) v])
    :decrement (let [v (max 0 (dec (long (get m k 0))))] [(assoc m k v) v])
    :add-to-set [(update m k (fnil conj #{}) a) nil]
    :remove-from-set (let [s (disj (get m k) a)]
                       [(if (empty? s) (dissoc m k) (assoc m k s)) nil])
    (unknown-op! op)))

;; ---- the family registry -------------------------------------------------

(def index-families
  "The registry holds one row per index family, keyed by its tag (the first element of every
  key the index writes).  docs/indexing.md, \"The index-family registry\", states each field's
  values and what it decides."
  (let [ctrie (fn [source m] (merge {:shape :count-trie :leaf :handles :context-last? true
                                     :children? true :canon? false :source source} m))
        name-set (fn [source m] (merge {:shape :set :leaf :names :context-last? false
                                        :children? false :canon? false :source source} m))
        scan  (fn [& writes] {:class :scan-recoverable :class-evidence {:writes (vec writes)}})
        sole  (fn [& readers] {:class :sole-witness :class-evidence {:readers (vec readers)}})
        term-oracle {:class :access-path
                     :class-evidence {:oracle '[vaelii.arg-root-retrieval-test/the-families-agree-with-the-term-index]
                                      :via [:term-index]}}
        membership (scan "decide.membership's placement of a term's memberships, on a fact, a cover or an edge move")
        arity      (scan "decide.arity's arity rows, on a binding fact and the first sync after recover")
        opposed    (scan "chain/place-negations! and chain/place-nogoods!, on a fact and a genlCx edge")
        opposed-by-functor {:class :access-path
                            :class-evidence {:oracle '[vaelii.index-test/the-opposed-bodies-by-functor-follow-the-opposed-bodies]
                                             :via [:opposed-bodies]}}
        calendar   (scan "context-nat/reconcile-link's calendar side, on a fact giving a point-order link")
        applications {:class :access-path
                      :class-evidence {:oracle '[vaelii.index-test/the-application-argument-family-agrees-with-the-term-index]
                                       :via [:term-index]}}
        rules      (sole "chain/fire-rules-for" "resolution/concluding-rule-handles" "the solve's program")
        mints      (sole "special's mint withdrawal and its genlCx edge routes")
        supporters (sole "the taxonomy's supporter reads" "reindex")]
    {:trie (merge {:shape :trie :leaf :handles :context-last? true :children? true
                   :canon? false :source :sentex}
                  (sole "plan's count-at and children" "kb's leaf-at, the assert dedup" "lookup"))
     :context-root (merge (name-set :sentex {:leaf :handles :context-last? true})
                          (scan "special/entail-under-context-edge and the other genlCx edge arms"))
     :predicate-extent (ctrie :sentex term-oracle)
     :argument-root (ctrie :sentex {:canon? true :class :access-path
                                    :class-evidence {:oracle '[vaelii.arg-root-retrieval-test/a-sample-of-the-arg-root-oracle-runs-at-default
                                                               vaelii.matches-hierarchical-test/a-sample-of-the-hierarchical-oracle-runs-at-default]
                                                     :via [:trie]}})
     :argument-slot (name-set :sentex (assoc term-oracle :canon? true))
     :unary-slot (name-set :sentex (assoc term-oracle :canon? true))
     :unary-multi (name-set :sentex membership)
     :unary-kept (name-set :sentex (assoc membership :root :unary-kept-types))
     :unary-kept-types (name-set :sentex membership)
     :unary-denied (name-set :sentex (assoc membership :root :unary-denied-types))
     :unary-denied-types (name-set :sentex membership)
     :shape-tuple (ctrie :sentex (assoc arity :root :shape-lengths))
     :shape-lengths (name-set :sentex arity)
     :calendar (ctrie :sentex (assoc calendar :root :calendar-buckets))
     :calendar-buckets (name-set :sentex calendar)
     :nat-argument (ctrie :sentex {:canon? true :class :access-path
                                   :class-evidence {:oracle '[vaelii.index-test/the-nat-argument-family-agrees-with-the-term-index]
                                                    :via [:term-index]}})
     :application-argument (ctrie :sentex (assoc applications :root :application-symbols))
     :application-symbols (name-set :sentex applications)
     :self-tuple (ctrie :sentex (scan "decide.tuple's irreflexivity candidates, on a fact"))
     :opposed (ctrie :sentex (assoc opposed :root :opposed-bodies))
     :opposed-bodies (name-set :sentex opposed)
     :opposed-in (merge (name-set :sentex {:leaf :handles :context-last? true}) opposed)
     :opposed-functor (name-set :sentex opposed-by-functor)
     :opposed-between (name-set :sentex opposed-by-functor)
     :arity-binding (ctrie :sentex (assoc arity :root :arity-binding-kinds))
     :arity-binding-kinds (name-set :sentex (assoc arity :root :arity-bound))
     :arity-bound (name-set :sentex arity)
     :rule-extent (ctrie :sentex rules)
     :rule-antecedent (ctrie :rule (assoc rules :root :rule-antecedent-keys))
     :rule-antecedent-keys (name-set :rule rules)
     :rule-consequent (ctrie :rule rules)
     :rule-consequent-head (ctrie :rule {:class :access-path
                                         :class-evidence {:oracle '[vaelii.index-test/the-consequent-head-family-agrees-with-the-consequent-family]
                                                          :via [:rule-consequent]}})
     :exception-index (name-set :rule (merge {:leaf :handles}
                                             (sole "except's exceptWhen re-check on a fact or an edge")))
     :exception-keys (name-set :rule (sole "special/retire-rule-recheck-keys!, at a rule's departure"))
     :tax-support (ctrie :taxonomy supporters)
     :tax-installs (name-set :taxonomy supporters)
     :tax-named (ctrie :sentex {:class :access-path
                                :class-evidence {:oracle '[vaelii.index-test/the-named-supporter-family-agrees-with-the-naming-trie]
                                                 :via [:trie :tax-installs]}})
     :mint (ctrie :justification (assoc mints :root :mint-terms))
     :mint-terms (name-set :justification mints)
     :mint-in (ctrie :justification mints)
     :term-index (name-set :sentex (merge {:leaf :handles :canon? true :root :term-names}
                                          (scan "special/trigger-entailments" "special/migrate-handle-metas"
                                                "except/conflicts-naming" "settle's partners"
                                                "chain/placed-justifications-within")))
     :term-names (name-set :sentex (scan))
     :mint-rules (name-set :sentex {:class :access-path
                                    :class-evidence {:oracle '[vaelii.index-test/the-mint-rule-family-agrees-with-the-trie]
                                                     :via [:trie]}})}))

(def ^:private handle-tags
  (into {} (keep (fn [[tag {:keys [shape leaf]}]]
                   (when (= :handles leaf)
                     [tag (if (#{:trie :count-trie} shape) :leaf :all)])))
        index-families))

(defn handle-key?
  "Does `k` name a handle set (int postings), by `index-families`' `:leaf`: one of a set
  family's keys, or a trie or count trie's `[tag :handles …]` key?  A child set, a counter
  and a name set do not.  `dense-kv` stores the sets it names as postings, and a
  fork's index half names the base handles posted at them (`vaelii.impl.overlay.kv`)."
  [k]
  (and (vector? k)
       (case (handle-tags (nth k 0 nil))
         :leaf (= :handles (nth k 1 nil))
         :all  true
         false)))

(defn- root-of
  "The tag of family `tag`'s root set (`index-families`)."
  [tag]
  (:root (index-families tag)))

;; ---- logical keys -------------------------------------------------------
;; docs/indexing.md's key table lists every shape.

(defn- count-key [prefix] [:trie :count prefix])
(defn- set-key   [prefix] [:trie :children prefix])
(defn- leaf-key  [prefix] [:trie :handles prefix])

(defn- ctx-key  [c]     [:context-root c])

;; ---- the count tries that end in the context -----------------------------
;; A node is three keys under the family's tag: its count, its children (the contexts) and
;; per child the leaf.  docs/indexing.md's key table lists each family's node.

(defn- node-count-key [tag node]     [tag :count node])
(defn- node-ctxs-key  [tag node]     [tag :children node])
(defn- node-leaf-key  [tag node ctx] [tag :handles (conj node ctx)])
(def ^:private opposed-bodies-key [(root-of :opposed)])
(defn- opposed-in-key [ctx] [:opposed-in ctx])

(defn- opposed-functor-key
  "The name set the opposed body `b` is filed in by its functor `f`, or nil when `f` is not
  a symbol.  It is `[:opposed-between f]` when `b` is `nm/between-predicates?` with every
  minted argument read as a predicate, a superset over any belief; else `[:opposed-functor
  f]`."
  [b]
  (let [f (first b)]
    (when (symbol? f)
      [(if (nm/between-predicates? b any?) :opposed-between :opposed-functor) f])))

;; ---- the argument family's keys ------------------------------------------
;; A term reaching a key here is `sx/canon`'d: `arg-slots` canonicalizes on the way in and
;; the argument reads on the way out (docs/storage.md, "The index is written once").

(defn- arg-ctxs-key  [node] (node-ctxs-key :argument-root node))
(defn- arg-leaf-key  [node ctx] (node-leaf-key :argument-root node ctx))

(defn- slot-key
  "Returns the slot predicate set's key, which holds the predicates present at `(pos, term)`."
  [pos term]
  [:argument-slot pos term])

(defn- unary-slot-key
  "Returns the unary predicate set's key, which holds a superset of the predicates `term` is
  the lone argument of (docs/indexing.md, \"The unary predicate set\")."
  [term]
  [:unary-slot term])

(defn term-key [term]  [:term-index (sx/canon term)])
(def ^:private term-names-key [(root-of :term-index)])

(def ^:private unary-multi-key [:unary-multi])

(defn- unary-kept-key [pred] [:unary-kept pred])
(def ^:private unary-kept-types-key [(root-of :unary-kept)])

(defn- unary-denied-key [pred] [:unary-denied pred])
(def ^:private unary-denied-types-key [(root-of :unary-denied)])

(def ^:private shape-lengths-tag (root-of :shape-tuple))
(defn- shape-lengths-key [f]   [shape-lengths-tag f])

(def ^:private calendar-buckets-tag (root-of :calendar))
(defn- calendar-buckets-key [f] [calendar-buckets-tag f])

(def ^:private application-symbols-tag (root-of :application-argument))
(defn- application-symbols-key [f pos] [application-symbols-tag [f pos]])

(def ^:private arity-binding-kinds-tag (root-of :arity-binding))
(defn- arity-binding-kinds-key [pred] [arity-binding-kinds-tag pred])
(def ^:private arity-bound-key [(root-of arity-binding-kinds-tag)])

(defn arg-slots
  "`[[pred pos term] ...]` - the argument-root nodes a fact enters, each term canonical.
  Empty for a rule and for a non-fact, matching `root-keys`."
  [sentex]
  (let [b (sx/body sentex)]
    (if (and (sequential? b) (seq b) (symbol? (first b)))
      (let [pred (first b)]
        (into [] (keep-indexed (fn [i a]
                                 (when (sx/indexable-term? a) [pred (inc i) (sx/canon a)])))
              (rest b)))
      [])))

(defn- nat-argument-nodes
  "`[[f pos term] ...]` - the `:nat-argument` nodes a positive `(natFormula K (f a1 …))` map
  enters, one per argument `arg-slots` keys; empty for any other sentex."
  [sentex]
  (let [s (:sentence sentex)]
    (if (and (nil? (:antecedent sentex)) (seq? s) (= 3 (count s)) (= 'natFormula (first s)))
      (arg-slots {:sentence (nth s 2)})
      [])))

(def ^:private no-attitude (constantly false))

(defn- application-argument-nodes
  "`#{[f pos t] ...}` - the `:application-argument` nodes a fact enters: one per symbol `t`
  at a 1-based `pos` of each application of a symbol `f` the fact uses
  (`nm/used-applications`), an attitude's payload included."
  [sentence]
  (let [apps (nm/used-applications no-attitude sentence)]
    (if (empty? apps)
      apps
      (persistent!
       (reduce (fn [acc a]
                 (loop [acc acc, i 1, ts (next a)]
                   (if ts
                     (recur (if (symbol? (first ts)) (conj! acc [(first a) i (first ts)]) acc) (inc i) (next ts))
                     acc)))
               (transient #{}) apps)))))

(defn- self-tuple?
  "Is `sentex` a ground positive binary tuple `(p a a)` with a plain symbol functor?"
  [sentex]
  (let [s (:sentence sentex)]
    (boolean (and (nil? (:antecedent sentex)) (seq? s) (= 3 (count s))
                  (let [[f a b] s]
                    (and (symbol? f) (not= 'not f) (not (sx/variable? f)) (= a b)
                         (sx/ground-term? s)))))))

(defn- fact-nodes
  "`[[tag node] ...]` - the count-trie nodes a sentex enters.  A fact enters its predicate
  extent, the argument-root node of each indexable top-level argument and its
  `application-argument-nodes`.  A ground positive binary self tuple enters its `:self-tuple`
  node, a positive fact its `:shape-tuple` node and a length binding its `:arity-binding`
  node.  A fact naming a time enters the `:calendar` node `[f frame y m]` of each point, and a
  `natFormula` map its `nat-argument-nodes`.  A negative fact enters its positive body's
  nodes.  A rule enters the rule extent's `[:rule]` node, and its `[:solve]` / `[:lazy]` /
  `[:one-justification]` node when that member is among its `:engines`.  Empty otherwise."
  [sentex]
  (if (some? (:antecedent sentex))
    (cond-> [[:rule-extent [:rule]]]
      (contains? (:engines sentex) :solve) (conj [:rule-extent [:solve]])
      (contains? (:engines sentex) :lazy)  (conj [:rule-extent [:lazy]])
      (contains? (:engines sentex) :one-justification) (conj [:rule-extent [:one-justification]]))
    (let [b (sx/body sentex)]
      (if (and (sequential? b) (seq b) (symbol? (first b)))
        (let [ab (sx/fact-arity-binding sentex)
              sh (sx/fact-shape sentex)]
          (-> (into [[:predicate-extent [(first b)]]]
                    (map (fn [node] [:argument-root node]))
                    (arg-slots sentex))
              (cond->
               (self-tuple? sentex) (conj [:self-tuple [(first b)]])
               sh                   (conj [:shape-tuple sh])
               ab                   (conj [:arity-binding ab]))
              (into (map (fn [[frame y m]] [:calendar [(first b) frame y m]])) (dt/month-buckets b))
              (into (map (fn [node] [:nat-argument node])) (nat-argument-nodes sentex))
              (as-> v (let [an (application-argument-nodes (:sentence sentex))]
                        (if (empty? an) v (into v (map (fn [node] [:application-argument node])) an))))))
        []))))

(defn root-keys
  "The handle postings a sentex enters outside the trie and the term index: its context
  root always, plus the leaf under each of its `fact-nodes` in its context."
  [sentex]
  (let [c (:context sentex)]
    (into [(ctx-key c)] (map (fn [[tag node]] (node-leaf-key tag node c))) (fact-nodes sentex))))

(defn sentex-terms
  "Returns the distinct terms the term index posts a sentex under: `sx/index-terms` plus
  its context."
  [sentex]
  (conj (sx/index-terms sentex) (:context sentex)))

;; ---- the term-name set -------------------------------------------------

(defn term-names-retires
  "The write ops retiring the names in `terms` that `handle` is the last mention of —
  read BEFORE their postings are removed, so a name dies exactly when its posting is
  `#{handle}`."
  [backend terms handle]
  (into [] (comp (filter symbol?)
                 (filter (fn [t]
                           (let [k (term-key t)]
                             (and (= 1 (long (kv-count backend k)))
                                  (contains? (kv-members backend k) handle)))))
                 (map (fn [t] [:remove-from-set term-names-key t])))
        terms))

;; ---- the count tries' nodes, and the slot predicate set -------------------
;; A retraction reads the leaf and the children before the batch, so the pre-write state
;; decides whether the leaf and the node empty (docs/indexing.md §2).

(defn- unary-slot
  "`[pred term]` when `sentex` is a unary fact about an indexable term, else nil - the
  one entry it owes the unary predicate set, derived from the same positive body `arg-slots`
  reads so a negation is listed under the type it denies exactly as its argument root
  is."
  [sentex]
  (let [b (sx/body sentex)]
    (when (and (sequential? b) (= 2 (count b)) (symbol? (first b))
               (sx/indexable-term? (nth b 1)))
      [(first b) (sx/canon (nth b 1))])))

(defn- node-add
  "Write ops entering context `c` under the `tag` trie's `node`: the context joins the
  node's children and the count goes up.  They follow the leaf add in the batch, so a
  backend that answers a node's count from its leaves (`dense-roots`) replies with the
  count after the add."
  [tag node c]
  [[:add-to-set (node-ctxs-key tag node) c] [:increment (node-count-key tag node)]])

(defn- node-retire
  "`{:tag :node :dies? :ops}` - whether taking `handle` out of the `tag` trie's `node` in
  context `c` empties the node, and the write ops that keep its count and children right.
  Read BEFORE the leaf removal: the leaf empties when it is exactly `#{handle}`, and the
  node empties when that leaf is its only child."
  [backend tag node c handle]
  (let [leaf  (node-leaf-key tag node c)
        lone? (and (= 1 (long (kv-count backend leaf)))
                   (kv-member? backend leaf handle))
        dies? (and lone? (= 1 (long (kv-count backend (node-ctxs-key tag node)))))]
    {:tag   tag
     :node  node
     :dies? dies?
     :ops   (cond-> [(if dies?
                       [:delete (node-count-key tag node)]
                       [:decrement (node-count-key tag node)])]
              lone? (conj [:remove-from-set (node-ctxs-key tag node) c]))}))

(defn- node-retires
  "`node-retire` for each of `sentex`'s `fact-nodes`."
  [backend sentex handle]
  (let [c (:context sentex)]
    (mapv (fn [[tag node]] (node-retire backend tag node c handle)) (fact-nodes sentex))))

(defn- kept-adds
  "Write ops entering term `t` under `unary-kept-key` for each predicate of `preds`, and
  each predicate whose set it is the first term of in `unary-kept-types-key`, read before
  the write."
  [backend t preds]
  (into [] (mapcat (fn [pred]
                     (cond-> [[:add-to-set (unary-kept-key pred) t]]
                       (zero? (long (kv-count backend (unary-kept-key pred))))
                       (conj [:add-to-set unary-kept-types-key pred]))))
        preds))

(defn- kept-retires
  "Write ops taking term `t` out of `unary-kept-key` for each predicate of `preds`, and
  each predicate whose set it is the last term of out of `unary-kept-types-key`, read
  before the write."
  [backend t preds]
  (into [] (mapcat (fn [pred]
                     (let [k (unary-kept-key pred)]
                       (cond-> [[:remove-from-set k t]]
                         (and (== 1 (long (kv-count backend k))) (kv-member? backend k t))
                         (conj [:remove-from-set unary-kept-types-key pred])))))
        preds))

(defn slot-adds
  "Conj onto the transient `ops` the write ops entering a sentex's predicates in their slots,
  one per `[:argument-root [pred pos term]]` of `fnodes` (`fact-nodes`) whose node holds no
  context yet.  Read before the postings are written, so a predicate is entered by the fact
  that creates its node.  Returns `ops`.  Every unary fact writes its unary predicate set
  entry with no read, and the `[:unary-multi]` and `[:unary-kept …]` entries read that set
  twice (docs/indexing.md, \"The unary predicate set\")."
  [ops backend sentex fnodes]
  (let [ops (reduce (fn [ops [tag node]]
                      (if (and (identical? :argument-root tag)
                               (zero? (long (kv-count backend (arg-ctxs-key node)))))
                        (let [[pred pos t] node] (conj! ops [:add-to-set (slot-key pos t) pred]))
                        ops))
                    ops fnodes)]
    (if-let [[pred t] (unary-slot sentex)]
      (let [k (unary-slot-key t)
            n (long (kv-count backend k))
            ops (conj! ops [:add-to-set k pred])]
        (if (and (pos? n) (not (kv-member? backend k pred)))
          (as-> ops ops
            (reduce conj! ops (kept-adds backend t (cond-> [pred] (== 1 n) (into (kv-members backend k)))))
            (cond-> ops (== 1 n) (conj! [:add-to-set unary-multi-key t])))
          ops))
      ops)))

(defn- slot-retires
  "Write ops retiring the predicates whose argument-root node `retires` (from
  `node-retires`) says empties.  Only a unary fact retires a unary predicate set entry,
  with its position-1 slot, and the `[:unary-multi]` and `[:unary-kept …]` entries it
  leaves (docs/indexing.md, \"The unary predicate set\")."
  [backend sentex retires]
  (let [unary (unary-slot sentex)]
    (into [] (comp (filter #(and (:dies? %) (= :argument-root (:tag %))))
                   (mapcat (fn [{[pred pos t] :node}]
                             (let [k     (unary-slot-key t)
                                   n     (when (and unary (= 1 pos)) (long (kv-count backend k)))
                                   kept? (and n (< 1 (long n)) (kv-member? backend k pred))]
                               (cond-> [[:remove-from-set (slot-key pos t) pred]]
                                 n     (conj [:remove-from-set k pred])
                                 kept? (into (kept-retires backend t (if (== 2 (long n))
                                                                       (kv-members backend k)
                                                                       [pred])))
                                 (and kept? (== 2 (long n)))
                                 (conj [:remove-from-set unary-multi-key t]))))))
          retires)))

(defn- ->count
  "Reads a trie counter reply as a long: nil is 0, a number is itself, and any other reply
  (a backend replying in bytes) is parsed from its string."
  [reply]
  (cond
    (nil? reply)    0
    ;; both in-memory backends reply a boxed Long; a `str` round trip would allocate on
    ;; every ground token of every `find-sentex-handle` and planner `prefix-estimate` step
    (number? reply) (long reply)
    :else           (Long/parseLong (str reply))))

(defn- shape-adds
  "Conj onto the transient `ops` the write op entering `sentex`'s length in its functor's
  lengths.  No read."
  [ops sentex]
  (if-let [[f n] (sx/fact-shape sentex)]
    (conj! ops [:add-to-set (shape-lengths-key f) n])
    ops))

(def ^:private root-levels
  "The count tries whose root level a write enters with no read, as `(fn [op node])` → the
  write op `[op key member]`: `:calendar`'s `[frame y m]` under `f`, `:application-argument`'s
  `t` under `[f pos]`."
  {:calendar             (fn [op [f frame y m]] [op (calendar-buckets-key f) [frame y m]])
   :application-argument (fn [op [f pos t]] [op (application-symbols-key f pos) t])})

(defn- root-level-adds
  "Conj onto the transient `ops` the write ops entering each node of `fnodes` (`fact-nodes`)
  whose family `root-levels` names in its root level.  No read."
  [ops fnodes]
  (reduce (fn [ops [tag node]]
            (if-let [entry (root-levels tag)]
              (conj! ops (entry :add-to-set node))
              ops))
          ops fnodes))

(defn- binding-adds
  "Write ops entering a length binding's `[kind value]` in its predicate's kinds where
  its node holds no handle yet, and the predicate in `arity-bound-key` with its first
  kind, read before the write."
  [backend sentex]
  (when-let [[p kind v :as node] (sx/fact-arity-binding sentex)]
    (when (zero? (->count (kv-get backend (node-count-key :arity-binding node))))
      (let [k (arity-binding-kinds-key p)]
        (cond-> [[:add-to-set k [kind v]]]
          (zero? (long (kv-count backend k))) (conj [:add-to-set arity-bound-key p]))))))

(defn- binding-retires
  "Write ops taking a length binding's `[kind value]` out of its predicate's kinds with
  the node `retires` (from `node-retires`) says empties, and the predicate out of
  `arity-bound-key` with its last kind, read before the write."
  [backend retires]
  (when-let [{[p kind v] :node} (first (filter #(and (:dies? %) (= :arity-binding (:tag %))) retires))]
    (let [k (arity-binding-kinds-key p)]
      (cond-> [[:remove-from-set k [kind v]]]
        (== 1 (long (kv-count backend k))) (conj [:remove-from-set arity-bound-key p])))))

(defn- root-level-retires
  "Write ops taking each node `retires` (from `node-retires`) says empties, of a family
  `root-levels` names, out of its root level."
  [retires]
  (for [{:keys [tag dies? node]} retires
        :let  [entry (root-levels tag)]
        :when (and dies? entry)]
    (entry :remove-from-set node)))

(defn- shape-retires
  "Write ops taking a length out of its functor's lengths with the `:shape-tuple` node
  `retires` (from `node-retires`) says empties."
  [retires]
  (when-let [{[f n] :node} (first (filter #(and (:dies? %) (= :shape-tuple (:tag %))) retires))]
    [[:remove-from-set (shape-lengths-key f) n]]))

;; ---- the bodies stored in both polarities -----------------------------------
;; docs/indexing.md, "The bodies stored in both polarities", describes the family.  A
;; positive prefix `(sx/key-stream B)` also counts a longer sentence extending it, so the
;; positive side is read as the leaves one level below it.

(defn- opposed-side
  "`[B denial?]` for a fact whose body `B` is a compound, else nil."
  [sentex]
  (when (nil? (:antecedent sentex))
    (let [s (:sentence sentex)]
      (when (seq? s)
        (let [neg? (sx/negation? s)
              b    (if neg? (second s) s)]
          (when (and (seq? b) (seq b)) [b neg?]))))))

(defn- member-adds
  "Write ops entering `handle`, stated in `c`, as a member of the opposed body `b`."
  [b c handle]
  (into [[:add-to-set (node-leaf-key :opposed [b] c) handle]
         [:add-to-set (opposed-in-key c) handle]]
        (node-add :opposed [b] c)))

(defn- opposed-adds
  "Write ops the fact `sentex`, stored under `handle`, owes the opposed family, read
  before the write.  A positive fact reads one trie count, the `[:false B]` count, and
  nothing more when it is 0."
  [backend trie sentex handle]
  (when-let [[b neg?] (opposed-side sentex)]
    (let [c      (:context sentex)
          denied (long ((:count trie) [:false b]))
          join   (fn [others]
                   (into (cond-> [[:add-to-set opposed-bodies-key b]]
                           (opposed-functor-key b) (conj [:add-to-set (opposed-functor-key b) b]))
                         (mapcat (fn [[c' hs]] (mapcat #(member-adds b c' %) hs)))
                         (cons [c [handle]] others)))]
      (cond
        (pos? denied) (cond (kv-member? backend opposed-bodies-key b) (member-adds b c handle)
                            ;; a body with denials that is not opposed stores no
                            ;; positive, so this fact is its first
                            (not neg?) (join ((:leaves trie) [:false b])))
        neg?          (let [pre (vec (sx/key-stream b))]
                        (when (pos? (long ((:count trie) pre)))
                          (when-let [pos (seq ((:leaves trie) pre))]
                            (join pos))))))))

(defn- opposed-retires
  "Write ops taking the fact `sentex`, stored under `handle`, out of the opposed family,
  read before the write: its own postings, or every member's when it is the last record
  of its polarity.  One membership read for a body that is not opposed."
  [backend trie sentex handle]
  (when-let [[b neg?] (opposed-side sentex)]
    (when (kv-member? backend opposed-bodies-key b)
      (let [c      (:context sentex)
            denied (long ((:count trie) [:false b]))
            all    (->count (kv-get backend (node-count-key :opposed [b])))]
        (if (== 1 (if neg? denied (- all denied)))
          (-> (cond-> [[:remove-from-set opposed-bodies-key b] [:delete (node-count-key :opposed [b])]]
                (opposed-functor-key b) (conj [:remove-from-set (opposed-functor-key b) b]))
              (into (mapcat (fn [c']
                              (into [[:remove-from-set (node-ctxs-key :opposed [b]) c']]
                                    (mapcat (fn [h] [[:remove-from-set (node-leaf-key :opposed [b] c') h]
                                                     [:remove-from-set (opposed-in-key c') h]]))
                                    (kv-members backend (node-leaf-key :opposed [b] c')))))
                    (kv-members backend (node-ctxs-key :opposed [b]))))
          (into [[:remove-from-set (node-leaf-key :opposed [b] c) handle]
                 [:remove-from-set (opposed-in-key c) handle]]
                (:ops (node-retire backend :opposed [b] c handle))))))))

(defn- denial-slot
  "`[pred term body]` when `sentex` is a denial `(not (pred term))` of a unary fact about
  an indexable term (`unary-slot`), `body` its `(pred term)`, else nil."
  [sentex]
  (let [s (:sentence sentex)]
    (when (and (nil? (:antecedent sentex)) (sx/negation? s))
      (when-let [[pred t] (unary-slot sentex)] [pred t (second s)]))))

(defn- denied-adds
  "Write ops entering the fact `sentex`'s term under `unary-denied-key` when it is the
  first stored denial `(not (pred term))`, read off the trie's `[:false body]` count
  before the write, and the predicate in `unary-denied-types-key` when the term is the
  first it lists."
  [backend trie sentex]
  (when-let [[pred t b] (denial-slot sentex)]
    (when (zero? (long ((:count trie) [:false b])))
      (let [k (unary-denied-key pred)]
        (cond-> [[:add-to-set k t]]
          (zero? (long (kv-count backend k))) (conj [:add-to-set unary-denied-types-key pred]))))))

(defn- denied-retires
  "Write ops taking the fact `sentex`'s term out of `unary-denied-key` when it is the last
  stored denial `(not (pred term))`, read before the write, and the predicate out of
  `unary-denied-types-key` with the last term it lists."
  [backend trie sentex]
  (when-let [[pred t b] (denial-slot sentex)]
    (when (== 1 (long ((:count trie) [:false b])))
      (let [k (unary-denied-key pred)]
        (cond-> [[:remove-from-set k t]]
          (and (== 1 (long (kv-count backend k))) (kv-member? backend k t))
          (conj [:remove-from-set unary-denied-types-key pred]))))))

(defn key-relation
  "The taxonomy relation key `k` (`[:genl a b]`, `[:genlCx a b]`, a flat-cache key)
  belongs to: `:genl`, `:genlCx`, or `:flat` for every flat-cache key."
  [k]
  (let [r (nth k 0)] (if (or (= :genl r) (= :genlCx r)) r :flat)))

(defn- named-supporter
  "`[functor target]` when `sentex` is a positive `(functor (sentexHandle target))` fact
  with `functor` `except` or `defeat`, else nil: the facts the `:tax-named` family files."
  [sentex]
  (let [s (:sentence sentex)]
    (when (and (nil? (:antecedent sentex)) (seq? s) (= 2 (count s))
               (or (= sx/except-functor (first s)) (= sx/defeat-functor (first s))))
      (when-let [h (sx/handle-id (second s))] [(first s) h]))))

(defn- named-relations
  "The relations (`key-relation`) of the taxonomy keys `h` installs, read off
  `[:tax-installs h]`."
  [backend h]
  (into #{} (map key-relation) (kv-members backend [:tax-installs h])))

(defn- named-adds
  "Write ops entering the fact `sentex`, stored under `handle`, under `[rel f]` in the
  `:tax-named` family for each relation its target supports, read before the write."
  [backend sentex handle]
  (when-let [[f h] (named-supporter sentex)]
    (let [c (:context sentex)]
      (into [] (mapcat (fn [rel] (into [[:add-to-set (node-leaf-key :tax-named [rel f] c) handle]]
                                       (node-add :tax-named [rel f] c))))
            (named-relations backend h)))))

(defn- named-retires
  "Write ops taking the fact `sentex`, stored under `handle`, out of the `:tax-named`
  family, read before the write.  A leaf not holding `handle` takes no op: the taxonomy
  retires an entry whose target stops supporting the relation (`tax/retire!`)."
  [backend sentex handle]
  (when-let [[f h] (named-supporter sentex)]
    (let [c (:context sentex)]
      (into [] (comp (filter #(kv-member? backend (node-leaf-key :tax-named [% f] c) handle))
                     (mapcat (fn [rel] (into [[:remove-from-set (node-leaf-key :tax-named [rel f] c) handle]]
                                             (:ops (node-retire backend :tax-named [rel f] c handle))))))
            (named-relations backend h)))))

(defn trie-reads
  "The two trie reads the opposed family's writes take, over `count-at` (prefix ->
  count) and `children` and `leaf` (prefix -> set): `:count`, and `:leaves`, the
  `[child handles]` of each child of a prefix whose leaf one level below holds a handle."
  [count-at children leaf]
  {:count  count-at
   :leaves (fn [prefix]
             (into [] (keep (fn [ch] (let [hs (leaf (conj prefix ch))] (when (seq hs) [ch hs]))))
                   (children prefix)))})

;; ---- the inert rules the argument-type mints are justified under ----------
;; Here, below `kb` and `special`, because the index posts a stored rule of `mint-rules`
;; under `mint-rules-key` (`mint-rule-adds`), and `nat` and `special` read them.

(def mint-rule-context
  "The context the inert rules of `mint-rules` are stored in."
  'CxUniverse)

(def mint-rules
  "Maps each declaring kind (`special/entailing-declarations`, and `resultArg`) to the
  `set/inertRule` that `core.txt` states and every mint of that kind is justified under
  (`special/entail-arg-type`).  Neither engine runs them (docs/argtypes.md)."
  '{arg             (set/inertRule (implies (and (arg ?relation ?position ?type) (?relation . ?args) (argN ?term ?position (?relation . ?args))) (?type ?term)))
    genlArg         (set/inertRule (implies (and (genlArg ?relation ?position ?type) (?relation . ?args) (argN ?term ?position (?relation . ?args))) (genl ?term ?type)))
    argArg          (set/inertRule (implies (and (argArg ?relation ?position ?typePosition) (?relation . ?args) (argN ?term ?position (?relation . ?args)) (argN ?type ?typePosition (?relation . ?args))) (?type ?term)))
    interArg        (set/inertRule (implies (and (interArg ?relation ?position1 ?type1 ?position2 ?type2) (?relation . ?args) (argN ?trigger ?position1 (?relation . ?args)) (?type1 ?trigger) (argN ?term ?position2 (?relation . ?args))) (?type2 ?term)))
    interArgEqual   (set/inertRule (implies (and (interArgEqual ?relation ?position1 ?thing ?position2 ?type) (?relation . ?args) (argN ?thing ?position1 (?relation . ?args)) (argN ?term ?position2 (?relation . ?args))) (?type ?term)))
    argAndRest      (set/inertRule (implies (and (argAndRest ?relation ?start ?type) (?relation . ?args) (argN ?term ?position (?relation . ?args)) (not (lessThan ?position ?start))) (?type ?term)))
    argsGenl        (set/inertRule (implies (and (argsGenl ?relation ?type) (?relation . ?args) (argN ?term ?position (?relation . ?args)) (greaterThan ?position 0)) (genl ?term ?type)))
    argAndRestGenl  (set/inertRule (implies (and (argAndRestGenl ?relation ?start ?type) (?relation . ?args) (argN ?term ?position (?relation . ?args)) (not (lessThan ?position ?start))) (genl ?term ?type)))
    interArgs       (set/inertRule (implies (and (interArgs ?relation ?type) (?relation . ?args) (argN ?trigger ?position1 (?relation . ?args)) (greaterThan ?position1 0) (?type ?trigger) (argN ?term ?position2 (?relation . ?args)) (greaterThan ?position2 0)) (?type ?term)))
    interArgAndRest (set/inertRule (implies (and (interArgAndRest ?relation ?start ?type) (?relation . ?args) (argN ?trigger ?position1 (?relation . ?args)) (not (lessThan ?position1 ?start)) (?type ?trigger) (argN ?term ?position2 (?relation . ?args)) (not (lessThan ?position2 ?start))) (?type ?term)))
    resultArg       (set/inertRule (implies (and (resultArg ?function ?position) (natFormula ?constant (?function . ?args)) (argN ?type ?position (?function . ?args))) (?type ?constant)))})

(def ^:private stored-mint-rules
  "`{sentence kind}`: the stored spelling of each rule of `mint-rules`."
  (delay (into {} (map (fn [[k r]] [(sx/sentence-of (sx/sentex r mint-rule-context)) k]))
               mint-rules)))

(defn mint-rule-kind
  "The kind whose rule of `mint-rules` the stored sentex `s` is, or nil, read off `s`
  alone.  A sentex that is not an inert rule costs two field reads."
  [s]
  (when (and (some? (:antecedent s)) (empty? (:engines s))
             (= mint-rule-context (:context s)))
    (get @stored-mint-rules (sx/sentence-of s))))

(def declared-type-informant
  "The informant of the justification of `(unary_predicate T)` by an argument declaration
  naming `T` (`special/unary-entailments`).  No mint informant: the membership enters no
  mint family."
  'declaredType)

(defn mint-justification?
  "Is the justification `j` one an argument declaration's entailment adds: a mint, whose
  informant is a stored rule of `mint-rules` (`mint-rule-kind`), or a `declaredType`
  membership?  One fetch from `records` for an integer informant."
  [records j]
  (let [i (:informant j)]
    (or (= declared-type-informant i)
        (and (integer? i) (some? (some-> (p/get-sentex records i) mint-rule-kind))))))

(def ^:private mint-rules-key
  "The name set of `[kind handle]`, one per stored rule of `mint-rules`."
  [:mint-rules])

(defn- mint-rule-adds
  "Write ops entering the sentex `s`, stored under `handle`, in `mint-rules-key` when it
  is a rule of `mint-rules`.  No read."
  [s handle]
  (when-let [k (mint-rule-kind s)] [[:add-to-set mint-rules-key [k handle]]]))

(defn- mint-rule-retires
  "The mirror of `mint-rule-adds`.  No read."
  [s handle]
  (when-let [k (mint-rule-kind s)] [[:remove-from-set mint-rules-key [k handle]]]))

;; ---- the non-trie write path ---------------------------------------------
;; `KvIndexStore` and `ColumnarIndexStore` hold the trie differently and every other family
;; identically, so both build that half of a write here.  `trie` is the store's own trie
;; reads (`trie-reads`).

(defn flat-family-adds
  "`{:ops ops :counts {:terms n :roots n :term-names n :slots n}}` — conjes onto the transient
  `ops` the non-trie write ops entering `sentex` under `handle`, and reports the number
  of ops each family took.  `:ops` is the transient `conj!` returned: the caller keeps
  using it, and seals it with `persistent!`.

  The order is terms, roots, nodes, opposed, named, mint rules, term names, slots;
  `:roots` counts the ops from the roots through the mint rules, and `assert_cost_test` asserts the
  per-family counts on either store.  Every read runs here, before the caller batches."
  [ops backend trie sentex handle]
  (let [c       (:context sentex)
        fnodes  (fact-nodes sentex)                     ; derived from the sentex alone
        n0      (count ops)
        ;; terms, and the names among them no stored sentex mentions yet (reads the
        ;; pre-write postings), which enter the term-name set after the opposed and named ops
        [ops fresh]
        (loop [s (seq (sentex-terms sentex)) ops ops fresh nil]
          (if s
            (let [t (first s) k (term-key t)]
              (recur (next s) (conj! ops [:add-to-set k handle])
                     (if (and (symbol? t) (not (pos? (long (kv-count backend k)))))
                       (conj fresh t)
                       fresh)))
            [ops fresh]))
        n1      (count ops)
        ops     (reduce (fn [ops [tag node]] (conj! ops [:add-to-set (node-leaf-key tag node c) handle]))
                        (conj! ops [:add-to-set (ctx-key c) handle])
                        fnodes)
        ops     (reduce (fn [ops [tag node]]
                          (-> ops
                              (conj! [:add-to-set (node-ctxs-key tag node) c])
                              (conj! [:increment (node-count-key tag node)])))
                        ops fnodes)
        ops     (reduce conj! ops (opposed-adds backend trie sentex handle)) ; reads the trie
        ops     (reduce conj! ops (named-adds backend sentex handle))        ; reads the target's installs
        ops     (reduce conj! ops (mint-rule-adds sentex handle))
        n2      (count ops)
        ops     (reduce (fn [ops t] (conj! ops [:add-to-set term-names-key t])) ops fresh)
        n3      (count ops)
        ops     (-> ops
                    (slot-adds backend sentex fnodes)                         ; reads the pre-write postings
                    (shape-adds sentex)
                    (root-level-adds fnodes)
                    (as-> ops (reduce conj! ops (binding-adds backend sentex)))
                    (as-> ops (reduce conj! ops (denied-adds backend trie sentex))))] ; the trie
    {:ops    ops
     :counts {:terms  (- (long n1) (long n0))
              :roots  (- (long n2) (long n1))
              :term-names (- (long n3) (long n2))
              :slots  (- (long (count ops)) (long n3))}}))

(defn flat-family-retires
  "`{:ops [...] :counts {:terms n :roots n :term-names n :slots n}}` — the mirror of
  `flat-family-adds`: the ops taking `handle` out of those same families, and the
  number of ops each family takes.

  Every read runs here, before the caller batches the ops, so a name leaves the term-name
  set, a predicate leaves its argument slot and a node leaves the argument trie
  exactly on the last sentex to carry it."
  [backend trie sentex handle]
  (let [terms   (sentex-terms sentex)
        roots   (root-keys sentex)                      ; derived from the sentex alone
        retires (node-retires backend sentex handle)    ; reads the pre-write postings
        nodes   (into [] (mapcat :ops) retires)
        opposed (opposed-retires backend trie sentex handle) ; likewise, and the trie
        named   (named-retires backend sentex handle)   ; likewise, and the target's installs
        mrules  (mint-rule-retires sentex handle)
        names   (term-names-retires backend terms handle)   ; likewise
        slots   (-> (slot-retires backend sentex retires) (into (shape-retires retires))
                    (into (root-level-retires retires))
                    (into (binding-retires backend retires))
                    (into (denied-retires backend trie sentex)))]
    {:ops    (concat (map (fn [t] [:remove-from-set (term-key t) handle]) terms)
                     (map (fn [k] [:remove-from-set k handle]) roots)
                     nodes opposed named mrules names slots)
     :counts {:terms  (count terms)
              :roots  (+ (count roots) (count nodes) (count opposed) (count named) (count mrules))
              :term-names (count names)
              :slots  (count slots)}}))

;; ---- reading the family --------------------------------------------------

(defn- count-at* [backend prefix] (->count (kv-get backend (count-key prefix))))

(defn- kv-trie
  "`trie-reads` over the trie `backend` holds, untallied."
  [backend]
  (trie-reads #(count-at* backend %) #(kv-members backend (set-key %))
              #(kv-members backend (leaf-key %))))

(defn- seen-ctxs
  "The children of the `tag` trie's `node` a reader with ancestor set `ctxs` sees, or
  every child when `ctxs` is nil.  The intersection iterates the smaller side: the node's
  children filtered by membership in `ctxs`, or `ctxs` probed against the children with
  `kv-member?`, so it costs min(|children|, |ctxs|) probes."
  [backend tag node ctxs]
  (let [k (node-ctxs-key tag node)]
    (cond
      (nil? ctxs) (kv-members backend k)
      (<= (long (kv-count backend k)) (count ctxs))
      (filterv #(contains? ctxs %) (kv-members backend k))
      :else (filterv #(kv-member? backend k %) ctxs))))

(defn- handle-posting
  "`xs`, a family read's answer, passed to `prof/record-posting` when family `f`'s leaf
  holds handles (`index-families`' `:leaf`) and handed back as is otherwise."
  [f xs]
  (if (= :handles (:leaf (index-families f))) (prof/record-posting xs) xs))

(defn- node-handles
  "The handles under the `tag` trie's `node` in the contexts `seen-ctxs` returns.  One
  context hands its leaf back as stored."
  [backend tag node ctxs]
  (let [cs (seen-ctxs backend tag node ctxs)]
    (case (count cs)
      0 #{}
      1 (kv-members backend (node-leaf-key tag node (first cs)))
      (reduce (fn [acc c] (into acc (kv-members backend (node-leaf-key tag node c)))) #{} cs))))

(defn- nodes-intersect
  "The handles under every one of `nodes` (two or more, one predicate), per context: the
  contexts all of them state and the reader sees, then one `kv-intersect` of the leaves
  in each."
  [backend nodes ctxs]
  (let [common (reduce (fn [cs node]
                         (let [k (arg-ctxs-key node)]
                           (filterv #(kv-member? backend k %) cs)))
                       (vec (seen-ctxs backend :argument-root (first nodes) ctxs))
                       (rest nodes))
        leaves (fn [c] (kv-intersect backend (mapv #(arg-leaf-key % c) nodes)))]
    (case (count common)
      0 #{}
      1 (leaves (nth common 0))
      (reduce (fn [acc c] (into acc (leaves c))) #{} common))))

(defn- slot-union
  "The union of `preds`' nodes at `(pos, term)`, in the contexts `ctxs` (every context
  when nil).  One predicate's node is handed back as stored."
  [backend preds pos term ctxs]
  (case (count preds)
    0 #{}
    1 (node-handles backend :argument-root [(first preds) pos term] ctxs)
    (reduce (fn [acc pd] (into acc (node-handles backend :argument-root [pd pos term] ctxs)))
            #{} preds)))

;; ---- the write record ---------------------------------------------------------
;;
;; While a write record is open (`observe/*write-record*`), every index write records,
;; per key of the backend it moves, what the key held before its first move: a counter's
;; value (`[:scalar v]`), the members an add or a removal names with whether each was
;; present (`[:members {member present?}]`), or, for a key deleted whole, its set
;; (`[:whole set]`).  `prior-kv` reads the backend as it stood.

(defn- keep-op!
  "Record in `rec`, `backend`'s map of the write record, what op `[op k x]` of a batch on
  `backend` is about to move at `k`, unless an earlier op recorded it."
  [backend rec [op k x]]
  (let [e (get rec k)]
    (case op
      (:increment :decrement :put)
      (if e rec (assoc rec k [:scalar (kv-get backend k)]))
      (:add-to-set :remove-from-set)
      (cond (nil? e)                                   (assoc rec k [:members {x (kv-member? backend k x)}])
            (and (= :members (nth e 0)) (not (contains? (nth e 1) x)))
            (assoc-in rec [k 1 x] (kv-member? backend k x))
            :else                                      rec)
      :delete
      (cond (nil? e) (let [v (kv-get backend k)]
                       (assoc rec k (if (number? v) [:scalar v] [:whole (set (kv-members backend k))])))
            (= :members (nth e 0))
            (assoc rec k [:whole (reduce (fn [acc [x was?]] (if was? (conj acc x) (disj acc x)))
                                         (set (kv-members backend k)) (nth e 1))])
            :else rec)
      rec)))

(defn batch!
  "`kv-batch` of `ops` on `backend`, after recording in the open write record what each
  op's key held before it (`keep-op!`).  Every index write a `KvIndexStore` or a
  `ColumnarIndexStore`'s families make runs through here."
  [backend ops]
  (when observe/*write-record*
    (let [v (observe/record-of backend #(volatile! {}))]
      (vswap! v (fn [rec] (reduce #(keep-op! backend %1 %2) rec ops)))))
  (kv-batch backend ops))

(def sealed-prefix
  "The batch-seal counter lives at this count prefix.  Its increment is the last op of every
  `index-sentex` batch and its decrement the last op of an unindex's cleanup batch
  (docs/storage.md, the coverage check).  The prefix is a namespaced keyword, so it collides
  with no term path, and only its count key is written, so no trie walk meets it."
  [::sealed])

(def ^:dynamic *unindex-handle*
  "The handle `unindex-present!` is retiring from `backend`, or nil.  An overlay backend
  reads it to record the counter keys its decrement changed for that handle, so a base
  handle leaving the base store adjusts those counters (`vaelii.impl.overlay.kv`)."
  nil)

(defn- unindex-present-1!
  "`unindex-present!`'s body, with `*unindex-handle*` bound."
  [backend sentex pth handle]
  (let [n        (count pth)
        flat     (flat-family-retires backend (kv-trie backend) sentex handle) ; reads the pre-write postings
        prefixes (mapv #(subvec pth 0 %) (range n -1 -1))          ; leaf .. root
        replies  (batch! backend
                         (cons [:remove-from-set (leaf-key pth) handle]
                               (map (fn [prefix] [:decrement (count-key prefix)]) prefixes)))
        dead     (keep (fn [[prefix c]] (when (<= (long c) 0) prefix))
                       (map vector prefixes (rest replies)))]
    (batch! backend
            (concat
             (mapcat (fn [prefix]
                       ;; an emptied node loses its counter and both of its sets, and
                       ;; its edge leaves the parent's child set
                       (cond-> [[:delete (count-key prefix)]
                                [:delete (set-key prefix)]
                                [:delete (leaf-key prefix)]]
                         (pos? (count prefix))
                         (conj [:remove-from-set (set-key (subvec pth 0 (dec (count prefix))))
                                (nth pth (dec (count prefix)))])))
                     dead)
             (:ops flat)
             ;; the batch seal, last on purpose — `sealed-prefix` says why
             [[:decrement (count-key sealed-prefix)]]))
    ;; `dead`, the trie nodes that emptied, is the one number the sentex does not decide
    (when (prof/profiling?)
      (prof/record-index-retract sentex (assoc (:counts flat)
                                               :levels (inc n)
                                               :dead   (count dead))))
    handle))

(defn- unindex-present!
  "Take `handle`, stored at the trie leaf of `pth` (`sx/path sentex`), out of every
  index family — the caller has established it is there (`unindex-sentex!`).  Two
  batches instead of a round trip per trie level: one to drop the leaf handle and
  decrement every level's counter, whose replies decide which nodes died; one to delete
  the dead nodes' keys, detach them from their parents, and clean the term index and
  roots."
  [backend sentex pth handle]
  (binding [*unindex-handle* handle]
    (unindex-present-1! backend sentex pth handle)))

(defn- node-count-in
  "How many handles the `tag` trie's `node` holds in the contexts `seen-ctxs` keeps: one
  leaf count per kept context."
  [backend tag node ctxs]
  (transduce (map #(kv-count backend (node-leaf-key tag node %))) + 0
             (seen-ctxs backend tag node ctxs)))

;; ---- the family methods ------------------------------------------------------
;; `KvIndexStore` answers every family `index-families` names through the seven `family-*`
;; methods, dispatching on the tag with a `case` the registry generates (`by-shape`).  A
;; trie and a count trie share one key shape — `[f :count node]`, `[f :children node]`,
;; `[f :handles path]` — and a flat set or a counter is `(into [f] path)`.

(defn- bad-family!
  [op msg data]
  (throw (ex-info (str (name op) ": " msg) (merge {:type :bad-args :op op} data))))

(defn family-ctxs
  "`ctxs` as a family read takes it: nil for `p/every-context`, the set otherwise.  Throws
  on nil, which a reader passes by forgetting its ancestor set.  Both implementers call it."
  [op ctxs]
  (cond
    (nil? ctxs) (bad-family! op "ctxs is a set of contexts or p/every-context, never nil" {:ctxs nil})
    (identical? ctxs p/every-context) nil
    :else ctxs))

(defmacro ^:private by-shape
  "`case` on the family tag `f`: `tries` for a trie or count trie, `flat` for a set,
  `counter` for a counter, each group of tags read off `index-families` at compile time."
  [op f tries flat counter]
  (let [tags (fn [& shapes]
               (apply list (sort (keep (fn [[t r]] (when (some #{(:shape r)} shapes) t))
                                       index-families))))]
    `(case ~f
       ~(tags :trie :count-trie) ~tries
       ~(tags :set) ~flat
       ~@(when-let [ts (seq (tags :counter))] [ts counter])
       (bad-family! ~op "no family has this tag" {:family ~f}))))

(defmacro ^:private root-tag
  "The `:root` of family tag `f` in `index-families`, or nil, as a `case`."
  [f]
  `(case ~f ~@(mapcat (fn [[t r]] (when-let [x (:root r)] [t x])) (sort-by key index-families)) nil))

(defn- flat-key [f path] (into [f] path))

(defn- flat-handles
  "The union of the flat sets `(conj node c)` of family `f` over the contexts `ctxs`."
  [backend f node ctxs]
  (case (count ctxs)
    0 #{}
    1 (kv-members backend (flat-key f (conj node (first ctxs))))
    (reduce (fn [acc c] (into acc (kv-members backend (flat-key f (conj node c))))) #{} ctxs)))

;; A batch decides each op against the store as the ops before it in the batch left it, so
;; it equals the ops applied one call at a time.  `staged` holds that intermediate state: the ops written
;; so far, and per key the members they added and removed and the counter they set, laid
;; over the backend's reads.

(defn- stage-member? [backend st k x]
  (let [{:keys [add rem]} (get-in @st [:sets k])]
    (cond (contains? add x) true
          (contains? rem x) false
          :else             (kv-member? backend k x))))

(defn- stage-count [backend st k]
  (let [{:keys [add rem]} (get-in @st [:sets k])]
    (- (+ (long (kv-count backend k)) (count (remove #(kv-member? backend k %) add)))
       (count (filter #(kv-member? backend k %) rem)))))

(defn- stage-members [backend st k]
  (let [{:keys [add rem]} (get-in @st [:sets k])]
    (reduce disj (into (set (kv-members backend k)) add) rem)))

(defn- stage-counter [backend st k]
  (let [cs (:counts @st)]
    (if (contains? cs k) (get cs k) (->count (kv-get backend k)))))

(defn- stage! [backend st [op k x :as o]]
  (let [n (case op
            :increment (inc (long (stage-counter backend st k)))
            :decrement (max 0 (dec (long (stage-counter backend st k))))
            :delete    0
            nil)]
    (vswap! st (fn [s]
                 (cond-> (update s :ops conj o)
                   n (assoc-in [:counts k] n)
                   (= :add-to-set op) (update-in [:sets k] (fn [m] {:add (conj (:add m #{}) x)
                                                                    :rem (disj (:rem m #{}) x)}))
                   (= :remove-from-set op) (update-in [:sets k] (fn [m] {:add (disj (:add m #{}) x)
                                                                         :rem (conj (:rem m #{}) x)})))))))

(defn- root-entry
  "`[tag key member]` of the root set above family `f`'s `path`: `[r]` holding a one-token
  path's token, else `[r first]` holding the rest (one token bare, several as a vector)."
  [f path]
  (when-let [r (root-tag f)]
    (when (seq path)
      (if (== 1 (count path))
        [r [r] (nth path 0)]
        (let [more (subvec path 1)]
          [r [r (nth path 0)] (if (== 1 (count more)) (nth more 0) more)])))))

(defn- post-root! [backend st f path]
  (when-let [[r k m] (root-entry f path)]
    (when-not (stage-member? backend st k m)
      (let [first? (zero? (long (stage-count backend st k)))]
        (stage! backend st [:add-to-set k m])
        (when first? (post-root! backend st r (subvec k 1)))))))

(defn- retire-root! [backend st f path]
  (when-let [[r k m] (root-entry f path)]
    (when (stage-member? backend st k m)
      (let [last? (== 1 (long (stage-count backend st k)))]
        (stage! backend st [:remove-from-set k m])
        (when last? (retire-root! backend st r (subvec k 1)))))))

(defn- post-node!
  "Stage `h` into count trie `f`'s leaf `lp`: the leaf, the node's children and count, and
  the root set when the node was empty.  The node's count after, or nil."
  [backend st f lp h]
  (when (= :trie f) (bad-family! 'family-apply! "the trie is written by index-sentex" {:family f}))
  (let [node (pop lp) c (peek lp) leaf (node-leaf-key f node c)
        kids (node-ctxs-key f node) cnt (node-count-key f node)]
    (when-not (stage-member? backend st leaf h)
      (let [empty? (zero? (long (stage-count backend st kids)))]
        (stage! backend st [:add-to-set leaf h])
        (stage! backend st [:add-to-set kids c])
        (stage! backend st [:increment cnt])
        (when empty? (post-root! backend st f node))
        (stage-counter backend st cnt)))))

(defn- retire-node!
  "Stage `h` out of count trie `f`'s leaf `lp` — out of whichever context holds it when `lp`
  ends in `p/any-context` — and the node's children, count and root set where they
  empty.  The node's count after, or nil."
  [backend st f lp h]
  (when (= :trie f) (bad-family! 'family-apply! "the trie is written by index-sentex" {:family f}))
  (let [node (pop lp) kids (node-ctxs-key f node)
        ;; the context may be nil (a raw taxonomy's supporter), so it is found boxed
        found (if (identical? p/any-context (peek lp))
                (some #(when (stage-member? backend st (node-leaf-key f node %) h) [%])
                      (stage-members backend st kids))
                [(peek lp)])]
    (when-let [[c] found]
      (let [leaf (node-leaf-key f node c) cnt (node-count-key f node)]
        (when (stage-member? backend st leaf h)
          (let [lone? (== 1 (long (stage-count backend st leaf)))
                dies? (and lone? (== 1 (long (stage-count backend st kids))))]
            (stage! backend st [:remove-from-set leaf h])
            (stage! backend st (if dies? [:delete cnt] [:decrement cnt]))
            (when lone? (stage! backend st [:remove-from-set kids c]))
            (when dies? (retire-root! backend st f node))
            (stage-counter backend st cnt)))))))

(defn- post-flat! [backend st f path x]
  (let [k (flat-key f path)]
    (when-not (stage-member? backend st k x)
      (let [first? (zero? (long (stage-count backend st k)))]
        (stage! backend st [:add-to-set k x])
        (when first? (post-root! backend st f path))
        (stage-count backend st k)))))

(defn- retire-flat!
  "Stage `x` out of flat set `f` at `path`.  A flat set keeps no list of the contexts a
  path may end in, so a `path` ending in `p/any-context` throws `:bad-args`."
  [backend st f path x]
  (when (and (seq path) (identical? p/any-context (peek (vec path))))
    (bad-family! 'family-apply! "a flat set's retire names its context" {:family f}))
  (let [k (flat-key f path)]
    (when (stage-member? backend st k x)
      (let [last? (== 1 (long (stage-count backend st k)))]
        (stage! backend st [:remove-from-set k x])
        (when last? (retire-root! backend st f path))
        (stage-count backend st k)))))

(defn- apply-family-ops!
  "`family-apply!` over `backend`: one `kv-batch` of the ops staged in order, and the
  replies."
  [backend ops]
  (let [st      (volatile! {:ops []})
        replies (mapv (fn [[op f lp h]]
                        (let [lp (vec lp)]
                          (case op
                            :post   (by-shape 'family-apply! f (post-node! backend st f lp h)
                                              (post-flat! backend st f lp h)
                                              (bad-family! 'family-apply! "a counter takes no post or retire" {:family f}))
                            :retire (by-shape 'family-apply! f (retire-node! backend st f lp h)
                                              (retire-flat! backend st f lp h)
                                              (bad-family! 'family-apply! "a counter takes no post or retire" {:family f}))
                            (bad-family! 'family-apply! "an op is :post or :retire" {:family f :family-op op}))))
                      ops)]
    (when-let [written (seq (:ops @st))] (batch! backend written))
    replies))

(defrecord KvIndexStore [backend]
  p/IndexStore
  ;; Each sentex is one batch.  The in-memory backends apply it in one swap, and a torn
  ;; disk write keeps a prefix of it (docs/storage.md, the coverage check).
  (index-sentex [_ sentex handle]
    (let [pth  (sx/path sentex)
          n    (count pth)
          ;; the trie ops, then the families' (`flat-family-adds` reads the pre-write
          ;; postings), then the batch seal, last on purpose — `sealed-prefix` says why
          trie (reduce (fn [ops i]
                         (let [prefix (subvec pth 0 i)]
                           (-> ops
                               (conj! [:increment (count-key prefix)])
                               (conj! (if (< i n)
                                        [:add-to-set (set-key prefix)  (nth pth i)] ; child edge
                                        [:add-to-set (leaf-key prefix) handle])))))  ; leaf handle
                       (transient []) (range (inc n)))
          flat (flat-family-adds trie backend (kv-trie backend) sentex handle)]
      (batch! backend
              (-> (:ops flat)
                  (conj! [:increment (count-key sealed-prefix)])
                  persistent!))
      ;; the four family counts come back with their ops, so the tally agrees with
      ;; `ColumnarIndexStore`'s
      (when (prof/profiling?)
        (prof/record-index-write sentex (assoc (:counts flat) :levels (inc n))))
      handle))

  ;; Runs only when the handle is at the leaf, and logs `::unindex-absent` otherwise
  ;; (docs/indexing.md, "The retraction is checked").
  (unindex-sentex! [_ sentex handle]
    (let [pth (sx/path sentex)]
      (if (kv-member? backend (leaf-key pth) handle)
        (unindex-present! backend sentex pth handle)
        (trove/log! {:level :warn :id ::unindex-absent
                     :data {:handle handle :path pth :context (:context sentex)}})))
    handle)

  ;; Every read below tallies the family that answered it (`vaelii.impl.profile`); the
  ;; planner's probes tally `:trie-counts` and retrieval `:trie-lookup`.
  (count-at [_ prefix] (prof/record-read :trie-counts) (count-at* backend prefix))

  (children [_ prefix] (prof/record-read :trie-counts) (vec (kv-members backend (set-key prefix))))

  ;; A variable matches one whole stored form, skipping a subterm by its marker's arity;
  ;; any other token is matched exactly.  Only the terminus reads a leaf, and with `ctxs`
  ;; the context level keeps only the children in `ctxs` (docs/indexing.md §1).
  (lookup [this pattern] (p/lookup this pattern nil))
  (lookup [_ pattern ctxs]
    (prof/record-read :trie-lookup)
    ;; Eager vectors throughout: a lazy `mapcat` per level is a seq and a lock per child
    ;; token, on the walk every join's partially bound literal takes.
    (letfn [(child-tokens [prefix] (kv-members backend (set-key prefix)))
            (skip-one [prefix]                         ; advance past one complete form
              (reduce (fn [acc c]
                        (if (sx/subterm-mark? c)
                          (into acc (skip-n (conj prefix c) (sx/subterm-arity c)))
                          (conj acc (conj prefix c))))
                      []
                      (child-tokens prefix)))
            (skip-n [prefix n]                         ; advance past n complete forms
              (if (zero? n)
                [prefix]
                (reduce (fn [acc p] (into acc (skip-n p (dec n)))) [] (skip-one prefix))))]
      ;; `visits` counts one probe per frontier node per level, and `widest` the widest
      ;; frontier: the fan tally `prof/record-fan` reads
      (loop [frontier [[]]                             ; node prefixes reached so far
             qs pattern
             visits 0
             widest 1]
        (if (empty? qs)
          (let [hs (if (== 1 (count frontier))
                     (set (kv-members backend (leaf-key (nth frontier 0))))
                     (into #{} (mapcat (fn [prefix] (kv-members backend (leaf-key prefix)))) frontier))]
            (prof/record-fan pattern (+ visits (count frontier)) widest (count hs))
            (prof/record-posting hs))
          (let [q (first qs)
                ctx-level? (and ctxs (nil? (next qs)))
                frontier'
                (into []
                      (mapcat
                       (fn [prefix]
                         (cond
                           (and ctx-level? (sx/variable? q))
                           (mapv #(conj prefix %) (seen-ctxs backend :trie prefix ctxs))
                           (sx/variable? q) (skip-one prefix)
                           (and ctx-level? (not (contains? ctxs q))) nil
                           (pos? (count-at* backend (conj prefix q))) [(conj prefix q)])))
                      frontier)]
            (recur frontier' (rest qs)
                   (+ visits (count frontier))
                   (max widest (count frontier'))))))))

  ;; The exact leaf: one read of the node the path names, no walk and no fan.
  (leaf-at [_ path]
    (prof/record-read :trie-lookup)
    (prof/record-posting (kv-members backend (leaf-key (vec path)))))

  (sentexes-with-functor [_ pred]
    (prof/record-read :predicate-extent)
    (prof/record-posting (node-handles backend :predicate-extent [pred] nil)))
  (count-with-functor    [_ pred]
    (prof/record-read :predicate-extent)
    (->count (kv-get backend (node-count-key :predicate-extent [pred]))))

  ;; A named functor reads its argument nodes, or its predicate extent with no bound
  ;; argument; a nil `pred` unions the slot predicate set's nodes per column.  The answer
  ;; is a superset, which the caller's `unify` filters (docs/indexing.md, "Retrieval from
  ;; the roots").
  (sentexes-with-args [this pred pos-terms] (p/sentexes-with-args this pred pos-terms nil))
  (sentexes-with-args [_ pred pos-terms ctxs]
    (prof/record-posting
     (cond
       (nil? pred)
       (if (empty? pos-terms)
         #{}
         (reduce (fn [acc [pos term]]
                   (prof/record-read :argument-slot)
                   (prof/record-read :argument-root)
                   (let [term (sx/canon term)
                         s    (slot-union backend (kv-members backend (slot-key pos term))
                                          pos term ctxs)]
                     (if (nil? acc) s (set/intersection acc s))))
                 nil pos-terms))
       (empty? pos-terms) (do (prof/record-read :predicate-extent)
                              (node-handles backend :predicate-extent [pred] ctxs))
       :else
       (do (prof/record-read :argument-root)
           (let [nodes (mapv (fn [[pos term]] [pred pos (sx/canon term)]) pos-terms)]
             (if (nil? (next nodes))
               (node-handles backend :argument-root (nth nodes 0) ctxs)
               (nodes-intersect backend nodes ctxs)))))))

  (sentexes-with-terms [_ terms]
    (prof/record-read :term-index)
    (if (empty? terms) #{} (prof/record-posting (kv-intersect backend (mapv term-key terms)))))

  ;; The family methods (`family-ctxs`, `by-shape` above): untallied, since the `reads`
  ;; entry point that calls one tallies the logical read it serves.
  (family-count [_ f path ctxs]
    (let [cs (family-ctxs 'family-count ctxs) path (vec path)]
      (by-shape 'family-count f
                (if cs (node-count-in backend f path cs) (->count (kv-get backend (node-count-key f path))))
                (if cs
                  (transduce (map #(kv-count backend (flat-key f (conj path %)))) + 0 cs)
                  (kv-count backend (flat-key f path)))
                (->count (kv-get backend (flat-key f path))))))
  (family-children [_ f path ctxs]
    (let [cs (family-ctxs 'family-children ctxs) path (vec path)]
      (by-shape 'family-children f
                (if cs (seen-ctxs backend f path cs) (set (kv-members backend (node-ctxs-key f path))))
                (let [k (flat-key f path)]
                  (if cs (filterv #(kv-member? backend k %) cs) (set (kv-members backend k))))
                (bad-family! 'family-children "a counter has no children" {:family f}))))
  (family-child-count [_ f path]
    (by-shape 'family-child-count f
              (kv-count backend (node-ctxs-key f (vec path)))
              (kv-count backend (flat-key f path))
              (bad-family! 'family-child-count "a counter has no children" {:family f})))
  (family-leaf [_ f path]
    (handle-posting f
                    (by-shape 'family-leaf f
                              (or (kv-members backend [f :handles (vec path)]) #{})
                              (or (kv-members backend (flat-key f path)) #{})
                              (bad-family! 'family-leaf "a counter has no leaf" {:family f}))))
  (family-member? [_ f path x]
    (by-shape 'family-member? f
              (kv-member? backend [f :handles (vec path)] x)
              (kv-member? backend (flat-key f path) x)
              (bad-family! 'family-member? "a counter has no leaf" {:family f})))
  (family-handles [_ f node ctxs]
    (let [cs (family-ctxs 'family-handles ctxs) node (vec node)]
      (handle-posting f
                      (by-shape 'family-handles f
                                (node-handles backend f node cs)
                                (if cs
                                  (flat-handles backend f node cs)
                                  (bad-family! 'family-handles "a flat set lists no contexts to range" {:family f}))
                                (bad-family! 'family-handles "a counter has no leaf" {:family f})))))
  (family-apply! [_ ops] (apply-family-ops! backend ops))

  ;; the backend's own entries, minus the batch-seal counter, which describes the WAL and
  ;; not the records, and the base-summary family, which describes the records rather than
  ;; the sentexes a projection is read back against (`vaelii.impl.summary`)
  (index-entries [_]         (remove (fn [[k _]]
                                       (or (= k (count-key sealed-prefix))
                                           (and (vector? k) (= :base-summary (first k)))))
                                     (kv-entries backend)))
  (index-load    [_ entries] (kv-load    backend entries))

  (clear-index! [_] (kv-clear! backend) nil))

;; ---- the index before the write ------------------------------------------------

(defn- net-moves
  "`[added removed]`: the members of the `{member present?}` map `ms` that key `k` of
  `live` holds now and did not, and held and does not now."
  [live k ms]
  (reduce (fn [[a d] [x was?]]
            (let [now? (kv-member? live k x)]
              (cond (and now? (not was?)) [(conj a x) d]
                    (and was? (not now?)) [a (conj d x)]
                    :else                 [a d])))
          [#{} #{}] ms))

(defn- prior-members
  "The members key `k` of `live` held before the write recorded `rec`."
  [live rec k]
  (let [e (get rec k)]
    (case (when e (nth e 0))
      :whole   (or (nth e 1) #{})
      :members (let [[a d] (net-moves live k (nth e 1))]
                 (if (and (empty? a) (empty? d))
                   (kv-members live k)
                   (-> (set/difference (set (kv-members live k)) a) (into d))))
      (kv-members live k))))

(defn- read-only! [op]
  (throw (UnsupportedOperationException. (str "the index before the write takes no " op))))

(deftype PriorKv [live rec]
  ;; `live`, a backend, read as it stood before the write that recorded `rec` (`batch!`):
  ;; a key `rec` holds answers from its record and the live members, every other key from
  ;; `live`, which no write since moved
  p/KvBackend
  (kv-get [_ k]
    (let [e (get rec k)]
      (case (when e (nth e 0))
        :scalar (nth e 1)
        :whole  nil
        (kv-get live k))))
  (kv-members [_ k] (prior-members live rec k))
  (kv-member? [_ k x]
    (let [e (get rec k)]
      (case (when e (nth e 0))
        :whole   (contains? (nth e 1) x)
        :members (let [ms (nth e 1)]
                   (if (contains? ms x) (boolean (get ms x)) (kv-member? live k x)))
        (kv-member? live k x))))
  (kv-count [_ k]
    (let [e (get rec k)]
      (case (when e (nth e 0))
        :whole   (count (nth e 1))
        :members (let [[a d] (net-moves live k (nth e 1))]
                   (+ (- (long (kv-count live k)) (count a)) (count d)))
        (kv-count live k))))
  (kv-intersect [this ks]
    (if (some #(contains? rec %) ks)
      (let [sets (sort-by count (map #(set (kv-members this %)) ks))]
        (if (seq sets) (reduce set/intersection sets) #{}))
      (kv-intersect live ks)))
  (kv-put [_ _ _] (read-only! 'kv-put))
  (kv-delete [_ _] (read-only! 'kv-delete))
  (kv-increment [_ _] (read-only! 'kv-increment))
  (kv-decrement [_ _] (read-only! 'kv-decrement))
  (kv-add-to-set [_ _ _] (read-only! 'kv-add-to-set))
  (kv-remove-from-set [_ _ _] (read-only! 'kv-remove-from-set))
  (kv-batch [_ _] (read-only! 'kv-batch))
  (kv-entries [_] (read-only! 'kv-entries))
  (kv-load [_ _] (read-only! 'kv-load))
  (kv-clear! [_] (read-only! 'kv-clear!)))

(defn prior-kv
  "`backend` as it stood before the writes the open write record recorded on it, or
  `backend` itself when the record holds none."
  [backend]
  (if-let [rec (observe/kept backend)]
    (->PriorKv backend rec)
    backend))

(defn prior-index
  "The `KvIndexStore` `store` as it stood before the writes the open write record
  recorded on its backend (`prior-kv`), or `store` itself when the record holds none."
  [store]
  (let [b (:backend store) pb (prior-kv b)]
    (if (identical? b pb) store (->KvIndexStore pb))))

;; ---- the registry, read by the importer ----------------------------------------

(defn justification-family-entry?
  "Is `entry`, a `[key value]` index entry, one of a family the stored justifications
  derive rather than the stored sentexes (`:source :justification` in `index-families`)?"
  [entry]
  (let [k (when (sequential? entry) (first entry))]
    (and (vector? k) (= :justification (:source (index-families (first k)))))))
