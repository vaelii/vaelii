;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.taxonomy
  "A KB's taxonomy: the `genl` and `genlCx` closures, answered on demand from the direct
  adjacency of the active edges; the `rewriteOf` / `sameAs` / `equals` partition; and the
  flat caches of disjointness, covers and predicate metadata.  An entry is active iff a
  stored supporter of it is believed, and `refresh-beliefs` reconciles the entries after a
  relabel.  See docs/taxonomy.md and docs/equality.md."
  (:require [clojure.set :as set]
            [taoensso.trove :as trove]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.datetime :as datetime]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.journal :as journal]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.overlay.mount :as mount]
            [vaelii.impl.predicates :as pr]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.strength :as strength]
            [vaelii.impl.time-extents :as te]
            [vaelii.impl.types.reasoning :as reasoning]))

(defn- term-key
  "A total order on terms keyed on content alone, never on a handle: the printed form,
  then the class name, so a symbol and a string that print alike still order."
  [t]
  (if (nil? t) ["" ""] [(str t) (.getName (class t))]))

(defn- term-min [terms]
  ;; keys each term once, since `term-key` allocates two strings.  A tie keeps the later.
  (second (reduce (fn [a b] (if (neg? (long (compare (first a) (first b)))) a b))
                  (map (fn [t] [(term-key t) t]) terms))))

(defn- class-min
  "The member that stands for equality class `terms`: the `term-min` of the members that
  are no reified constant, else of all of them.  See docs/equality.md, \"Choosing the
  representative\"."
  [terms]
  (term-min (or (seq (remove nm/reified-constant? terms)) terms)))

(defn- reach
  "Reflexive-transitive reachable set from `start` over adjacency `adj`: `graph/reach-all` from
  one node."
  [start adj]
  (graph/reach-all [start] adj))

(defn- walk-hits?
  "Depth-first walk from `start` over `(nbrs node)`, true once `(hit? neighbours)` holds
  of some visited node's neighbour collection. A neighbour enters the walk when `keep?`
  (nil admits every one) holds of it and it is unvisited; the walk never sorts."
  [start nbrs hit? keep?]
  (let [^java.util.HashSet seen  (java.util.HashSet.)
        ^java.util.ArrayDeque stack (java.util.ArrayDeque.)]
    (.add seen start)
    (.push stack start)
    (loop []
      (if-let [n (.poll stack)]
        (let [ns (nbrs n)]
          (if (hit? ns)
            true
            (do (doseq [x ns]
                  (when (and (not (.contains seen x))
                             (or (nil? keep?) (keep? x)))
                    (.add seen x)
                    (.push stack x)))
                (recur))))
        false))))

(defn extent-key
  "The key of the `:extents` index that holds a context of expression `e` by the time at
  its argument position `pos`: `e` with that argument masked, so contexts share one index
  iff they agree on every other argument."
  [e pos]
  (assoc (vec e) pos '_))

(defn- orders-times?
  "Does the order `r` place the literal time `a` below `b`, whose bounds contain `a`'s?
  `subtimeOf` places a moment in a calendar term and `subintervalOf` an interval in an
  interval.  A moment in an `open-functions` application is left out: that one rests on
  the fact that such an interval has no gap (docs/taxonomy.md, \"The index of literal times\")."
  [r a b]
  (case r
    subtimeOf     (datetime/instant-within? a b)
    subintervalOf (not (or (datetime/instant-term? a) (datetime/instant-term? b)))
    false))

(defn- containments
  "The contexts other than `k` that a declared order places around `k` (`dir-key` `:fwd`) or
  within it (`:rev`) in taxonomy state `t`.  The literal times of the two naming expressions
  nest at an ordered position, and the expressions are alike everywhere else."
  [t dir-key k]
  (let [up?   (= :fwd dir-key)
        slices (:slices t)
        orders (:slice-orders t)]
    (into #{}
          (for [e       (get slices k)
                [pos r] (get orders (first e))
                :when   (< (long pos) (count e))
                :let    [ek   (extent-key e pos)
                         time (nth e pos)]
                k2      ((if up? te/containing te/contained) (get-in t [:extents ek]) time)
                :when   (not= k k2)
                e2      (get slices k2)
                :when   (and (= ek (extent-key e2 pos))
                             (if up?
                               (orders-times? r time (nth e2 pos))
                               (orders-times? r (nth e2 pos) time)))]
            k2))))

(defn- step-on?
  "Is the containment of the slice `a` in the slice `b` a step of taxonomy state `t`?  Not
  while a `genlCx` edge from `a` to `b` is stored, believed or not (`:slice-held`), which
  then decides the pair.  Nor while the two are ordered both ways (`:slice-apart`) or are
  members of one loop that a stated edge is part of (`:slice-loops`)."
  [t a b]
  (let [r (get (:slice-loops t) a)]
    (not (or (contains? (get (:slice-held t) a) b)
             (contains? (get (:slice-apart t) a) b)
             (and (some? r) (= r (get (:slice-loops t) b)))))))

(defn- time-in?
  "Does a declared order of taxonomy state `t` place the slice `a` in the slice `b` by their
  literal times: `b` among the `containments` around `a`, asked of the one pair?"
  [t a b]
  (and (not= a b)
       (boolean
        (some (fn [ea]
                (some (fn [[pos r]]
                        (when (< (long pos) (count ea))
                          (let [ek (extent-key ea pos)]
                            (some (fn [eb] (and (= ek (extent-key eb pos))
                                                (te/in? (nth ea pos) (nth eb pos))
                                                (orders-times? r (nth ea pos) (nth eb pos))))
                                  (get (:slices t) b)))))
                      (get (:slice-orders t) (first ea))))
              (get (:slices t) a)))))

(defn- step-pair?
  "Is there a step from the slice `a` up to the slice `b` in taxonomy state `t`?"
  [t a b]
  (and (contains? (:slices t) a) (contains? (:slices t) b) (step-on? t a b) (time-in? t a b)))

(defn- slices-of
  "The `containments` of `k` that are steps (`step-on?`)."
  [t dir-key k]
  (let [on? (if (= :fwd dir-key) #(step-on? t k %) #(step-on? t % k))]
    (into #{} (filter on?) (containments t dir-key k))))

(defn- slice-covers
  "The members of `ks`, steps of the slice `k` in direction `dir-key`, that no step through
  another member leads to: of the slices around `k` the least, of those within it the
  greatest, met in that order.  A member whose step to the one covering it is off is kept, and so may be a few
  that another member covers.  One sort per ordered position."
  [t dir-key k ks]
  (let [up? (= :fwd dir-key)]
    (into #{}
          (for [e     (get (:slices t) k)
                [pos rs] (update-vals (group-by first (get (:slice-orders t) (first e))) #(map second %))
                :when (< (long pos) (count e))
                :let  [ek  (extent-key e pos)
                       row (fn [k2] (some (fn [e2] (when (= ek (extent-key e2 pos))
                                                     (when-let [[_ s f] (te/bounds (nth e2 pos))]
                                                       [k2 (nth e2 pos) s f])))
                                          (get (:slices t) k2)))
                       before (fn [[_ _ s f] [_ _ s2 f2]]
                                (if up? (compare [s2 f] [s f2]) (compare [s f2] [s2 f])))
                       step? (fn [[a ta] [b tb]] (and (some #(orders-times? % ta tb) rs) (step-on? t a b)))]
                k2 (loop [rows (sort before (keep row ks)), best nil, out []]
                     (if-let [[_ _ _ f :as r] (first rows)]
                       (let [past? (or (nil? best)
                                       (if up? (neg? (compare f (nth best 3))) (pos? (compare f (nth best 3)))))]
                         (recur (rest rows)
                                (if past? r best)
                                (if (or past? (not (if up? (step? best r) (step? r best)))) (conj out (nth r 0)) out)))
                       out))]
            k2))))

(defn- blocked-slices
  "The slices of taxonomy state `t` with a step that is off while the times nest: the lower
  end of a stored edge or of a pair ordered both ways, and each member of a loop."
  [t]
  (into #{} (filter #(contains? (:slices t) %))
        (concat (keys (:slice-loops t))
                (for [[a bs] (concat (:slice-held t) (:slice-apart t)) :when (some #(time-in? t a %) bs)] a))))

(defn- blocked-index
  "`{:slices #{k} :extents {extent-key tree}}` over the `blocked-slices` of `t`."
  [t]
  (let [ks (blocked-slices t)]
    {:slices  ks
     :extents (reduce (fn [m [ek k time]] (update m ek te/add k time)) {}
                      (for [k ks, e (get (:slices t) k), pos (range 1 (count e)) :when (te/bounds (nth e pos))]
                        [(extent-key e pos) k (nth e pos)]))}))

(defn- covering-steps
  "The steps of the slice `k` in direction `dir-key` that reach, over the steps of the
  slices they lead to, every slice its other steps reach: those to the nearest times and to
  the times at its own bounds.  Every step when one of `blocked` (`blocked-index`) lies
  where a nearer slice would answer for a farther one, and where no order nests intervals."
  [t blocked dir-key k]
  (let [up?   (= :fwd dir-key)
        on?   (if up? #(step-pair? t k %) #(step-pair? t % k))
        cover (fn [e [pos rs]]
                (when (< (long pos) (count e))
                  (let [time (nth e pos) ek (extent-key e pos) index (get (:extents t) ek)]
                    (cond
                      (or (not (contains? rs 'subintervalOf))
                          (and up? (contains? (:slices blocked) k))
                          (some #(not= k %) ((if up? te/containing te/contained) (get (:extents blocked) ek) time)))
                      nil
                      up?   (concat (te/same index time) (te/nearest-around index time (datetime/instant-term? time)))
                      :else (concat (te/same index time) (te/nearest-within index time))))))
        parts (for [e (get (:slices t) k)
                    [pos ds] (group-by first (get (:slice-orders t) (first e)))
                    :when (and (< (long pos) (count e)) (te/bounds (nth e pos)))]
                (cover e [pos (into #{} (map second) ds)]))]
    (if (some nil? (map #(if (sequential? %) % nil) parts))
      (slices-of t dir-key k)
      (into #{} (comp cat (filter on?)) parts))))

(def slice-functors
  "The functors of the facts a step between two slices rests on: the map naming each, and
  the declaration ordering them."
  '#{natFormula contextArgSubrelation})

(def ^:private slice-state
  "What the steps between slices are read from."
  [:slices :extents :slice-orders :slice-loops :slice-held :slice-apart])

(defn- slices-ordered?
  "Does relation `rel-key` of taxonomy state `t` hold steps between slices that no edge
  records?"
  [t rel-key]
  (and (= :genlCx rel-key) (boolean (seq (:slices t))) (boolean (seq (:slice-orders t)))))

(defn- slice-steps
  "`slices-of`, held under the `genlCx` generation in the closure cache."
  [t dir-key k]
  (if-not (contains? (:slices t) k)
    #{}
    (let [lru (:closure-lru t)
          key [:genlCx (:gen (:genlCx t)) ::slices dir-key k]]
      (or (caches/lru-get lru key) (caches/lru-put! lru key (slices-of t dir-key k))))))

(defn- neighbours
  "The `dir-key` neighbours of `n` in relation `rel-key` of taxonomy state `t`: over its
  active edges, and for `genlCx` over the containment of literal times too
  (docs/taxonomy.md, \"The index of literal times\")."
  [t rel-key dir-key n]
  (let [stored (get (get (get t rel-key) dir-key) n #{})]
    (if (slices-ordered? t rel-key)
      (into stored (slice-steps t dir-key n))
      stored)))

(defn- held-at-gen
  "`(make)`, held under `k` and the `genlCx` generation in the closure cache of `t`."
  [t k make]
  (let [lru (:closure-lru t)
        k   (into [:genlCx (:gen (:genlCx t))] k)]
    (or (caches/lru-get lru k) (caches/lru-put! lru k (make)))))

(defn- walk-steps
  "`covering-steps`, held under the `genlCx` generation."
  [t dir-key k]
  (if-not (contains? (:slices t) k)
    #{}
    (held-at-gen t [::walk dir-key k]
                 #(covering-steps t (held-at-gen t [::blocked] (fn [] (blocked-index t))) dir-key k))))

(defn- walk-neighbours
  "`neighbours` for a walk to every context reached: of the steps between slices, only the
  ones `covering-steps` gives, which reach what the rest do."
  [t rel-key dir-key n]
  (let [stored (get (get (get t rel-key) dir-key) n #{})]
    (if (slices-ordered? t rel-key)
      (into stored (walk-steps t dir-key n))
      stored)))

(defn- context-nodes
  "The contexts of taxonomy state `t` that a `genlCx` step touches: the nodes of the active
  edges, and each slice another one contains or lies in."
  [t]
  (let [nodes (:nodes (:genlCx t))]
    (if (slices-ordered? t :genlCx)
      (into nodes (filter #(or (seq (walk-steps t :fwd %)) (seq (walk-steps t :rev %))))
            (keys (:slices t)))
      nodes)))

(defn- context-node?
  "Is `n` among `context-nodes`?"
  [t n]
  (or (contains? (:nodes (:genlCx t)) n)
      (and (slices-ordered? t :genlCx)
           (boolean (or (seq (walk-steps t :fwd n)) (seq (walk-steps t :rev n)))))))

(defn- slices-mutual?
  "Do two slices of taxonomy state `t` contain each other, their literal times having equal
  bounds?  Held under the `genlCx` generation."
  [t]
  (= :yes (held-at-gen t [::mutual]
                       #(if (some (fn [k] (some (fn [k2] (step-pair? t k2 k)) (walk-steps t :fwd k)))
                                  (keys (:slices t)))
                          :yes
                          :no))))

(defn- prune-depth
  "The depth potential a walk over `rel-key` prunes by, or nil when none holds: a
  `:loose?` relation's is unrepaired, and a step between slices raises no depth."
  [t rel-key]
  (let [rel (get t rel-key)]
    (when-not (or (:loose? rel) (slices-ordered? t rel-key)) (:depth rel))))

(defn- reachable?
  "Is `tgt` in the reflexive-transitive reach of `src` over adjacency map `adj`?  `depth`
  is the potential over the condensation and `scc` the component map
  (`strong-components`); a nil `depth`, a `:loose?` relation's, walks unpruned.  See
  docs/taxonomy.md, \"The closure is not materialized\"."
  ([src tgt adj depth] (reachable? src tgt adj depth nil))
  ([src tgt adj depth scc]
   (let [ctgt (get scc tgt)]
     (or (= src tgt)
         (and (some? ctgt) (= ctgt (get scc src)))
         (let [nbrs #(get adj %)
               hit? #(contains? % tgt)]
           (if (nil? depth)
             (walk-hits? src nbrs hit? nil)
             (let [dt (get depth tgt)]
               (and (some? dt)
                    (> (get depth src -1) dt)
                    (walk-hits? src nbrs
                                (fn [ns] (or (contains? ns tgt)
                                             (and (some? ctgt) (some #(= ctgt (get scc %)) ns))))
                                #(> (get depth % -1) dt))))))))))

(defn- reaches?
  "Does `src` reach `tgt` over relation `rel`: `reachable?` with the relation's adjacency,
  depth potential and components."
  [rel src tgt]
  (reachable? src tgt (:fwd rel) (when-not (:loose? rel) (:depth rel)) (:scc rel)))

(defn- reached-from?
  "`reachable?` answered by a walk down from `tgt` over the reverse adjacency `radj`,
  pruned by the same potential: a descendant not above `src`'s depth, outside `src`'s
  component, lies on no path from `src`.  A nil `depth` walks unpruned."
  [src tgt radj depth scc]
  (let [csrc (get scc src)]
    (or (= src tgt)
        (and (some? csrc) (= csrc (get scc tgt)))
        (let [ds    (get depth src)
              keep? #(when-some [d (get depth %)] (< (long d) (long ds)))]
          (and (or (nil? depth)
                   (and (some? ds) (> (long ds) (long (get depth tgt Long/MAX_VALUE)))))
               (walk-hits? tgt #(get radj %)
                           (fn [ns] (or (contains? ns src)
                                        (and (some? csrc) (some #(= csrc (get scc %)) ns))))
                           (when-not (nil? depth) keep?)))))))

(defn- adjacency [edges]
  (reduce (fn [m [a b]] (update m a (fnil conj #{}) b)) {} edges))

(defn closures
  "`{:edges :up :down}` for the set of `[sub super]` `edges`, every closure materialized
  from scratch: the reference implementation the on-demand `genls` / `specs` are tested
  against (docs/taxonomy.md, \"What a batch does to the depth potential\")."
  [edges]
  (let [nodes (into #{} (mapcat (fn [[a b]] [a b])) edges)
        adj   (adjacency edges)
        up    (into {} (map (fn [n] [n (reach n adj)])) nodes)
        down  (reduce (fn [m [n ups]]
                        (reduce (fn [m2 u] (update m2 u (fnil conj #{}) n)) m ups))
                      {} up)]
    {:edges (set edges) :up up :down down}))

;; A relation's fields: docs/taxonomy.md, "The closures are derived state".
(defn- empty-relation []
  {:dirty #{} :edges #{} :edge-ctxs {}
   :fwd {} :rev {} :nodes #{} :depth {} :scc {} :scc-members {} :gen 0
   :moves (sorted-map) :move-gen {} :shrinks (sorted-map) :shrink-gen {}
   :grows (sorted-map) :grow-gen {}})

;; The equality section below owns the partition; `create-taxonomy` names it here.
(defn- empty-equality []
  {:support {} :handles #{} :handle-edge {} :out #{} :edges #{} :edge-idx {} :edge-prefs {}
   :class {} :members {}})

(def closure-memo-limit
  "The most closure terms a taxonomy's closure cache holds in any KB: one per 256 bytes
  of the JVM's maximum heap.  `closure-bound` scales it to one taxonomy."
  (quot (.maxMemory (Runtime/getRuntime)) 256))

(def ^:private closure-terms-per-node
  "Closure terms a taxonomy's cache holds per node of its `genl` and `genlCx` relations."
  256)

(def ^:private closure-terms-floor
  "The fewest closure terms a taxonomy's cache holds, however few nodes it has."
  65536)

(defn- relation-nodes
  "How many nodes taxonomy state `t`'s `genl` and `genlCx` relations hold."
  ^long [t]
  (+ (count (get-in t [:genl :nodes])) (count (get-in t [:genlCx :nodes]))))

(defn- closure-bound
  "The weight a closure cache over `nodes` relation nodes holds before it evicts the
  least recently used: `closure-terms-per-node` a node, at least `closure-terms-floor`
  and at most `closure-memo-limit`, through the cache profile."
  [^long nodes]
  (caches/limit-of :taxonomy-closures
                   (min closure-memo-limit
                        (max closure-terms-floor (* closure-terms-per-node nodes)))))

(defn- closure-lru
  "A taxonomy's empty closure cache over taxonomy state `t`: weighted by the terms each
  closure holds (a closure needs set by its contexts, a flag by one), and bounded by
  `closure-bound` over the node count in `:nodes`, which `create-taxonomy`'s watch
  keeps current."
  ([] (closure-lru nil))
  ([t]
   (let [nodes (java.util.concurrent.atomic.AtomicLong. (relation-nodes t))]
     (assoc (caches/weighted-lru #(closure-bound (.get nodes))
                                 (fn [v] (inc (if (coll? v) (count v) 0))))
            :nodes nodes
            ;; [built from parents, fell back to a walk] (`stored-closure-of`)
            :walks (java.util.concurrent.atomic.AtomicLongArray. 2)))))

(defn- private-index
  "An empty in-memory index store, holding the supporter families of a raw taxonomy."
  []
  (kv/->KvIndexStore (mem/->MemoryKvBackend (atom {}))))

(def supporter-cache-limit
  "How many entries the supporter cache (`:supporters`) holds, keys and handles together,
  before it is cleared wholesale: the shipped default the cache profile scales."
  1000000)

(def ^:private empty-supporters
  "The supporter cache with nothing held: `{:by-key {k {handle ctx}} :by-handle {handle
  #{k}}}`."
  {:by-key {} :by-handle {}})

(defn- supporters-of
  "Taxonomy key `k`'s stored supporters in taxonomy state `t`, as `{handle ctx}`: the
  cache's entry, else the supporter family."
  [t k]
  (or (get-in t [:supporters :by-key k]) (reads/as-stored-supporters-global (:index t) k)))

(defn- keys-of
  "The taxonomy keys stored handle `h` installs, as a set: the cache's entry, else the
  supporter family."
  [t h]
  (or (get-in t [:supporters :by-handle h]) (reads/as-stored-installed-keys (:index t) h)))

(defn- hold
  "`t` with `v` cached as `side`'s (`:by-key` or `:by-handle`) entry for `k`, the cache
  cleared first when it holds the cache profile's bound on `supporter-cache-limit`."
  [t side k v]
  (let [c (:supporters t)
        c (if (>= (+ (count (:by-key c)) (count (:by-handle c)))
                  (long (caches/limit-of :taxonomy-supporters supporter-cache-limit)))
            empty-supporters
            c)]
    (assoc t :supporters (assoc-in c [side k] v))))

(defn- held-supporters
  "`[t' sup]`: key `k`'s supporters read through the cache, with `t'` holding them."
  [t k]
  (let [sup (supporters-of t k)]
    [(cond-> t (not (contains? (get-in t [:supporters :by-key]) k)) (hold :by-key k sup)) sup]))

(defn- held-keys
  "`[t' ks]`: the keys handle `h` installs read through the cache, with `t'` holding a
  non-empty answer."
  [t h]
  (if-let [ks (get-in t [:supporters :by-handle h])]
    [t ks]
    (let [ks (reads/as-stored-installed-keys (:index t) h)]
      [(cond-> t (seq ks) (hold :by-handle h ks)) ks])))

(defn- drop-held
  "`t` with the cached entries for key `k` and handle `h` dropped: a writer's post moved
  them."
  [t k h]
  (-> t
      (update-in [:supporters :by-key] dissoc k)
      (update-in [:supporters :by-handle] dissoc h)))

(defn supporters
  "Taxonomy key `k`'s stored supporters, believed or not, as `{handle ctx}`: `k` is
  `[:genl a b]`, `[:genlCx a b]` or a flat-cache key (`[:disjoint #{a b}]`, `[:prop kind
  pred]`, …)."
  [tax k]
  (supporters-of @tax k))

(defn create-taxonomy
  "A KB's taxonomy: one atom holding the cached relations, plus a watch bumping `clock`,
  the KB's change clock (`observe/note-change`), on every write; with no `clock`, one of
  its own.  `:clock` holds it.  `detached-copy` carries no watch.  The side atoms need
  none (docs/taxonomy.md, \"Side atoms, probe copies and symmetric entries\")."
  ([] (create-taxonomy (observe/new-clock)))
  ([clock]
   (doto
    (atom {:genl (empty-relation) :genlCx (empty-relation)
           :equality (empty-equality)
           :disjoint #{} :disjoint-index {} :disjoint-metatypes #{} :metatype-members {}
           :diachronic-index {}
           :sibling-disjoint #{} :sib-exception-index {}
           :covers {} :cover-parts {} :partitions #{}
           :props {} :compound-targets #{}
           :rewrite-view-consumers {:gen 0 :antecedents #{} :watched #{}}
           :inverse {} :negates {} :genl-inverse-down {} :genl-inverse-up {} :functional-in-arg {} :commuting {} :meet {} :distinct {} :extents {} :slices {} :slice-decls {} :slice-orders {} :slice-loops {} :slice-loops-owed? false :slice-held {} :slice-apart {} :slice-moved #{} :slice-was nil
           :cache-dirty #{} :cache-ctxs {}
           :supporters empty-supporters
           :genl-kind (atom {})
           ;; the supporter families' index store (`post!`), private to a raw taxonomy
           :index (private-index) :raw? true
           ;; the KB's callbacks (`install-supporter-visibility!`); nil in a raw taxonomy
           :supporter-filter-active? nil :supporter-visible? nil
           :network-filter-active? nil :network-visible? nil :supporter-reaches? nil
           :edge-visible? nil :network-edge-visible? nil :supporter-sentence nil
           ;; how many times `clear-relations!` rebuilt the relations, whose `:gen`s it
           ;; restarts at 0 (`relation-epoch`)
           :epoch 0
           ;; oriented schematic rewrite rules (docs/equality.md): `:rewrite-support` by equation handle, `:rewrite-active` the believed subset `refresh-beliefs` keeps in sync
           :rewrite-support {} :rewrite-active {}
           ;; the side atoms: docs/taxonomy.md, "Side atoms, probe copies and symmetric entries"
           :closure-memo (caches/tallied (atom {}) [:T7])
           :closure-lru (closure-lru)
           ;; the content-ordered rewrite rules (`rewrite-rules`), keyed by the map object they sorted
           :rewrite-order (atom nil)
           :clock clock})
     ;; the value a write replaces is also the open write record's value for this atom,
     ;; the first time a write since the record opened replaces one (`before-copy`)
     (add-watch ::change (fn [_ r old new]
                           (observe/note-change clock)
                           (when-let [^java.util.concurrent.atomic.AtomicLong n
                                      (:nodes (:closure-lru new))]
                             (.set n (relation-nodes new)))
                           (when observe/*write-record* (observe/record-of r (constantly old))))))))

(def ^:dynamic *edge-stage*
  "True while a read answers for a `genlCx` supporter: inside the scoped `genlCx` walk,
  whose supporter callbacks bind it (`install-supporter-visibility!`), and inside
  `exc/staged`'s read of one.  Such a read takes its excepts and defeats from
  `context-up-global` (docs/nmtms.md)."
  false)

(defn install-supporter-visibility!
  "Install the KB-owned visibility callbacks on `tax`.  `active?` is the O(1) whole-KB
  presence check: falsy while no `except` or placed `defeat` is stored, else truthy, and
  then the stored target entries, a seq of `[key #{target-handle …}]` (a bare truthy value
  means every relation).  `reaches?` answers whether a supporter of the relation being read
  rests on a target, given the entries, a `supporter-summary` and whether placed defeats
  count (they do not for `genlCx`).  `visible?` answers whether one stored supporter
  handle is IN and hidden by no except or defeat at one reader context.  `network-active?` and
  `network-visible?` read the network and stored `except`s alone (`*network-belief*`).
  `sentence-of` answers the sentence a supporter handle states, for `most-general-of`."
  ([tax active? visible?] (install-supporter-visibility! tax active? visible? active? visible? nil nil))
  ([tax active? visible? network-active? network-visible? reaches? sentence-of]
   (let [at-edge (fn [f] (fn [handle context] (binding [*edge-stage* true] (f handle context))))]
     (swap! tax assoc :supporter-filter-active? active? :supporter-visible? visible?
            :network-filter-active? network-active? :network-visible? network-visible?
            :edge-visible? (at-edge visible?) :network-edge-visible? (at-edge network-visible?)
            :supporter-reaches? reaches? :supporter-sentence sentence-of))
   tax))

(defn install-index!
  "Install the KB's index store on `tax`: the supporter families are posted to it and
  read from it, and `census-in` reads the contexts that state a supporter there."
  [tax index]
  (swap! tax assoc :index index :raw? false)
  tax)

(defn before-copy
  "The value `tax` held when the open write record first recorded it, or its value now
  when the record holds none, in a fresh atom with side caches of its own and no watch,
  as `detached-copy` builds them: the taxonomy of `kb/prior-kb`, which installs its
  index store and callbacks."
  [tax]
  (let [t (or (observe/recorded tax) @tax)]
    (atom (assoc t :closure-memo (atom {}) :closure-lru (closure-lru t) :rewrite-order (atom nil)))))

(defn detached-copy
  "The current taxonomy state in a fresh atom, for a what-if probe: mutate the copy and
  the real taxonomy never learns it.  `:closure-memo`, `:closure-lru`, `:rewrite-order` and
  `:genl-kind` are the copy's own, and `:index` is a fork of the original's (`mount/fork-families`).
  See docs/taxonomy.md, \"Side atoms, probe copies and symmetric entries\"."
  [tax]
  (let [t @tax]
    (atom (assoc t :index (mount/fork-families (:index t))
                 :closure-memo (atom {}) :closure-lru (closure-lru t) :rewrite-order (atom nil)
                 :genl-kind (atom @(:genl-kind t))))))

;; ---- on-demand closures, memoized per generation ------------------------
;; docs/taxonomy.md, "The closure is not materialized".

(defn- reach-by-parents
  "The up-closure of `node`, built from its parents' closures over the condensation `scc`:
  `held` reads a built closure by component representative and `hold!` stores one.  nil
  when a unit returns to the stack top still waiting on a parent (a cycle `scc` does not
  name) or a parent's closure was evicted.  A non-nil transducer `xf` makes each answer
  the union of what `xf` makes of the closure's terms (`genls-global-union`).  `walk`,
  when given, answers a unit with two or more parents not yet built."
  [node adj scc held hold! xf walk]
  (let [unit    #(get scc % %)
        members (fn [u] (if (contains? scc u)
                          (reach u (fn [x] (filter #(= u (get scc %)) (adj x))))
                          #{u}))
        parents (fn [ms u] (into #{} (comp (mapcat adj) (map unit) (remove #(= u %))) ms))]
    (loop [stack (list (unit node)), built (transient {}), entered (transient #{})]
      (if-let [u (first stack)]
        (if (get built u)
          (recur (rest stack) built entered)
          (let [ms      (members u)
                ps      (parents ms u)
                pending (remove #(or (get built %) (held %)) ps)]
            (cond
              (and (seq pending) (get entered u)) nil
              (and (seq pending) walk (next ps))
              (let [cl (walk u)]
                (hold! u cl)
                (recur (rest stack) (assoc! built u cl) entered))
              (seq pending) (recur (into stack pending) built (conj! entered u))
              :else
              (let [pcs (mapv #(or (get built %) (held %)) ps)]
                (when (every? some? pcs)
                  (let [big (reduce (fn [a b] (if (> (count b) (count a)) b a)) #{} pcs)
                        ms  (if xf (sequence xf ms) ms)
                        ;; an empty answer adds nothing, and skipping it keeps an answer
                        ;; with nothing new identical to its parent's
                        cl  (reduce (fn [acc c] (if (or (identical? c big) (empty? c)) acc (into acc c)))
                                    big pcs)
                        cl  (if (seq ms) (into cl ms) cl)]
                    (hold! u cl)
                    (recur (rest stack) (assoc! built u cl) entered)))))))
        (get built (unit node))))))

(defn- stored-closure-of
  "The reflexive-transitive reach of `node` in relation `rel-key`, direction
  `dir-key` (`:fwd` up, `:rev` down), memoized per generation in the taxonomy's weighted
  LRU.  `tax` is the taxonomy atom.

  An up-closure is built from its parents' (`reach-by-parents`) and held under the
  representative of `node`'s component; a down-closure is walked."
  [tax rel-key dir-key node]
  (let [t    @tax
        rel  (get t rel-key)
        lru  (:closure-lru t)
        key  (fn [n] [rel-key (:gen rel) dir-key n])
        plain? (not (slices-ordered? t rel-key))
        adj  (if plain? #(get (dir-key rel) %) #(walk-neighbours t rel-key dir-key %))
        up?  (= dir-key :fwd)
        node (if up? (get (:scc rel) node node) node)]
    (or (caches/lru-get lru (key node))
        (let [t0 (System/nanoTime)
              ^java.util.concurrent.atomic.AtomicLongArray walks (:walks lru)
              v  (or (when (and up? plain?)
                       (let [v (reach-by-parents node adj (:scc rel)
                                                 #(caches/lru-get lru (key %))
                                                 #(caches/lru-put! lru (key %1) %2)
                                                 nil #(reach % adj))]
                         (when walks (.incrementAndGet walks (if v 0 1)))
                         v))
                     (caches/lru-put! lru (key node) (reach node adj)))]
          (caches/spent (:tally lru) t0)
          (caches/compare-retired (:tally lru) [rel-key dir-key node] (:gen rel) v)
          v))))

(def ^:private root-cx sx/root-context)

(defn root-context?
  "Is `c` CxUniverse, the context every other context sees with no stored edge?  See
  docs/contexts.md, \"CxUniverse is the implicit root\"."
  [c]
  (= c root-cx))

(defn- rooted?
  "Does `c` see CxUniverse through the implicit edge: `c` is neither CxUniverse nor a query
  context (`nm/query-contexts`), `CxNothing` reading nothing at all?"
  [c]
  (not (or (root-context? c) (nm/query-context? c))))

(defn- reachable-in?
  "Does `src` reach `tgt` over relation `rel-key`'s active edges (`reachable?`)?  A
  `:loose?` relation walks unpruned."
  [tax rel-key src tgt]
  (let [t @tax]
    (if (slices-ordered? t rel-key)
      (let [scc (:scc (get t rel-key))]
        (or (= src tgt)
            (and (contains? scc tgt) (= (get scc tgt) (get scc src)))
            (step-pair? t src tgt)
            (walk-hits? src #(walk-neighbours t rel-key :fwd %) #(contains? % tgt) nil)))
      (reaches? (get t rel-key) src tgt))))

(defn- implicit-reach?
  "Does context `k` reach context `y` through the implicit edge: `k` is not CxUniverse,
  and `y` is CxUniverse or a context CxUniverse reaches over stored edges?"
  [tax k y]
  (and (rooted? k) (reachable-in? tax :genlCx root-cx y)))

(defn- with-root-parents
  "Context `c`'s parents `ps` over one `genlCx` edge, with the implicit edge to CxUniverse
  added for every context other than CxUniverse: the parent read every upward walk of
  the context relation takes."
  [c ps]
  (if (rooted? c) (conj (set ps) root-cx) ps))

(defn- with-root
  "`closure`, `node`'s stored `genlCx` closure in direction `dir-key`, with the implicit
  edges added, memoized under the relation's generation.  Up: a node other than
  CxUniverse gains `up`, CxUniverse's closure (a thunk).  Down: CxUniverse and a context
  it reaches gain every context node of the relation.  A map scope is not memoized."
  [tax dir-key node scope closure up]
  (let [t   @tax
        rel (:genlCx t)
        lru (:closure-lru t)
        k   [:genlCx (:gen rel) ::rooted dir-key node scope]
        held (fn [make] (if (map? scope)
                          (make)
                          (or (caches/lru-get lru k) (caches/lru-put! lru k (make)))))]
    (if (= dir-key :fwd)
      (if (or (not (rooted? node)) (contains? closure root-cx))
        closure
        (held #(into closure (up))))
      (if-not (reachable-in? tax :genlCx root-cx node)
        closure
        (held #(into closure (context-nodes t)))))))

(defn- closure-of
  "`stored-closure-of`, with `genlCx`'s implicit edges to CxUniverse added (`with-root`)."
  [tax rel-key dir-key node]
  (let [v (stored-closure-of tax rel-key dir-key node)]
    (if (= rel-key :genlCx)
      (with-root tax dir-key node nil v #(stored-closure-of tax :genlCx :fwd root-cx))
      v)))

(defn held-closure-size
  "The size of `stored-closure-of`'s answer for `node`, read without a walk: 1 when no
  active edge leaves `node` in direction `dir-key`, else the size of the closure the cache
  holds under the relation's generation, else nil."
  [tax rel-key dir-key node]
  (let [t   @tax
        rel (get t rel-key)]
    (if (empty? (walk-neighbours t rel-key dir-key node))
      1
      (some-> (caches/lru-peek (:closure-lru t)
                               [rel-key (:gen rel) dir-key
                                (if (= dir-key :fwd) (get (:scc rel) node node) node)])
              count))))

(defn active-edge-count
  "How many active edges relation `rel-key` holds.  One more bounds the size of every
  closure in it."
  [tax rel-key]
  (count (:edges (get @tax rel-key))))

;; ---- scoped reads: the visibility filter over the same closures ----------
;; docs/taxonomy.md, "Reads are scoped by the asking context".

(def edge-installing-functors
  "The functors of the sentences `installed-edges` reads a `genl` edge off."
  '#{genl covering separating partition})

(def ^:private flat-functors
  "The functors whose declarations the flat caches record, read off their storage in
  `vaelii.impl.predicates`: every property, mark, keyed pair other than equality, cover,
  per-position and commuting declaration. Compound rewrites contribute their presence
  cache beside the atomic equality partition. A disjoint metatype's members are stated under
  the metatype, which is data, so `census-functors` adds those."
  (into '#{rewriteOf} (comp (filter (fn [[_ spec]]
                                      (let [[kind target] (:storage spec)]
                                        (and (contains? #{:prop :mark :keyed-pair :cover :pred-position
                                                          :pred-commuting}
                                                        kind)
                                             (not= :equality target)))))
                            (map first))
        pr/entries))

(defn- census-functors
  "The functors whose stored facts state a supporter of `rel-key`: `:genl`, `:genlCx`, or
  `:flat` for the flat caches, whose functors include each disjoint metatype with a member."
  [t rel-key]
  (case rel-key
    :genl   edge-installing-functors
    :genlCx '#{genlCx}
    :flat   (into flat-functors (keys (:metatype-members t)))))

(defn- of-relation?
  "Does taxonomy key `k` belong to `rel-key`: `:genl`, `:genlCx`, or `:flat` for every
  flat-cache key (`kv/key-relation`)?"
  [rel-key k]
  (= rel-key (kv/key-relation k)))

(defn- raw-supporters
  "`{k {handle ctx}}` for every key of `rel-key` with a stored supporter in a raw
  taxonomy's private store: a walk of the store (`reads/as-stored-supporter-map`)."
  [t rel-key]
  (into {} (filter #(of-relation? rel-key (key %))) (reads/as-stored-supporter-map (:index t))))

(defn- support-census
  "The contexts every stored supporter of `rel-key` is stated in, nil excluded: the census
  of a raw taxonomy, whose store holds no predicate extent."
  [t rel-key]
  (into #{} (comp (mapcat vals) (remove nil?)) (vals (raw-supporters t rel-key))))

(defn- extent-handles
  "Every stored handle of a fact of one of the functors `fs`, either polarity."
  [t fs]
  (into #{} (mapcat #(reads/as-stored-with-functor (:index t) %)) fs))

(defn- relation-supporters
  "Every handle stored as a supporter of a `rel-key` key (`of-relation?`): a raw
  taxonomy's walk, else the handles of `census-functors`' facts that install one."
  [t rel-key]
  (if (:raw? t)
    (into #{} (mapcat (comp keys val)) (raw-supporters t rel-key))
    (into #{} (filter (fn [h] (some #(of-relation? rel-key %) (keys-of t h))))
          (extent-handles t (census-functors t rel-key)))))

(defn- supporter-total
  "How many stored facts state a supporter of `rel-key`, a count that moves whenever a
  supporter is stored or removed: one count read per `census-functors` functor, which
  counts either polarity, or a raw taxonomy's walk."
  [t rel-key]
  (if (:raw? t)
    (transduce (map (comp count val)) + 0 (raw-supporters t rel-key))
    (transduce (map #(reads/stored-count-with-functor (:index t) %)) + 0
               (census-functors t rel-key))))

(defn- supporter-summary
  "What the reach callback reads of `rel-key`'s stored supporters
  (`install-supporter-visibility!`): `:rel`, `rel-key`; `:supports?`, whether a handle is one; `:count`, a
  count of them (`supporter-total`); `:handles`, a thunk answering every one."
  [t rel-key]
  {:rel       rel-key
   :supports? (let [of? (if (slices-ordered? t rel-key)
                          #(or (of-relation? rel-key %) (contains? #{:extent :slice-order} (nth % 0)))
                          #(of-relation? rel-key %))]
                (fn [h] (boolean (some of? (keys-of t h)))))
   :count     (cond-> (supporter-total t rel-key)
                (slices-ordered? t rel-key)
                (+ (transduce (map #(reads/stored-count-with-functor (:index t) %)) + 0
                              '[natFormula contextArgSubrelation])))
   :handles   (fn [] (cond-> (relation-supporters t rel-key)
                       (slices-ordered? t rel-key)
                       (into (concat (for [[k es] (:slices t), e es, h (keys (supporters-of t [:extent k e]))] h)
                                     (for [[f ds] (:slice-orders t), d ds, h (keys (supporters-of t [:slice-order f d]))] h)))))})

(defn context-supporters
  "What an `except` read needs of the facts the `genlCx` relation rests on
  (`supporter-summary`): each stored `genlCx` edge and, while an order places slices, each
  slice's `natFormula` map and each declaration."
  [tax]
  (supporter-summary @tax :genlCx))

(defn- census-in
  "`[in all?]`: the contexts of the set `ctxs` that state a supporter of `rel-key`
  (`census-functors`), and whether `ctxs` holds every context that states one: read from
  the predicate extents of the installed index store, a superset of the believed
  supporters' contexts, or a raw taxonomy's `support-census`."
  [t rel-key ctxs]
  (let [idx (:index t)
        fs  (census-functors t rel-key)]
    (if-some [per (when-not (:raw? t)
                    (let [seen (mapv #(reads/as-stored-contexts-with-functor idx % ctxs) fs)]
                      (when (every? some? seen) seen)))]
      [(into #{} (mapcat first) per)
       (every? (fn [[s n]] (= (count s) n)) per)]
      (let [all (support-census t rel-key)
            in  (into #{} (filter #(contains? ctxs %)) all)]
        [in (= (count in) (count all))]))))

(defn- census-among
  "The contexts of the set `ctxs` that state a supporter of `rel-key` (`census-in`), or nil
  when `ctxs` holds every context that states one."
  [t rel-key ctxs]
  (let [[in all?] (census-in t rel-key ctxs)]
    (when-not all? in)))

(defn- scoped-context?
  "A concrete context to scope by — a symbol that is not a `?var`.  nil and `'?ctx`
  both mean unscoped."
  [context]
  (and (symbol? context) (not (.startsWith (name context) "?"))))

(def own-reading
  "The `context` argument of a read that names no context: it reads each supporter at the
  context it is stored in (`own-scope`), as `believed?` with no context reads a handle."
  ::own)

(defn own-reading?
  "Is `context` `own-reading`?"
  [context]
  (identical? own-reading context))

(def ^:dynamic *visible-neighbours-cache*
  "An atom a read-only pass over a still taxonomy binds, holding the scoped walks'
  filtered neighbours and the pass's `pass-held` reads; nil off such a pass.  See
  docs/taxonomy.md, \"Side atoms, probe copies and symmetric entries\"."
  nil)

(defn with-neighbours
  "Run `f` with `nc`, an atom, as the scoped walks' neighbour cache
  (`*visible-neighbours-cache*`) when none is bound: for a caller that asks many scoped
  walks over a taxonomy and a belief that hold still for as long as it keeps `nc`."
  [nc f]
  (if *visible-neighbours-cache*
    (f)
    (binding [*visible-neighbours-cache* nc] (f))))

(defn pass-held
  "`(read)`, held under `k` in the reading pass's neighbour cache
  (`*visible-neighbours-cache*`) when one is bound: the pass holds the taxonomy, belief
  and the stored records still, so `k` need name only what the read is asked of and the
  dynamic readings it depends on (`*network-belief*`, `*search*`).  A nil or false
  answer is held as any other."
  [k read]
  (if-let [nc *visible-neighbours-cache*]
    (if-let [e (find @nc k)]
      (val e)
      (caches/held-if-settled read #(do (swap! nc assoc k %) %)))
    (read)))

;; `relation-scope` and `context-up` call each other: a scoped read of a relation other
;; than `genlCx` takes the reader's exception-filtered ancestor set.  `context-down` calls
;; `sees?` above its definition.
(declare context-up sees?)

(def ^:dynamic *network-belief*
  "True while a firing's witness search reads the scoped closures (`chain`'s placement):
  a supporter is read at its network label and through the stored `except`s, and no
  placed `defeat` is read (`:network-filter-active?`, `:network-visible?`).  The mark
  entries `res/entries-at` reads are the exception: it binds this false, so a mark's
  placed defeats apply there.  The scope key carries the callback it reads, so the two
  readings never share a memo entry."
  false)

(def ^:dynamic *search*
  "nil outside a second-route search (`exc/route-answer`), else `:withdrawn` while the
  search answers a withdrawal read (`exc/withdrawn-fn`) and `:belief` while it answers a
  belief read.  A scope that reads supporter belief carries the value in its key, as the
  effective ancestor set does, so a walk inside a search and one outside it never share a
  memo entry."
  nil)

(defn- entries-fn
  "The whole-KB presence-check callback the reading in force reads (`*network-belief*`)."
  [t]
  (if *network-belief* (:network-filter-active? t) (:supporter-filter-active? t)))

(defn- visible-fn
  "The supporter callback the reading in force reads (`*network-belief*`), for `rel-key`:
  a `genlCx` supporter's binds `*edge-stage*`."
  ([t] (visible-fn t nil))
  ([t rel-key]
   (if (= rel-key :genlCx)
     (if *network-belief* (:network-edge-visible? t) (:edge-visible? t))
     (if *network-belief* (:network-visible? t) (:supporter-visible? t)))))

(defn- supporter-filter-active?
  "Does this KB currently need supporter-level filtering anywhere?  This is the whole-KB
  presence check: true once any `except`, or for a reader's belief any placed `defeat`, is
  stored, whatever it targets."
  [t]
  (boolean (when-let [active? (entries-fn t)] (active?))))

(defn- targets-supporter?
  "Is a target of an entry of `entries` a supporter in `sups` (`supporter-summary`)?  The reach
  callback of a taxonomy with none installed (`install-supporter-visibility!`), which
  reads every entry whatever `_defeats?`.  An entry's targets may be a delay."
  [entries sups _defeats?]
  (boolean (some (fn [e] (some (:supports? sups) (force (val e)))) entries)))

(defn- relation-filter-active?
  "Does a scoped read of `rel-key` need supporter-level exception filtering: does some
  supporter of it, or of `genlCx`, rest on the target of a stored `except` or placed
  `defeat` (the reach callback, `install-supporter-visibility!`)?  Memoized per relation
  and reading in the closure memo, keyed by the change clock and both relations'
  generations.  See docs/taxonomy.md, \"Reads are scoped by the asking context\"."
  [t rel-key]
  (when-let [active? (entries-fn t)]
    (let [cx     (:genlCx t)
          rel    (get t rel-key)
          slot   (if *network-belief* :filter-active-network :filter-active)
          under  [(observe/change-clock (:clock t)) (:gen cx) (:gen rel)]
          memo   (:closure-memo t)
          tl     (caches/tally-of memo :T7)
          cached (get-in @memo [rel-key slot])]
      ;; the clock and generations are read before the excepts and defeats: a hit reads no index
      (if (= under (:read-under cached))
        (do (caches/hit tl) (:active? cached))
        (when-let [entries (active?)]
          (if-not (sequential? entries)
            true
            (let [reach    (or (:supporter-reaches? t) targets-supporter?)
                  cx-sups  (supporter-summary t :genlCx)
                  rel-sups (when (not= rel-key :genlCx) (supporter-summary t rel-key))
                  active (caches/recomputed
                          tl (boolean (or (reach entries cx-sups false)
                                          (and rel-sups (reach entries rel-sups true)))))]
              (when cached (caches/compared tl (= active (:active? cached))))
              (swap! memo (fn [mm]
                            (let [e (get mm rel-key)
                                  e (if (= (:gen rel) (:gen e)) e {:gen (:gen rel) :fwd {} :rev {}})]
                              (assoc mm rel-key (assoc e slot {:read-under under :active? active})))))
              active)))))))

(defn context-filter-active?
  "Does an `except` reach a `genlCx` supporter (`relation-filter-active?`)?  While none
  does, every context's scoped ancestor set (`context-up`) is its unscoped one
  (`context-up-global`)."
  [tax]
  (boolean (relation-filter-active? @tax :genlCx)))

(defn context-supporter?
  "Does stored handle `h` install a `genlCx` edge?"
  [tax h]
  (boolean (some #(of-relation? :genlCx %) (keys-of @tax h))))

(defn- scope-admits-supporter?
  "Does `scope` admit supporter `[handle context]`?

  `scope` is the exception-aware map every caller builds: the visible-context set (nil
  means every asserting context), the concrete reader, and the KB-owned supporter
  predicate."
  [{:keys [contexts context supporter-visible?]} handle supporter-context]
  (and (or (nil? supporter-context)
           (nil? contexts)
           (contains? contexts supporter-context))
       (if (own-reading? context)
         (or (nil? supporter-context) (supporter-visible? handle supporter-context))
         (supporter-visible? handle context))))

(defn- own-scope
  "The scope of `own-reading` over `rel-key`: every asserting context, each supporter read
  at its own (`scope-admits-supporter?`).  nil while no `except` or placed `defeat`
  reaches the relation (`relation-filter-active?`)."
  [tax rel-key]
  (let [t @tax]
    (when (relation-filter-active? t rel-key)
      {:contexts nil
       :context own-reading
       :supporter-visible? (visible-fn t rel-key)
       :search *search*
       :clock (observe/change-clock (:clock t))})))

(defn visible-ctxs
  "`up(K) ∩ ctxs` for relation `rel-key` — the supporting contexts `context` can
  see — or nil when the scoped answer could not differ from the global one: the ancestor
  set from the closure cache, then `census-among`.  Memoized per context in the closure
  memo under the relation's generation, keyed by the change clock and the `genlCx`
  generation, as `context-down` is: the census reads stored extents, which move only at a
  write."
  [tax rel-key context]
  (when (scoped-context? context)
    (let [t     @tax
          gen   (:gen (get t rel-key))
          under [(observe/change-clock (:clock t)) (:gen (:genlCx t))]
          memo  (:closure-memo t)
          m     @memo
          cur   (when (= gen (get-in m [rel-key :gen])) (get m rel-key))
          vis   (:visible cur)
          tl    (caches/tally-of memo :T7)]
      (if-some [hit (when (= under (:read-under vis)) (find (:by-ctx vis) context))]
        (do (caches/hit tl) (val hit))
        (caches/held-if-settled
         #(caches/recomputed tl (census-among t rel-key (closure-of tax :genlCx :fwd context)))
         (fn [s]
           (swap! memo
                  (fn [mm]
                    (let [e   (get mm rel-key)
                          e   (if (= gen (:gen e)) e {:gen gen :fwd {} :rev {}})
                          vis (:visible e)
                          vis (if (= under (:read-under vis)) vis {:read-under under :by-ctx {}})]
                      (assoc mm rel-key (assoc e :visible (assoc-in vis [:by-ctx context] s))))))
           s))))))

(defn- relation-scope
  "The scoped-read key for `rel-key` from `context`, or nil for the global fast path.
  With no `except` reaching the relation (`relation-filter-active?`) this is
  `visible-ctxs`'s set/nil answer.  Otherwise a map holding the reader's
  exception-filtered ancestor set, the concrete reader, the reading (`*network-belief*`'s
  callback, `*search*`) and the change clock.  Held for a reading pass (`pass-held`)."
  [tax rel-key context]
  (if (own-reading? context)
    (own-scope tax rel-key)
    (when (scoped-context? context)
      (pass-held
       [::scope rel-key context *network-belief* *search*]
       #(let [t   @tax
              active? (relation-filter-active? t rel-key)
              vis (cond
                    ;; genlCx is never scoped by assertion context, only by its excepts
                    (= rel-key :genlCx) nil
                    ;; the scope carries the reader, so `up(K)` filters as `up(K) ∩ ctxs` does
                    active?             (context-up tax context)
                    :else               (visible-ctxs tax rel-key context))]
          (if active?
            {:contexts vis
             :context context
             :supporter-visible? (visible-fn t rel-key)
             :search *search*
             :clock (observe/change-clock (:clock t))}
            vis))))))

(defn read-scope
  "The scope a read of `rel-key` from `context` walks under (`relation-scope`), as a key:
  a walk's answer is a function of the scope and not of the context, so two contexts
  whose scopes are equal read one answer."
  [tax rel-key context]
  (relation-scope tax rel-key context))

(defn- ctxs-visible?
  "Does the supporting-context set `cs` reach a reader whose visible set is `visq`
  (a set, or a predicate built from one)?  nil in `cs` is a supporter with no
  recorded context and constrains everywhere."
  [cs visq]
  (boolean (some (fn [c] (or (nil? c) (visq c))) cs)))

(defn- slice-step-supporters
  "What the step from the slice `a` up to the slice `b` rests on, as `[handle ctx]` pairs:
  a `natFormula` fact naming each, and one declaration that orders the two.  Each is the
  least in content order among those a reader with `scope` can use; nil when one has none.
  A declaration orders two slices for every reader, whichever context states it, so only an
  `except` or a defeat keeps one from a reader."
  [t a b scope]
  (let [own? (and (map? scope) (own-reading? (:context scope)))
        ok?  (cond (map? scope) #(scope-admits-supporter? scope %1 %2)
                   (nil? scope) (constantly true)
                   :else        (fn [_ c] (or (nil? c) (scope c))))
        pick (fn [k ok?]
               (first (nm/sort-by-content-key (fn [[_ c]] (nm/print-key c)) compare
                                              (filterv (fn [[h c]] (ok? h c)) (supporters-of t k)))))]
    (first
     (for [ea      (nm/sort-by-content-key nm/print-key compare (get-in t [:slices a]))
           [pos r] (nm/sort-by-content-key nm/print-key compare (get-in t [:slice-orders (first ea)]))
           :when   (< (long pos) (count ea))
           eb      (nm/sort-by-content-key nm/print-key compare (get-in t [:slices b]))
           :when   (and (= (extent-key ea pos) (extent-key eb pos))
                        (te/bounds (nth ea pos)) (te/bounds (nth eb pos))
                        (contains? (set (te/containing (te/add nil b (nth eb pos)) (nth ea pos))) b)
                        (orders-times? r (nth ea pos) (nth eb pos)))
           :let    [hs [(pick [:extent a ea] ok?) (pick [:extent b eb] ok?)
                        (pick [:slice-order (first ea) [pos r]] (if own? ok? (fn [h _] (ok? h nil))))]]
           :when   (every? some? hs)]
       hs))))

(defn- slice-step-visible?
  "Does the filter `scope` admit the step from the slice `a` up to the slice `b`: a
  `natFormula` fact naming each, and a declaration ordering them?"
  [t scope a b]
  (some? (slice-step-supporters t a b scope)))

(defn- visible-neighbours
  "The `dir-key` neighbours of `n` in relation `rel-key` of taxonomy state `t` over an
  edge some supporter makes effective in `scope`: the scoped walk's adjacency.  `:fwd`
  n→x is edge [n x], `:rev` n→x is edge [x n].  Held per pass in the neighbour cache,
  keyed with `rel-key` since one pass scopes `:genl` and `:genlCx`; an empty answer is
  held as `[]`.  A map scope reads each edge's stored supporters (`supporters-of`)."
  [t rel-key dir-key scope n]
  (let [nc *visible-neighbours-cache*
        k  (when nc [rel-key dir-key scope n])]
    (or (when nc (get @nc k))
        (let [rel     (get t rel-key)
              ectxs   (:edge-ctxs rel)
              e-of    (if (= dir-key :fwd) (fn [x] [n x]) (fn [x] [x n]))
              pred    (if (map? scope)
                        (fn [x]
                          (let [[a b] (e-of x)]
                            (some (fn [[h c]] (scope-admits-supporter? scope h c))
                                  (supporters-of t [rel-key a b]))))
                        (fn [x] (ctxs-visible? (get ectxs (e-of x)) scope)))
              nbrs  (get (dir-key rel) n)
              steps (when (slices-ordered? t rel-key)
                      (remove (or nbrs #{})
                              (if (map? scope)
                                (filter #(let [[a b] (e-of %)] (slice-step-visible? t scope a b))
                                        (slice-steps t dir-key n))
                                (when (scope root-cx) (slice-steps t dir-key n)))))
              read  #(into (filterv pred nbrs) steps)]
          (if nc
            (caches/held-if-settled read #(do (swap! nc assoc k %) %))
            (read))))))

(defn- closure-needs
  "The contexts `node`'s global `dir-key` closure in `rel-key` rests on: for every edge
  out of a node of that closure, the one context supporting it, or `::several` when an
  edge has more than one supporting context or none recorded.  An edge with a supporter
  of no context (nil) is effective everywhere and needs nothing.  Memoized per generation
  in the closure LRU.  See docs/taxonomy.md, \"Reads are scoped by the asking context\"."
  [tax rel-key dir-key node]
  (let [t   @tax
        rel (get t rel-key)
        lru (:closure-lru t)
        k   [rel-key (:gen rel) ::needs dir-key node]]
    (or (caches/lru-get lru k)
        (let [ectxs (:edge-ctxs rel)
              adj   (dir-key rel)
              e-of  (if (= dir-key :fwd) (fn [m x] [m x]) (fn [m x] [x m]))
              need  (fn [acc m x]
                      (let [cs (get ectxs (e-of m x))]
                        (cond (contains? cs nil) acc
                              (= 1 (count cs))   (conj acc (first cs))
                              :else              (reduced ::several))))]
          (caches/lru-put! lru k
                           (reduce (fn [acc m]
                                     (let [acc (reduce #(need %1 m %2) acc (get adj m))
                                           acc (if (and (set? acc) (slices-ordered? t rel-key)
                                                        (seq (walk-steps t dir-key m)))
                                                 (conj acc root-cx)
                                                 acc)]
                                       (if (= ::several acc) (reduced acc) acc)))
                                   #{} (stored-closure-of tax rel-key dir-key node)))))))

(defn- stored-closure-of-vis
  "`closure-of` over only the edges effective in `scope`, memoized in the same LRU under
  the interned scope key and the relation's `:gen`.  The answer is a subset of
  `closure-of`'s.  A set scope that sees every context the global closure rests on reads
  the global closure (`closure-needs`); a map scope (a supporter filter) always walks."
  [tax rel-key dir-key node scope]
  (or (when (set? scope)
        (let [r (closure-needs tax rel-key dir-key node)]
          (when (and (not= ::several r) (every? scope r))
            (stored-closure-of tax rel-key dir-key node))))
      (let [t   @tax
            rel (get t rel-key)
            lru (:closure-lru t)
            k   [rel-key (:gen rel) dir-key node scope]]
        (or (caches/lru-get lru k)
            (let [t0 (System/nanoTime)
                  v  (caches/held-if-settled #(reach node (fn [n] (visible-neighbours t rel-key dir-key scope n)))
                                             #(caches/lru-put! lru k %))]
              (caches/spent (:tally lru) t0)
              ;; compared across clock stretches: a map scope's clock goes into the key
              (caches/compare-retired (:tally lru)
                                      [rel-key dir-key node (if (map? scope) (dissoc scope :clock) scope)]
                                      [(:gen rel) (:clock scope)] v)
              v)))))

(defn- closure-of-vis
  "`stored-closure-of-vis`, with `genlCx`'s implicit edges to CxUniverse added
  (`with-root`).  The implicit edge has no supporter, so every scope admits it."
  [tax rel-key dir-key node scope]
  (let [v (stored-closure-of-vis tax rel-key dir-key node scope)]
    (if (= rel-key :genlCx)
      (with-root tax dir-key node scope v #(stored-closure-of-vis tax :genlCx :fwd root-cx scope))
      v)))

(defn- reachable-filtered?
  "`reachable?` over only the edges effective in `scope`, for the scoped `genl?`.  `scc`
  serves only the pruning: a shared component is never an answer.  See docs/taxonomy.md,
  \"Reads are scoped by the asking context\"."
  [src tgt t rel-key scope depth scc]
  (let [nbrs #(visible-neighbours t rel-key :fwd scope %)]
    (or (= src tgt)
        (if (nil? depth)
          (walk-hits? src nbrs (fn [ns] (some #(= tgt %) ns)) nil)
          (let [dt    (get depth tgt)
                ctgt  (get scc tgt)
                ;; Could `x` still lie on a path to `tgt`?  With `tgt` in no component (every node of
                ;; an acyclic relation) the bare comparison is the whole rule, and the component arm
                ;; would cost one `scc` lookup per neighbour.
                over? (if (nil? ctgt)
                        (fn [x] (> (get depth x -1) dt))
                        (fn [x] (let [d (get depth x -1)]
                                  (or (> d dt) (and (= d dt) (= ctgt (get scc x)))))))]
            (and (some? dt)
                 (over? src)
                 (walk-hits? src nbrs (fn [ns] (some #(= tgt %) ns)) over?)))))))

;; ---- supporter reference counting for the non-transitive caches ---------
;; docs/taxonomy.md, "The belief reconcile is scoped to the moved region".

(defn- set-cache-ctxs
  "Record `cs` as entry `k`'s supporting contexts, or drop the entry's contexts when `cs`
  is nil, journaling `k` in `:cache-moves` when the contexts move (`flat-moves`)."
  [t k cs]
  (let [old (get-in t [:cache-ctxs k] #{})
        new (or cs #{})]
    (if (= old new)
      (cond-> t (nil? cs) (update :cache-ctxs dissoc k))
      (-> (if cs (assoc-in t [:cache-ctxs k] cs) (update t :cache-ctxs dissoc k))
          (update :cache-moves journal/note [k])))))

(defn- written-supporters
  "`[t' sup]` after a writer's post moved key `k` and handle `handle`: `t` with their
  cached entries dropped, then `k`'s supporters, held — `sole` when the post answered it
  (`post!`), else read through the cache."
  [t k handle sole]
  (let [t (drop-held t k handle)]
    (if sole [(hold t :by-key k sole) sole] (held-supporters t k))))

(defn- support-add
  "`t` after `handle` was posted as a supporter of flat-cache key `k`: the entry's
  contexts read from the stored supporters (`sole`, when the post answered them), and `k`
  dirty when it has more than one."
  [t k handle sole]
  (let [[t sup] (written-supporters t k handle sole)]
    (-> t
        (set-cache-ctxs k (into #{} (vals sup)))
        (cond-> (> (count sup) 1) (update :cache-dirty conj k)))))

(defn- support-drop
  "`[state last-supporter-gone?]` after `handle` was retired from flat-cache key `k`."
  [t k handle]
  (let [[t left] (written-supporters t k handle nil)]
    [(if (seq left)
       (-> t
           (set-cache-ctxs k (into #{} (vals left)))
           ;; a survivor may be one nothing believes
           (update :cache-dirty conj k))
       (-> t
           (set-cache-ctxs k nil)
           (update-in [:supporters :by-key] dissoc k)
           ;; a reconcile would write an empty `:cache-ctxs` back under a key nothing supports
           (update :cache-dirty disj k)))
     (empty? left)]))

(defn- supported-add
  "Install-side bookkeeping for `handle`, posted as a supporter of `k`, then `f` to install
  the cache entry."
  [t k handle sole f]
  (-> t (support-add k handle sole) f))

(defn- supported-del
  "Drop `handle`'s support for `k`, applying `f` to remove the cache entry only when
  the last supporter is gone."
  [t k handle f]
  (let [[t' gone?] (support-drop t k handle)]
    (cond-> t' gone? f)))

(defn- inverse-key
  "The flat-cache key for an inverse declaration between `p` and `q`.  `hash-set`, since
  the `#{p q}` literal throws `Duplicate key` on the legal `(inverse P P)`."
  [p q]
  [:inverse (hash-set p q)])

(defn negates-key
  "The flat-cache key for a `negates` declaration between `p` and `q`, `inverse-key`'s
  shape: `(negates P P)` keys `#{P}`."
  [p q]
  [:negates (hash-set p q)])

(defn- declared-pair
  "The two terms a `[:inverse #{p q}]`, `[:negates #{p q}]` or `[:disjoint #{x y}]` key
  names, as `[x y]`.  A self-pair — `(inverse P P)`, `(disjoint T T)` — collapses to
  `#{p}`, so `y` falls back to `x`: both directions of the index write then name the same
  pair, which is idempotent."
  [s]
  (let [x (first s)] [x (or (second s) x)]))

(defn- disj-in
  "`m` with `v` taken out of the set at `path`, and the set's key dissoc'd when that
  empties it."
  [m path v]
  (let [left (disj (get-in m path #{}) v)]
    (if (seq left)
      (assoc-in m path left)
      (update-in m (pop path) dissoc (peek path)))))

(defn- index-symmetric
  "Add or drop both directions of a declared symmetric pair in the adjacency at `k`,
  `{term -> #{terms declared to stand in the relation to it}}`: `:inverse` and `:negates`
  (predicates) and `:disjoint-index` (types).  An emptied entry is dissoc'd.  The entry is
  a set (docs/taxonomy.md, \"Side atoms, probe copies and symmetric entries\")."
  [t k s add?]
  (let [[x y] (declared-pair s)
        one   (fn [t a b]
                (if add?
                  (update-in t [k a] (fnil conj #{}) b)
                  (disj-in t [k a] b)))]
    (-> t (one x y) (one y x))))

(defn cover-parts
  "The `[whole parts]` one `(covering W P …)`, `(separating W P …)` or `(partition W P
  …)` sentence declares, or nil unless the whole and every part are symbols and at least
  two parts are distinct.  See docs/taxonomy.md, \"The supporters are index families\"."
  [sentence]
  (let [[_ whole & parts] sentence]
    (when (and (>= (count sentence) 3)
               (symbol? whole)
               (every? symbol? parts)
               (> (count (distinct parts)) 1))
      [whole (distinct parts)])))

(defn installed-edges
  "The `[sub super]` pairs `sentence` adds to the `genl` closure: one for a `(genl sub
  super)` edge with a symbol `sub`, one per part for a `covering`, `separating` or
  `partition` declaration (`special/cover-arms`), none for any other sentence.  A part
  equal to the whole gives no pair.  See docs/taxonomy.md, \"A cover states the
  specialization it rests on\"."
  [sentence]
  (when (seq? sentence)
    (case (nm/functor sentence)
      genl (when (and (= 3 (count sentence)) (symbol? (nth sentence 1)))
             [[(nth sentence 1) (nth sentence 2)]])
      (covering separating partition)
      (when-let [[whole parts] (cover-parts sentence)]
        (into [] (comp (remove #{whole}) (map (fn [p] [p whole]))) parts))
      nil)))

(def cover-kinds
  "The keyword each kind of whole-and-parts declaration is cached under: `:covering`
  (the parts exhaust the whole), `:separating` (no two parts share an instance) and
  `:partition` (both)."
  #{:covering :separating :partition})

(defn covering-kind?
  "Does a declaration of this kind claim that its parts exhaust the whole?"
  [kind] (not= kind :separating))

(defn separating-kind?
  "Does a declaration of this kind claim that no two of its parts share an instance?"
  [kind] (not= kind :covering))

(defn- note-at
  "`rel` with `x` logged at the current generation in the `(sorted-map gen #{x})` under
  `log-key`, holding each `x` at the last generation that logged it (`gen-key`), so the
  log is bounded by the distinct `x`."
  [rel log-key gen-key x]
  (let [g   (:gen rel)
        old (get-in rel [gen-key x])
        ms  (or (get rel log-key) (sorted-map))
        ms  (if (and old (not= old g))
              (let [left (disj (get ms old) x)]
                (if (seq left) (assoc ms old left) (dissoc ms old)))
              ms)]
    (-> rel
        (assoc log-key (update ms g (fnil conj #{}) x))
        (assoc-in [gen-key x] g))))

(defn- note-move
  "`rel` with node `a` recorded as the lower end of an edge whose activation or supporting
  contexts moved at the current generation, in `:moves`. Every closure a move changes is
  a closure of a node at or below a recorded one (`moves-since`)."
  [rel a]
  (note-at rel :moves :move-gen a))

(def ^:dynamic *defer-cycle-scc?*
  "When true, an edge that closes a cycle marks the relation `:loose?` and leaves the
  strong-component recompute to `restore-depths`, instead of running `repair-depths` inside
  `activate`.  A caller that binds this must call `restore-depths` before any
  `placement-rep` reader runs, as `vaelii.impl.recovery/recover` does.  See
  docs/taxonomy.md, \"What a batch does to the depth potential\"."
  false)

(defn- loops-through-slices
  "Each context of a loop that both a stated `genlCx` edge and a containment are part of,
  mapped to the `term-min` of its component.  A component of containments alone is slices
  at equal bounds, and is no loop here."
  [t]
  (let [fwd   (:fwd (:genlCx t))
        above (memoize #(into #{} (remove (get (:slice-apart t) % #{})) (containments t :fwd %)))
        out   (volatile! {})]
    (graph/scc (into (set (keys (:slices t))) (keys fwd))
               #(into (get fwd % #{}) (above %))
               (fn [members]
                 (let [in (set members)]
                   (when (and (next members)
                              (some (fn [a] (some #(and (in %) (not (contains? (above a) %))) (get fwd a)))
                                    members))
                     (let [r (term-min members)] (vswap! out into (map #(vector % r)) members))))))
    @out))

(defn- index-extent
  "`t` with context `k` put in (`te/add`) or taken out (`te/remove-at`) by `f` at each
  literal time among the arguments of its expression `e`.  An emptied index is dissoc'd."
  [t f k e]
  (reduce (fn [t pos]
            (let [time (nth e pos)]
              (if (te/bounds time)
                (let [path [:extents (extent-key e pos)]]
                  (if-let [index (not-empty (f (get-in t path) k time))]
                    (assoc-in t path index)
                    (update t :extents dissoc (peek path))))
                t)))
          t (range 1 (count e))))

(defn- note-slices
  "`t2`, a change of taxonomy state `t`, with the slices `ks` logged as ones whose steps
  moved, in `:slice-moved` beside `:slice-was`, the state the steps were read from at the
  last `take-slice-moves!`.  Each of `ks` and `ends` is a lower end moved (`note-move`)."
  ([t t2 ks] (note-slices t t2 ks nil))
  ([t t2 ks ends]
   (if (empty? ks)
     t2
     (-> t2
         (update :slice-was #(or % (select-keys t slice-state)))
         (update :slice-moved into ks)
         (update :genlCx (fn [rel] (reduce note-move (update rel :gen inc) (concat ks ends))))))))

(defn- relooped
  "`t` with `:slice-loops` read again, each slice that entered or left a loop logged
  (`note-slices`); under `*defer-cycle-scc?*`, with that read left to `settle-slices!`."
  [t]
  (if *defer-cycle-scc?*
    (assoc t :slice-loops-owed? true)
    (let [loops (loops-through-slices t)
          old   (:slice-loops t)
          t2    (assoc t :slice-loops loops :slice-loops-owed? false)]
      (if (= loops old)
        t2
        (note-slices t t2 (into #{} (filter #(and (contains? (:slices t) %) (not= (get loops %) (get old %))))
                                (concat (keys loops) (keys old))))))))

(defn- slices-named-by
  "The slices of `t` some application of the function `f` names."
  [t f]
  (into #{} (keep (fn [[k es]] (when (some #(= f (first %)) es) k))) (:slices t)))

(defn- order-slices
  "`t` with the ordered positions of the function `f` set to `ds`, the slices `f` names
  logged and the loops read again when that is a change."
  [t f ds]
  (if (= (not-empty ds) (get-in t [:slice-orders f]))
    t
    (relooped (note-slices t
                           (if (seq ds) (assoc-in t [:slice-orders f] ds) (update t :slice-orders dissoc f))
                           (slices-named-by t f)))))

(defn- place-slice
  "`t` with the slice `k` of expression `e` put in (`te/add`) or taken out (`te/remove-at`)
  by `f`.  `k` and the slices next inside it are logged.  The loops are read again when one
  stands or an edge of `k` could close one."
  [t f k e]
  (let [in?  (= f te/add)
        t2   (cond-> (index-extent t f k e)
               in?       (update-in [:slices k] (fnil conj #{}) e)
               (not in?) (disj-in [:slices k] e))
        full (if in? t2 t)]
    (if (= in? (contains? (get-in t [:slices k]) e))
      t
      (cond-> (note-slices t t2 [k] (covering-steps full (blocked-index full) :rev k))
        (or (seq (:slice-loops t)) (seq (get-in t [:genlCx :fwd k])) (seq (get-in t [:genlCx :rev k])))
        relooped))))

(defn- cache-install
  "Install the cache entry for support key `[kind a b]` into taxonomy state `t`: the one
  definition of an active entry, which the writers (`supported-add`) and
  `refresh-beliefs` share.  Idempotent."
  [t [kind a b]]
  (case kind
    ;; `disjoint?` reads the adjacency (docs/taxonomy.md, "Disjointness")
    :disjoint (-> t (update :disjoint conj a)                      ; a = #{x y}
                  (index-symmetric :disjoint-index a true))
    :diachronic (index-symmetric t :diachronic-index a true)       ; a = #{x y}
    :metatype (update t :disjoint-metatypes conj a)                ; a = m
    :member   (update-in t [:metatype-members a] (fnil conj #{}) b)  ; a = m, b = type
    ;; the marked parent alone: `separation-frame` reads the pairs off the genl closure
    :sib-disjoint (update t :sibling-disjoint conj a)              ; a = c
    :sib-exception (index-symmetric t :sib-exception-index a true)   ; a = #{x y}
    ;; a = [whole parts], b = a `cover-kinds` keyword.  A covering kind enters `:covers`
    ;; (by whole) and `:cover-parts` (by part, `CoveringProver`); a separating kind enters
    ;; `:partitions` (`separation-frame`).
    :cover (let [[whole parts] a]
             (as-> t t'
               (cond-> t' (covering-kind? b)
                       (update-in [:covers whole] (fnil conj #{}) [parts b]))
               (cond-> t' (covering-kind? b)
                       (as-> t'' (reduce (fn [t p] (update-in t [:cover-parts p]
                                                              (fnil conj #{}) [whole parts b]))
                                         t'' parts)))
               (cond-> t' (separating-kind? b) (update :partitions conj [whole parts b]))))
    :compound-rewrite (update t :compound-targets conj a)
    :prop     (update-in t [:props a] (fnil conj #{}) b)             ; a = prop-kind, b = pred
    :inverse  (index-symmetric t :inverse a true)                  ; a = #{p q}
    :negates  (index-symmetric t :negates a true)                  ; a = #{p q}
    ;; a `(genlInverse p q)` edge, held both ways round for the signed closure's two walks
    :genl-inverse (-> t (update-in [:genl-inverse-down b] (fnil conj #{}) a)
                      (update-in [:genl-inverse-up a] (fnil conj #{}) b))      ; a = p, b = q
    ;; a predicate or function may hold several positions, groups or orders at once
    :functional-in-arg (update-in t [:functional-in-arg a] (fnil conj #{}) b)      ; a = pred, b = n
    ;; a group is `[:rest f]` or `[:args [p1 p2 …]]` (docs/canonicalization.md)
    :commuting (update-in t [:commuting a] (fnil conj #{}) b)                     ; a = pred, b = group
    :meet      (update-in t [:meet a] (fnil conj #{}) b)                          ; a = fn, b = order
    :distinct  (update-in t [:distinct a] (fnil conj #{}) b)                      ; a = fn, b = n
    :slice-order (-> (update-in t [:slice-decls a] (fnil conj #{}) b)             ; a = fn, b = [pos order]
                     (order-slices a (conj (get-in t [:slice-orders a] #{}) b)))
    :extent    (place-slice t te/add a b)))                                       ; a = context, b = expression

(defn- cache-uninstall
  "`cache-install`'s inverse, the removal belief toggles.  An emptied set under a part,
  predicate or function is dissoc'd, since `covers-naming`, `functional-in-arg-over` and
  `commuting-groups` read a present entry as a declaration.  Retracting a metatype's last
  supporter also tears down its members (`forget-metatype`).  Idempotent."
  [t [kind a b]]
  (case kind
    :disjoint (-> t (update :disjoint disj a)
                  (index-symmetric :disjoint-index a false))
    :diachronic (index-symmetric t :diachronic-index a false)
    :metatype (update t :disjoint-metatypes disj a)
    :member   (update-in t [:metatype-members a] (fnil disj #{}) b)
    :sib-disjoint (update t :sibling-disjoint disj a)
    :sib-exception (index-symmetric t :sib-exception-index a false)
    :cover (let [[whole parts] a]
             (as-> t t'
               (cond-> t' (covering-kind? b) (disj-in [:covers whole] [parts b]))
               (cond-> t' (covering-kind? b)
                       (as-> t'' (reduce (fn [t p] (disj-in t [:cover-parts p] [whole parts b]))
                                         t'' parts)))
               (cond-> t' (separating-kind? b) (update :partitions disj [whole parts b]))))
    :compound-rewrite (update t :compound-targets disj a)
    :prop     (update-in t [:props a] (fnil disj #{}) b)
    :inverse  (index-symmetric t :inverse a false)
    :negates  (index-symmetric t :negates a false)
    :genl-inverse (-> t (disj-in [:genl-inverse-down b] a) (disj-in [:genl-inverse-up a] b))
    (:functional-in-arg :commuting :meet :distinct) (disj-in t [kind a] b)
    :slice-order (-> (disj-in t [:slice-decls a] b)
                     (order-slices a (disj (get-in t [:slice-orders a] #{}) b)))
    :extent (place-slice t te/remove-at a b)))

(defn- named-ops
  "`op` (`:post` or `:retire`) for each stored positive `except` and `defeat` naming
  `handle`, under `[rel functor ctx]` of the `:tax-named` family: two count reads, and the
  naming facts' contexts and handles when one is stored.  A probe's handle, which is not
  an integer, reads nothing."
  [idx op rel handle]
  (when (integer? handle)
    (for [f     [sx/except-functor sx/defeat-functor]
          :when (reads/stored-naming? idx f handle)
          [c hs] (reads/as-stored-naming-by-context idx f handle)
          h     hs]
      [op :tax-named [rel f c] h])))

(defn- post!
  "Post `handle`, stated in `ctx`, as a supporter of taxonomy key `k` in `tax`'s index
  store, in one batch: the `:tax-support` leaf `(conj k ctx)`, `handle`'s
  `:tax-installs` set and the `:tax-named` entries of the facts naming it, before the
  in-memory write that installs `k`.  Answers `k`'s supporters when the post made `handle`
  the only one, `{handle ctx}`, which the write then needs no read for; else nil."
  [tax k handle ctx]
  (let [idx (:index @tax)]
    (when (= 1 (first (p/family-apply! idx (into [[:post :tax-support (conj k ctx) handle]
                                                  [:post :tax-installs [handle] k]]
                                                 (named-ops idx :post (kv/key-relation k) handle)))))
      {handle ctx})))

(defn- retire-posting!
  "Take `handle` out of taxonomy key `k`'s supporters in index store `idx`, from
  whichever context it is stated in, and the facts naming it out of `k`'s relation in the
  `:tax-named` family when `handle` installs no other key of the relation: true when it
  was one."
  [idx k handle]
  (let [rel (kv/key-relation k)
        was (some? (first (p/family-apply! idx [[:retire :tax-support (conj k p/any-context) handle]
                                                [:retire :tax-installs [handle] k]])))]
    (when-let [ops (seq (named-ops idx :retire rel handle))]
      (when-not (some #(= rel (kv/key-relation %)) (reads/as-stored-installed-keys idx handle))
        (p/family-apply! idx (vec ops))))
    was))

(defn- retire!
  "`retire-posting!` in `tax`'s index store."
  [tax k handle]
  (retire-posting! (:index @tax) k handle))

(defn retire-stored-supporter!
  "Take stored handle `h` out of the supporters of every taxonomy key it installs, in
  index store `idx` alone: the index half of a declaration's departure, for a KB whose
  taxonomy is not built (`vaelii.impl.record-edit`).  The taxonomy's in-memory entries
  are untouched.  Returns the number of keys."
  [idx h]
  (let [ks (vec (reads/as-stored-installed-keys idx h))]
    (doseq [k ks] (retire-posting! idx k h))
    (count ks)))

(defn copy-stored-supporter!
  "Post stored handle `h`, stated in `ctx`, in index store `to` as a supporter of every
  taxonomy key it installs in index store `from`: the mirror of `retire-stored-supporter!`,
  which a fork's reopen over a grown base runs per arrival (`vaelii.impl.overlay.rebase`).
  Returns nil."
  [from to h ctx]
  (doseq [k (reads/as-stored-installed-keys from h)]
    (p/family-apply! to (into [[:post :tax-support (conj k ctx) h] [:post :tax-installs [h] k]]
                              (named-ops to :post (kv/key-relation k) h)))))

(defn cache-installed!
  "Cache the taxonomy keys handle `h` installs, read from the merged index, so a later
  departure of `h` finds them after the index posting is gone."
  [tax h]
  (let [ks (reads/as-stored-installed-keys (:index @tax) h)]
    (when (seq ks) (swap! tax (fn [t] (hold t :by-handle h ks))))
    ks))

(defn forget-supporter!
  "Drop stored handle `h` from the `:by-key` supporter caches without writing the index:
  a base handle leaving the base store, whose postings the base index already retired.
  `:by-handle` keeps `h`'s keys so the reconcile scoped to `h` visits them."
  [tax h]
  (let [ks (or (get-in @tax [:supporters :by-handle h])
               (reads/as-stored-installed-keys (:index @tax) h))]
    (swap! tax
           (fn [t]
             (update t :supporters
                     (fn [s]
                       (reduce (fn [s k]
                                 (if-let [m (get-in s [:by-key k])]
                                   (let [m' (dissoc m h)]
                                     (if (seq m')
                                       (assoc-in s [:by-key k] m')
                                       (update s :by-key dissoc k)))
                                   s))
                               s ks))))))
  tax)

(defn- add-supported
  "Record `handle` as asserting the flat-cache key `k` from `ctx`, installing the entry,
  and answer `tax`.  The one body behind every `add-*` / `mark-*` whose cache entry is its
  key alone; each of those names only how its arguments spell the key."
  [tax k handle ctx]
  (let [sole (post! tax k handle ctx)]
    (swap! tax supported-add k handle sole #(cache-install % k)))
  tax)

(defn- del-supported!
  "Drop `handle`'s support for `k`, uninstalling the entry when the last supporter goes,
  and answer `tax`.  `add-supported`'s inverse, behind every matching `del-*!` /
  `unmark-*!`."
  [tax k handle]
  (retire! tax k handle)
  (swap! tax supported-del k handle #(cache-uninstall % k))
  tax)

;; ---- incremental adjacency maintenance ----------------------------------
;; docs/taxonomy.md, "The closure is not materialized".  Every mutation bumps `:gen`.

(defn- bump-gen [rel] (update rel :gen inc))

(defn- note-shrink
  "`rel` with node `a` recorded as the lower end of an edge that left the active set or
  whose supporting contexts moved after the first set, in `:shrinks`, logged as
  `note-move` logs `:moves` (`shrinks-since`)."
  [rel a]
  (note-at rel :shrinks :shrink-gen a))

(defn- note-grow
  "`rel` with edge `e` recorded as entering the active set at the current generation, in
  `:grows`, logged per edge as `note-move` logs per node (`grows-since`)."
  [rel e]
  (note-at rel :grows :grow-gen e))

(defn- ensure-depth
  "`rel` with node `n` at depth 0 when it has no depth."
  [rel n]
  (cond-> rel (not (contains? (:depth rel) n)) (assoc-in [:depth n] 0)))

(defn- component-members
  "The inverse of the node → representative map `scc`: representative → members.
  O(|scc|), so a reader looks up `:scc-members`, which holds it."
  [scc]
  (reduce-kv (fn [m n r] (update m r (fnil conj #{}) n)) {} scc))

(defn- lift-components
  "Raise components until every `[node depth]` seed holds (the node's whole component
  at least that deep), pushing each raise up through `:rev`.  A component is re-enqueued
  whenever a deeper one lifts it.  See docs/taxonomy.md, \"The closure is not
  materialized\"."
  [rel seeds]
  (loop [rel rel, stack (vec seeds)]
    (if-let [[y dy] (peek stack)]
      (let [stack (pop stack)
            dy    (long dy)]
        (if (>= (long (get-in rel [:depth y] 0)) dy)
          (recur rel stack)
          (let [mem (if-let [r (get-in rel [:scc y])] (get-in rel [:scc-members r]) #{y})
                rel (reduce (fn [r m] (assoc-in r [:depth m] dy)) rel mem)
                up  (into [] (comp (mapcat #(get-in rel [:rev %]))
                                   (remove mem)
                                   (map (fn [u] [u (inc dy)])))
                          mem)]
            (recur rel (into stack up)))))
      rel)))

(defn- raise-depth
  "Restore `edge x→y ⇒ depth[x] > depth[y]` after adding edge a→b: lift `a` above `b`
  if it is not already, and push that lift up through `:rev` as far as it forces
  anything.  `lift-components` is the walk, so the lift moves `a`'s whole component
  when `a` sits in one."
  [rel a b]
  (if (> (long (get-in rel [:depth a])) (long (get-in rel [:depth b])))
    rel
    (lift-components rel [[a (inc (long (get-in rel [:depth b])))]])))

(def ^:dynamic *defer-depths?*
  "When true, an edge insert skips `raise-depth` and lifts only the edge's own source
  (`local-lift`), going `:loose?` if that breaks an edge above it; `restore-depths`
  rebuilds every depth in one pass when the batch settles.  Bound by
  `vaelii.core/with-deferred-settle`.  See docs/taxonomy.md, \"What a batch does to the
  depth potential\"."
  false)

(defn- local-lift
  "Restore `depth[a] > depth[b]` for the newly inserted edge a->b alone: lift `a` just
  above `b` and check only the edges into `a` (`:rev a`), never its descendants.  If an
  edge is broken the relation goes `:loose?` and `restore-depths` owns the repair.  See
  docs/taxonomy.md, \"What a batch does to the depth potential\"."
  [rel a b]
  (let [da (get-in rel [:depth a])
        db (get-in rel [:depth b])]
    (if (> da db)
      rel                                          ; already satisfied — nothing moved
      (let [da' (inc db)
            rel (assoc-in rel [:depth a] da')]
        (if (some (fn [u] (<= (get-in rel [:depth u] 0) da')) (get-in rel [:rev a]))
          (assoc rel :loose? true)
          rel)))))

(defn- strong-components
  "The strongly connected components of `nodes` under adjacency `fwd` (`graph/scc`), as
  a map node → representative for the nodes of a component of more than one, so an
  acyclic relation gets `{}`.  The representative is the component's `term-min`."
  [nodes fwd]
  (let [out (volatile! {})]
    (graph/scc nodes #(get fwd %)
               (fn [members]
                 (when (> (count members) 1)
                   (let [rep (term-min members)]
                     (vswap! out into (map (fn [m] [m rep])) members)))))
    @out))

(defn- repair-depths
  "Recompute every depth of `rel` in one O(V+E) pass over the condensation, restoring
  `edge x->y` implies `depth[x] >= depth[y]`, strict between components and equal inside
  one.  Each component takes `1 + max` of what it points at."
  [rel]
  (let [nodes (:nodes rel)
        fwd   (:fwd rel)
        scc   (strong-components nodes fwd)
        ;; the condensation: a component keyed by its representative, a lone node by
        ;; itself.  Self-loops within a component are dropped — a component points at
        ;; itself by construction and would never be ready.
        cof   (fn [x] (get scc x x))
        cnodes (into #{} (map cof) nodes)
        cfwd  (reduce (fn [m x]
                        (let [cx (cof x)
                              ys (into #{} (comp (filter nodes) (map cof) (remove #{cx}))
                                       (get fwd x))]
                          (if (seq ys) (update m cx (fnil into #{}) ys) m)))
                      {} nodes)
        crev  (reduce (fn [m [x ys]] (reduce (fn [m2 y] (update m2 y (fnil conj #{}) x)) m ys))
                      {} cfwd)
        pending (into {} (map (fn [x] [x (count (get cfwd x))])) cnodes)]
    (loop [cdepth  (transient {})
           pending pending
           ready   (into [] (comp (filter #(zero? (long (pending %))))) cnodes)]
      (if-let [x (peek ready)]
        (let [ready (pop ready)
              dx    (reduce (fn [d y] (max d (inc (long (get cdepth y 0)))))
                            0 (get cfwd x))
              cdepth (assoc! cdepth x dx)
              ;; every component pointing at x may now be ready
              [pending ready]
              (reduce (fn [[p r] u]
                        (let [n (dec (long (get p u 1)))]
                          [(assoc p u n) (if (zero? n) (conj r u) r)]))
                      [pending ready]
                      (get crev x))]
          (recur cdepth pending ready))
        (let [cdepth  (persistent! cdepth)
              settled (into {} (keep (fn [x] (when-let [d (get cdepth (cof x))] [x d]))) nodes)]
          (-> rel
              (assoc :depth (merge (select-keys (:depth rel) (remove settled nodes)) settled))
              (assoc :scc scc :scc-members (component-members scc))
              (dissoc :loose?)))))))

(defn- activate
  "`rel` with [a b] in the active edge set, its adjacency and node set recorded and the
  depth potential repaired; a no-op when the edge is active.  An edge that closes a cycle
  condenses the relation (`repair-depths`), or marks it `:loose?` under
  `*defer-cycle-scc?*`.  Otherwise the repair is `raise-depth`, `local-lift` under
  `*defer-depths?*`, and none on a `:loose?` relation.  See docs/taxonomy.md, \"What a
  batch does to the depth potential\"."
  [rel a b]
  (if (contains? (:edges rel) [a b])
    rel                                            ; already active — nothing to do
    (let [loose?  (boolean (:loose? rel))
          cyclic? (cond
                    ;; `restore-depths` recomputes `:scc` from the final graph
                    (and loose? *defer-cycle-scc?*) false
                    loose? (and (contains? (:nodes rel) a)
                                (reachable? b a (:fwd rel) nil (:scc rel)))
                    :else  (reachable? b a (:fwd rel) (:depth rel) (:scc rel)))
          rel     (-> rel
                      (ensure-depth a) (ensure-depth b)
                      (update-in [:fwd a] (fnil conj #{}) b)
                      (update-in [:rev b] (fnil conj #{}) a)
                      (update :nodes conj a b)
                      (update :edges conj [a b]))]
      (-> (cond
            (and cyclic? *defer-cycle-scc?*) (assoc rel :loose? true)
            cyclic?          (repair-depths rel)
            loose?           rel
            *defer-depths?*  (local-lift rel a b)
            :else            (raise-depth rel a b))
          bump-gen
          (note-move a)
          (note-grow [a b])))))

(defn restore-depths
  "Repair the depth potential and `:scc` of every relation a deferred batch left
  `:loose?`, bumping its `:gen`.  Idempotent; one map lookup per relation when none is
  loose."
  [tax]
  (swap! tax (fn [t]
               (reduce (fn [t k]
                         (if (get-in t [k :loose?])
                           (update t k (comp bump-gen repair-depths))
                           t))
                       t
                       [:genl :genlCx])))
  tax)

(defn- prune-node
  "Drop `n` from `:nodes` / `:depth` / `:scc` / `:scc-members` if no active edge touches
  it any more."
  [rel n]
  (if (or (seq (get-in rel [:fwd n])) (seq (get-in rel [:rev n])))
    rel
    (let [r   (get-in rel [:scc n])
          rel (-> rel (update :nodes disj n) (update :depth dissoc n) (update :scc dissoc n))]
      (if (nil? r) rel (disj-in rel [:scc-members r] n)))))

(defn- split-depths
  "Depths for the members of a component that has just split, given `sub`, the
  components of its own induced subgraph: `{node depth}` over `members`.  Each
  sub-component sits one above the highest thing it points at, so the answer is tight."
  [rel members sub]
  (let [fwd    (:fwd rel)
        depth  (:depth rel)
        cof    #(get sub % %)
        cnodes (into #{} (map cof) members)
        ;; the sub-condensation, and per sub-component the highest depth it points at
        ;; outside the old component — the floor its own depth has to clear
        [cfwd floor]
        (reduce (fn [acc x]
                  (let [cx (cof x)]
                    (reduce (fn [[cf fl] y]
                              (if (contains? members y)
                                (let [cy (cof y)]
                                  (if (= cx cy) [cf fl] [(update cf cx (fnil conj #{}) cy) fl]))
                                [cf (update fl cx (fnil max 0) (inc (long (get depth y 0))))]))
                            acc (get fwd x))))
                [{} {}] members)
        crev    (reduce-kv (fn [m x ys]
                             (reduce (fn [m2 y] (update m2 y (fnil conj #{}) x)) m ys))
                           {} cfwd)
        pending (into {} (map (fn [x] [x (count (get cfwd x))])) cnodes)]
    (loop [cd      (transient {})
           pending pending
           ready   (into [] (filter #(zero? (long (pending %)))) cnodes)]
      (if-let [x (peek ready)]
        (let [ready (pop ready)
              dx    (reduce (fn [d y] (max d (inc (long (get cd y 0)))))
                            (long (get floor x 0)) (get cfwd x))
              cd    (assoc! cd x dx)
              [pending ready]
              (reduce (fn [[p r] u]
                        (let [n (dec (long (get p u 1)))]
                          [(assoc p u n) (if (zero? n) (conj r u) r)]))
                      [pending ready] (get crev x))]
          (recur cd pending ready))
        (let [cd (persistent! cd)]
          (into {} (map (fn [x] [x (long (get cd (cof x) 0))])) members))))))

(defn- repair-component
  "Repair the component a removed edge sat inside, and the depths its split invalidates.
  Acts only when the edge's two endpoints share a component, re-running `strong-components`
  over its induced subgraph (`split-depths`, `lift-components`).  A relation already
  loose drops the component whole for `restore-depths`.  The relation does not go
  `:loose?`.  See docs/taxonomy.md, \"The closure is not materialized\"."
  [rel a b]
  (let [scc     (:scc rel)
        rep     (get scc a)
        members (get-in rel [:scc-members rep])]
    (cond
      (or (nil? rep) (not= rep (get scc b))) rel
      (:loose? rel) (-> rel
                        (assoc :scc (apply dissoc scc members))
                        (update :scc-members dissoc rep))
      :else
      (let [fwd     (:fwd rel)
            sub-fwd (into {} (map (fn [x] [x (into #{} (filter members) (get fwd x))])) members)
            sub     (strong-components members sub-fwd)]
        (if (= 1 (count (into #{} (map #(get sub % %)) members)))
          rel                                          ; still one component — nothing moved
          (let [depths (split-depths rel members sub)
                scc'   (merge (apply dissoc scc members) sub)
                cof    #(get scc' % %)
                risen  (filterv #(> (long (depths %)) (long (get-in rel [:depth %] 0))) members)
                rel    (-> rel
                           (assoc :scc scc')
                           (update :scc-members #(merge (dissoc % rep) (component-members sub)))
                           (update :depth merge depths))
                seeds  (into [] (mapcat (fn [x]
                                          (let [d (inc (long (depths x)))]
                                            (keep (fn [u] (when (not= (cof u) (cof x)) [u d]))
                                                  (get-in rel [:rev x])))))
                             risen)]
            (lift-components rel seeds)))))))

(defn- deactivate
  "`rel` with [a b] out of the active edge set, a node left with no edge pruned and a
  component the edge sat inside repaired (`repair-component`); other depths stay as upper
  bounds.  A no-op when the edge is not active."
  [rel a b]
  (if-not (contains? (:edges rel) [a b])
    rel
    (-> rel
        (update :edges disj [a b])
        (disj-in [:fwd a] b)
        (disj-in [:rev b] a)
        (repair-component a b)
        (prune-node a) (prune-node b)
        bump-gen
        (note-move a)
        (note-shrink a))))

(defn- set-edge-ctxs
  "Record `ctxs` as active edge `e`'s supporting contexts, bumping `:gen` iff the set
  moved, since a scoped read reads them."
  [rel e ctxs]
  (if (= ctxs (get-in rel [:edge-ctxs e]))
    rel
    (cond-> (-> rel (assoc-in [:edge-ctxs e] ctxs) bump-gen (note-move (first e)))
      ;; the first supporting contexts an edge records come with its arrival; a later
      ;; set moves what the readers under it see
      (some? (get-in rel [:edge-ctxs e])) (note-shrink (first e)))))

(defn- mark-dirty
  "`rel` with edge `e` in `:dirty` when `shared?`: a shared edge's belief-blind
  `:edge-ctxs` owes a reconcile (docs/taxonomy.md, \"The belief reconcile is scoped to the
  moved region\")."
  [rel e shared?]
  (cond-> rel shared? (update :dirty conj e)))

(defn- slice-name?
  "Is `k` spelled as a context the engine names by an application, `cx/…`?"
  [k]
  (and (symbol? k) (= "cx" (namespace k))))

(defn- hold-pair
  "`t` with the stored `genlCx` edge from `a` to `b` in `:slice-held` when both are named by
  the engine, as every slice is: the edge then decides their pair (`step-on?`)."
  [t rel-key a b]
  (cond-> t
    (and (= :genlCx rel-key) (slice-name? a) (slice-name? b))
    (update-in [:slice-held a] (fnil conj #{}) b)))

(defn- add-edge
  "`t` after `handle` was posted as a supporter of `rel-key` edge [a b]: the edge active,
  with the contexts of every stored supporter, and dirty when it has more than one."
  [t rel-key a b handle sole]
  (let [k       [rel-key a b]
        [t sup] (written-supporters t k handle sole)]
    (-> t
        (update rel-key #(-> %
                             (activate a b)
                             (set-edge-ctxs [a b] (into #{} (vals sup)))
                             (mark-dirty [a b] (> (count sup) 1))))
        (hold-pair rel-key a b))))

(defn- del-edge
  "`t` after `handle` was retired from `rel-key` edge [a b] (`retired?` false when it was
  not a supporter, which leaves `t` as it is).  The edge survives while any other stored
  sentex supports it."
  [t rel-key a b handle retired?]
  (if-not retired?
    t
    (let [k        [rel-key a b]
          [t left] (written-supporters t k handle nil)]
      (if (seq left)
        ;; retarget only an active edge; a refresh may have deactivated this one with its
        ;; supporters still stored.  The edge owes a reconcile either way (belief-blind).
        (update t rel-key #(-> %
                               (cond-> (contains? (:edges %) [a b])
                                 (set-edge-ctxs [a b] (into #{} (vals left))))
                               (mark-dirty [a b] true)))
        (-> t
            (update-in [:supporters :by-key] dissoc k)
            (update rel-key #(-> % (deactivate a b) (update :edge-ctxs dissoc [a b])
                                 (update :dirty disj [a b])))
            (cond-> (and (= :genlCx rel-key) (contains? (get-in t [:slice-held a]) b))
              (-> (disj-in [:slice-held a] b) (update-in [:genlCx :gen] inc))))))))

(defn- moved-touches?
  "Should a cache be reconciled against belief?  True when `moved` is nil, or when one of
  the cache's supporters (a set of handles, or the map they key) is in `moved`, the
  handles whose belief just flipped.  Walks the smaller side.  For the equality partition
  and rewrite rules (docs/taxonomy.md, \"The belief reconcile is scoped to the moved
  region\")."
  [moved supporters]
  (or (nil? moved)
      (boolean
       (if (and (counted? moved) (< (count moved) (count supporters)))
         (some #(contains? supporters %) moved)
         (some #(contains? moved %) (if (map? supporters) (keys supporters) supporters))))))

(defn- believed-ctxs
  "The contexts of the believed supporters in map `hs` (`{handle ctx}`), nil kept, since
  a supporter with no recorded context constrains everywhere."
  [hs believed?]
  (reduce-kv (fn [s h c] (if (believed? h) (conj s c) s)) #{} hs))

(defn- stored-metatypes
  "Every metatype a stored sentex marks, believed or not: the keys the stored
  `disjoint_metatype` facts install, or a raw taxonomy's walk."
  [t]
  (let [mt (fn [k] (when (= :metatype (nth k 0)) (nth k 1)))]
    (if (:raw? t)
      (into #{} (keep mt) (keys (reads/as-stored-supporter-map (:index t))))
      (into #{} (comp (mapcat #(keys-of t %)) (keep mt))
            (extent-handles t '[disjoint_metatype])))))

(def ^:private supporter-functors
  "The functors whose stored facts install a taxonomy key, but for the disjoint
  metatypes, which are data (`stored-metatypes`)."
  (into (conj edge-installing-functors 'genlCx) flat-functors))

(defn- all-keys
  "`[t' ks]`: every taxonomy key with a stored supporter, `t'` holding each key's
  supporters and each supporter's keys.  The stored facts of `supporter-functors` and of
  each stored metatype are every supporter there is, and the predicate extent lists each
  under its context, so the walk reads one installed-key set per stored fact and no
  supporter read: a key's supporters are the facts of the walk that install it."
  [t]
  (let [idx (:index t)
        [t sup]
        (reduce (fn [acc f]
                  (reduce (fn [acc c]
                            (reduce (fn [[t sup] h]
                                      (let [[t ks] (held-keys t h)]
                                        [t (reduce #(assoc-in %1 [%2 h] c) sup ks)]))
                                    acc (reads/as-stored-with-functor-in idx f #{c})))
                          acc (first (reads/as-stored-contexts-with-functor-global idx f))))
                [t {}] (into supporter-functors (stored-metatypes t)))]
    [(reduce-kv (fn [t k hs] (hold t :by-key k hs)) t sup) (set (keys sup))]))

(defn- moved-keys
  "`[t' ks]`: the taxonomy keys a handle in `moved` installs, read through the supporter
  cache with `t'` holding what it read; every key with a stored supporter when `moved` is
  nil (`all-keys`).  Walks the smaller of `moved` and the handles of the facts that can
  install a key.  See docs/taxonomy.md, \"The belief reconcile is scoped to the moved
  region\"."
  [t moved]
  (let [walk (fn [t hs]
               (reduce (fn [[t ks] h] (let [[t hks] (held-keys t h)] [t (into ks hks)]))
                       [t #{}] hs))]
    (cond
      (and (nil? moved) (:raw? t))
      [t (set (keys (reads/as-stored-supporter-map (:index t))))]
      (nil? moved)
      (all-keys t)
      (or (:raw? t) (not (counted? moved)) (<= (count moved) (count supporter-functors)))
      (walk t moved)
      :else
      (let [fs (into supporter-functors (stored-metatypes t))
            n  (transduce (map #(reads/stored-count-with-functor (:index t) %)) + 0 fs)]
        (if (<= (count moved) n)
          (walk t moved)
          (walk t (filter #(contains? moved %) (extent-handles t fs))))))))

(defn- direct-neighbours
  "`t`'s `dir-key` neighbours across one edge of `rel-key`, scoped as the relation's
  closures are, as a set.  Not reflexive.  A `genlCx` step up adds the implicit edge to
  CxUniverse (`with-root-parents`)."
  [tax rel-key dir-key t context]
  (cond-> (if-some [scope (relation-scope tax rel-key context)]
            (into #{} (visible-neighbours @tax rel-key dir-key scope t))
            (neighbours @tax rel-key dir-key t))
    (and (= rel-key :genlCx) (= dir-key :fwd)) (->> (with-root-parents t))))

(defn direct-genls
  "`t`'s direct parents through the edges visible from `context`: the types one `genl` edge
  leads up to, a stated `(genl t super)` or a cover declaration naming `t` as a part."
  [tax t context]
  (direct-neighbours tax :genl :fwd t context))

(defn direct-specs
  "`t`'s direct children through the edges visible from `context`."
  [tax t context]
  (direct-neighbours tax :genl :rev t context))

(defn direct-genls-global
  "`direct-genls` through every active edge, with no context scope."
  [tax t]
  (direct-neighbours tax :genl :fwd t nil))

(defn direct-specs-global
  "`direct-specs` through **every** active edge — no context scope."
  [tax t]
  (direct-neighbours tax :genl :rev t nil))

(def ^:private kind-rank
  "The precedence of a statement kind: a `:context` statement subsumes a `:value` one, and
  a `:value` one a `:predicate` one."
  {:context 3 :value 2 :predicate 1})

(defn- higher-kind
  "The higher-precedence of statement kinds `a` and `b`, nil ranking below every kind."
  [a b]
  (if (>= (long (get kind-rank a 0)) (long (get kind-rank b 0))) a b))

(defn- own-kind
  "What a statement whose functor is `f` states by itself, before its `genl` ancestors are
  read: `:context` for `cxTimeOf`, `:value` for an existence-bound predicate
  (`pr/existence-bound-predicates`), `:predicate` for an existence mark
  (`pr/existence-marks`), or nil."
  [f]
  (cond (= 'cxTimeOf f)                            :context
        (some #{f} pr/existence-bound-predicates) :value
        (some #{f} pr/existence-marks)            :predicate))

(defn- statement-kind*
  "`[kind memo]` for `f`: its `own-kind` combined with each direct `genl` parent's kind,
  extending `memo` with each functor read.  The parents are the active edges
  (`direct-genls-global`), the closure `genls-global` reads, read unscoped because a
  `genl` edge stated in any context changes what some context's existence checks read.
  `seen` stops a `genl` cycle a foreign store could hold."
  [tax memo f seen]
  (if-let [e (find memo f)]
    [(val e) memo]
    (let [[k memo]
          (reduce (fn [[k m] p]
                    (if (contains? seen p)
                      [k m]
                      (let [[kp m'] (statement-kind* tax m p (conj seen f))]
                        [(higher-kind k kp) m'])))
                  [(own-kind f) memo]
                  (direct-genls-global tax f))]
      [k (assoc memo f k)])))

(defn statement-kind
  "What a statement whose functor is `f` states for the existence checks: `:context` a
  context's time (`cxTimeOf`), `:value` a value's existence bound
  (`pr/existence-bound-predicates`), `:predicate` a predicate's classification
  (`pr/existence-marks`), or nil.  A functor's kind combines its own with its direct `genl`
  parents' kinds, so a bound stated by a spec of `startDate` reads as one.  The answer is
  memoized per functor in the taxonomy; `drop-statement-kinds` retires it when an edge
  moves.  The parents are read unscoped, since a `genl` edge in any context changes what
  some context's existence checks read."
  [tax f]
  (when (symbol? f)
    (let [kind-atom (:genl-kind @tax)]
      (if-let [e (find @kind-atom f)]
        (val e)
        (let [[k memo] (statement-kind* tax @kind-atom f #{})]
          (swap! kind-atom merge memo)
          k)))))

(defn- drop-statement-kinds
  "Retire the memoized statement kind of `f` and every active subtype of it, because the
  `genl` edge between `f` and `parent` moved: `f`'s inherited kind can move only when
  `parent`'s kind is non-nil, and each subtype inherits that move.  A nil `parent` kind
  leaves `f` and its subtypes unchanged, so nothing is walked."
  [tax f parent]
  (when (and (symbol? f) (some? (statement-kind tax parent)))
    (let [kind-atom (:genl-kind @tax)]
      (swap! kind-atom
             (fn [m]
               (loop [m m, stack [f], seen #{}]
                 (if-let [x (peek stack)]
                   (if (seen x)
                     (recur m (pop stack) seen)
                     (recur (dissoc m x)
                            (into (pop stack) (get-in @tax [:genl :rev x]))
                            (conj seen x)))
                   m))))))
  tax)

(defn- refresh-relation
  "Reconcile one relation's active edges with belief: an edge is active when some
  supporter is believed, and carries those supporters' contexts.  Applies the difference
  by three arms in order (deactivate, activate, retarget) and keeps only the edges whose
  state changes.  Scoped to `edges` (`moved-keys`) and `:dirty`, which it clears.  Answers
  `[t children]`, `children` the `genl` edges whose active state moved, so the caller
  retires the statement kind of each edge's child against its parent.  See
  docs/taxonomy.md, \"The belief reconcile is scoped to the moved region\"."
  [t rel-key believed? edges]
  (let [rel     (get t rel-key)
        touched (into (:dirty rel) edges)]
    (if (empty? touched)
      [t #{}]
      (let [have (:edges rel)
            ctxs (:edge-ctxs rel)
            ;; hash collections, never an array map: the arms meet their edges in hash order
            [t drops adds retarget]
            (reduce (fn [[t drops adds retarget] [a b :as e]]
                      (let [[t sup] (held-supporters t [rel-key a b])
                            t       (if (seq sup) (hold-pair t rel-key a b) t)
                            cs      (believed-ctxs sup believed?)]
                        (cond
                          (contains? have e)
                          (cond (empty? cs)         [t (conj! drops e) adds retarget]
                                (= cs (get ctxs e)) [t drops adds retarget]
                                :else               [t drops adds (assoc! retarget e cs)])
                          ;; an edge with a value endpoint stays inactive: `wff` refuses
                          ;; one at assert, and an older writer's store can hold one
                          (and (seq cs) (not (nm/value? a)) (not (nm/value? b)))
                          [t drops (assoc! adds e cs) retarget]
                          :else    [t drops adds retarget])))
                    [t (transient #{}) (transient (hash-map)) (transient (hash-map))]
                    touched)
            drops (persistent! drops)
            adds  (persistent! adds)
            t     (update t rel-key
                          (fn [rel]
                            (as-> (assoc rel :dirty #{}) r     ; this pass is what discharges them
                              (reduce (fn [r [a b :as e]]
                                        (-> r (deactivate a b) (update :edge-ctxs dissoc e)))
                                      r drops)
                              (reduce-kv (fn [r [a b :as e] cs]
                                           (-> r (activate a b) (set-edge-ctxs e cs)))
                                         r adds)
                              (reduce-kv set-edge-ctxs r (persistent! retarget)))))]
        [t (if (= rel-key :genl)
             (into #{} (concat drops (keys adds)))
             #{})]))))

;; The add writers take the asserting sentex's context; the one-shorter arity, for a probe
;; or a test, stores nil, which constrains everywhere.  A deletion takes no context.
(defn add-genl
  ([tax sub super handle] (add-genl tax sub super handle nil))
  ([tax sub super handle ctx]
   (let [sole (post! tax [:genl sub super] handle ctx)]
     (swap! tax add-edge :genl sub super handle sole)
     (drop-statement-kinds tax sub super))
   tax))
(defn del-genl! [tax sub super handle]
  (let [r (retire! tax [:genl sub super] handle)]
    (swap! tax del-edge :genl sub super handle r)
    (drop-statement-kinds tax sub super))
  tax)
(defn add-genlCx
  ([tax sub super handle] (add-genlCx tax sub super handle nil))
  ([tax sub super handle ctx]
   (let [sole (post! tax [:genlCx sub super] handle ctx)]
     (swap! tax add-edge :genlCx sub super handle sole))
   tax))
(defn del-genlCx! [tax sub super handle]
  (let [r (retire! tax [:genlCx sub super] handle)]
    (swap! tax del-edge :genlCx sub super handle r))
  tax)

;; ---- equality: rewriteOf / sameAs / equals, one partition ----------------
;; A partition, member → class and class → members and representative, over undirected
;; edges whose `rewriteOf` preference belongs to each supporter (docs/equality.md,
;; "Storage").  A union re-keys the joined class, so n asserts growing one class to n
;; cost Θ(n²); a deletion rebuilds the class it can split.

(defn- pair
  "The canonical undirected edge key for `a` and `b`.  Equality is symmetric, so
  `(sameAs A B)` and `(sameAs B A)` must land on one edge."
  [a b]
  (if (neg? (compare (term-key a) (term-key b))) [a b] [b a]))

(defn- pref-pair
  "The directed [preferred dispreferred] claim that naming `p` makes about edge
  [x y].  nil when `p` is nil (a `sameAs` / `equals` supporter names no preference)."
  [[x y] p]
  (cond (= p x) [x y]
        (= p y) [y x]))

(defn- idx-conj [idx k v] (update idx k (fnil conj #{}) v))
(defn- idx-disj [idx k v]
  (let [s (disj (get idx k #{}) v)]
    (if (seq s) (assoc idx k s) (dissoc idx k))))

(defn- class-members
  "The class `t` belongs to, or `#{t}` when nothing has merged it."
  [rel t]
  (if-let [r (get (:class rel) t)] (get (:members rel) r #{t}) #{t}))

(defn- class-rep
  "The representative of a class, from its members and the preference claims its active
  edges carry (docs/equality.md, \"Choosing the representative\"): the smallest head, a
  preferred term nothing deprecates; else, for a `rewriteOf` cycle `wff` refuses, the
  smallest preferred term; else the smallest member.  Each smallest is `class-min`'s, a
  constant before a reified constant.  Total."
  [rel members]
  (let [ps        (into #{}
                        (mapcat (fn [m] (mapcat #(get (:edge-prefs rel) % #{})
                                                (get (:edge-idx rel) m #{}))))
                        members)
        preferred (into #{} (map first) ps)
        heads     (set/difference preferred (into #{} (map second) ps))]
    (class-min (cond (seq heads) heads (seq preferred) preferred :else members))))

(defn- install-class
  "Install `members` as one class under its freshly-computed representative, dropping
  whatever classes those members used to key under."
  [rel members]
  (let [rep (class-rep rel members)]
    (-> rel
        (update :members #(apply dissoc % (keep (:class rel) members)))
        (assoc-in [:members rep] members)
        (update :class into (map (fn [t] [t rep])) members))))

(defn- components
  "The connected components the active edges induce on `terms`.  A term left with no
  active edge gets no component at all, so the key set matches what a from-scratch
  build produces — an unmerged term represents itself and is not stored."
  [rel terms]
  (let [nbrs (fn [t] (into #{} (mapcat identity) (get (:edge-idx rel) t #{})))]
    (loop [todo (into #{} (filter #(seq (get (:edge-idx rel) % #{}))) terms), acc []]
      (if-let [n (first todo)]
        (let [c (reach n nbrs)]
          (recur (set/difference todo c) (conj acc c)))
        acc))))

(defn- set-edge
  "Make edge `e` active carrying preference claims `ps`, unioning the two classes it
  joins.  Also the path a *second* supporter takes when it adds a preference to an
  edge that was already active: the partition does not move, the representative may."
  [rel [a b :as e] ps]
  (let [rel (-> rel
                (update :edges conj e)
                (update :edge-idx idx-conj a e)
                (update :edge-idx idx-conj b e)
                (update :edge-prefs #(if (seq ps) (assoc % e ps) (dissoc % e))))]
    (install-class rel (into (class-members rel a) (class-members rel b)))))

(defn- unset-edge
  "Deactivate edge `e`.  This is the half union-find cannot do: dropping an edge can
  **split** the class in two, so the class is torn down and rebuilt from the edges
  that survive it.  The work is bounded by the class, not by the relation."
  [rel [a b :as e]]
  (if-not (contains? (:edges rel) e)
    rel
    (let [members  (class-members rel a)               ; == (class-members rel b)
          old-reps (keep (:class rel) members)
          rel      (-> rel
                       (update :edges disj e)
                       (update :edge-idx idx-disj a e)
                       (update :edge-idx idx-disj b e)
                       (update :edge-prefs dissoc e)
                       ;; forget the class wholesale, then re-install whatever the
                       ;; surviving edges still hold together — one component if the
                       ;; edge was redundant, two if it was the only bridge, none at
                       ;; all if both ends are now isolated
                       (update :members #(apply dissoc % old-reps))
                       (update :class #(apply dissoc % members)))]
      (reduce install-class rel (components rel members)))))

(defn- edge-state
  "The preference claims believed supporters make about `e`, or nil when no believed
  sentex asserts the edge at all."
  [rel e]
  (let [live (into {} (remove (fn [[h _]] (contains? (:out rel) h)))
                   (get (:support rel) e))]
    (when (seq live)
      (into #{} (keep (fn [[_ p]] (pref-pair e p))) live))))

(defn- apply-edge
  "Reconcile one edge with what its believed supporters now say.  An edge whose state
  did not move adds no work — the common case for a settle that defeated nothing."
  [rel e]
  (let [want (edge-state rel e)
        have (when (contains? (:edges rel) e) (get (:edge-prefs rel) e #{}))]
    (cond (= want have) rel
          (nil? want)   (unset-edge rel e)
          :else         (set-edge rel e want))))

(def ^:private equality-move-readers
  "The readers `note-moved` keeps a copy of the moved terms for, each emptied by its own
  `take-equality-moves!`: `special/supersession-map` and `special/covered-merges`."
  [:supersessions :covers])

(defn- note-moved
  "Add the classes of edge `e`'s two ends to each reader's `:moved` set
  (`take-equality-moves!`).  Read after the edge is applied: a union's class holds both
  old classes, and a split's two classes make up the old one."
  [rel [a b]]
  (let [ms (into (class-members rel a) (class-members rel b))]
    (reduce (fn [r k] (update-in r [:moved k] (fnil into #{}) ms)) rel equality-move-readers)))

(defn- refresh-equality
  "Reconcile the equality partition with belief, scoped to the supporters `moved` names:
  `:out` is updated for `moved ∩ handles` and only their edges are re-applied, through
  `:handle-edge`, walked from the smaller side.  nil `moved` re-asks every supporter
  (`refresh-beliefs`' two-arity).  The edge of each supporter whose `:out` entry flipped
  is noted in `:moved`, and each supporter that left `:out` joins `:believed-again`
  (`take-believed-again!`)."
  [rel believed? moved]
  (if-not (moved-touches? moved (:handles rel))
    rel
    (let [he       (:handle-edge rel)
          affected (cond (nil? moved) (vec (keys he))
                         (and (counted? moved) (<= (count moved) (count he)))
                         (filterv #(contains? he %) moved)
                         :else (filterv #(contains? moved %) (keys he)))
          out      (:out rel)
          flipped  (filterv #(not= (contains? out %) (not (believed? %))) affected)
          back     (filterv #(contains? out %) flipped)
          rel      (reduce (fn [r h]
                             (if (contains? out h)
                               (update r :out disj h)
                               (update r :out conj h)))
                           rel flipped)
          rel      (reduce apply-edge rel (if (nil? moved)
                                            (keys (:support rel))
                                            (distinct (keep he affected))))]
      (cond-> (reduce note-moved rel (distinct (keep he flipped)))
        (seq back) (update :believed-again (fnil into #{}) back)))))

(defn equality-partition
  "Compute `{:class :members}` from scratch, given the active undirected `edges` and
  the active `[preferred dispreferred]` claims.

  This is the **reference implementation**, the equality analogue of `closures`: the
  incremental union above and the class-local rebuild below must agree with it edge
  for edge, and the oracle test in `taxonomy_test` checks exactly that after every
  edit of a random sequence."
  [edges prefs]
  (let [rel (reduce (fn [r [a b :as e]]
                      (-> r (update :edges conj e)
                          (update :edge-idx idx-conj a e)
                          (update :edge-idx idx-conj b e)))
                    (empty-equality) edges)
        rel (reduce (fn [r [p d :as pp]]
                      (update-in r [:edge-prefs (pair p d)] (fnil conj #{}) pp))
                    rel prefs)]
    (-> (reduce install-class rel (components rel (into #{} (mapcat identity) edges)))
        (select-keys [:class :members]))))

(defn add-equality
  "Record `handle` as asserting that `a` and `b` denote one thing, merging their
  classes.  `preferred` names the term a `rewriteOf` puts on top (`a`, `b`, or nil
  for `sameAs` / `equals`, which deprecate nothing)."
  [tax a b handle preferred]
  (let [e (pair a b)]
    (swap! tax update :equality
           (fn [rel] (-> rel
                         (assoc-in [:support e handle] preferred)
                         (update :handles conj handle)
                         (update :handle-edge assoc handle e)
                         (update :out disj handle)
                         (apply-edge e)
                         (note-moved e)))))
  tax)

(defn del-equality!
  "Drop `handle`'s support for the merge of `a` and `b`.  The merge survives while any
  other sentex still asserts it; when the last one goes the class splits back into
  whatever its remaining edges still connect."
  [tax a b handle]
  (let [e (pair a b)]
    (swap! tax update :equality
           (fn [rel]
             (let [hs (dissoc (get-in rel [:support e] {}) handle)]
               (-> (if (seq hs)
                     (assoc-in rel [:support e] hs)
                     (update rel :support dissoc e))
                   (update :handles disj handle)
                   (update :handle-edge dissoc handle)
                   ;; a retracted supporter is no supporter, believed or defeated:
                   ;; `:out` is read against `:support`, so a stale member costs a
                   ;; set entry per retracted-while-defeated merge for the KB's life
                   (update :out disj handle)
                   (apply-edge e)
                   (note-moved e))))))
  tax)

(defn equality-moves?
  "Does `reader` hold moved terms `take-equality-moves!` has not taken?"
  [tax reader]
  (boolean (seq (get-in @tax [:equality :moved reader]))))

(defn take-equality-moves!
  "Empty `reader`'s copy of the equality partition's moved terms and return it: every
  term in the class of either end of an edge a supporter joined, left, or moved in or out
  of belief on since `reader`'s last call, read after the edge was applied.  A term whose
  class, representative or scoped class moved is among them, and so is a term whose class
  did not move.  nil when nothing moved.  The readers (`equality-move-readers`) are
  `:supersessions`, for `special/supersession-map`, and `:covers`, for
  `special/covered-merges`."
  [tax reader]
  (let [m (get-in @tax [:equality :moved reader])]
    (when (seq m)
      (swap! tax update :equality
             (fn [rel] (let [left (dissoc (:moved rel) reader)]
                         (if (seq left) (assoc rel :moved left) (dissoc rel :moved)))))
      m)))

(defn take-believed-again!
  "Empty and return the equality supporters `refresh-equality` found believed since the
  last call while `:out` held them, or nil when there are none.  A supporter is in `:out`
  only after a reconcile found it disbelieved, so each of these became believed by a
  relabel and not by its arrival (`special/believed-again-sweeps`)."
  [tax]
  (let [hs (get-in @tax [:equality :believed-again])]
    (when (seq hs)
      (swap! tax update :equality dissoc :believed-again)
      hs)))

(defn representative
  "The term that stands for `term`'s equivalence class — `term` itself when nothing
  has merged it."
  [tax term]
  (get-in @tax [:equality :class term] term))

(defn scoped-class
  "`[members representative]` for `term` over the equality edges some supporter
  `visible?` admits, elected by `class-rep`'s rule over the visible preference claims.
  Recomputed per call rather than filtered from the global partition, since dropping an
  edge can split a class: `A~B~C` with only `A~B` visible is the class `{A B}`."
  [tax term visible?]
  (let [rel  (:equality @tax)
        out  (:out rel #{})
        vis  (fn [e] (some (fn [[h _]] (and (not (contains? out h)) (visible? h)))
                           (get (:support rel) e {})))
        nbrs (fn [t] (into #{} (comp (filter vis) (mapcat identity))
                           (get (:edge-idx rel) t #{})))
        members (reach term nbrs)]
    (if (= 1 (count members))
      [members term]
      (let [ps (into #{}
                     (comp (mapcat (fn [m] (get (:edge-idx rel) m #{})))
                           (distinct)
                           (filter vis)
                           (mapcat (fn [e]
                                     (keep (fn [[h p]]
                                             (when (and (not (contains? out h)) (visible? h))
                                               (pref-pair e p)))
                                           (get (:support rel) e {})))))
                     members)
            preferred (into #{} (map first) ps)
            heads     (set/difference preferred (into #{} (map second) ps))]
        [members (class-min (cond (seq heads) heads (seq preferred) preferred :else members))]))))

(defn scoped-path-supporters
  "The supporters of one path joining `a` and `b` over the equality edges some supporter
  `visible?` admits, as a vector holding each edge's admitted supporters in path order;
  nil when no such path joins them.  The path is a shortest one, searched breadth-first
  with each term's edges in content order, so the path chosen does not depend on the
  order the edges arrived in."
  [tax a b visible?]
  (when (not= a b)
    (let [rel  (:equality @tax)
          out  (:out rel #{})
          sup  (fn [e] (into (sorted-set)
                             (keep (fn [[h _]] (when (and (not (contains? out h)) (visible? h)) h)))
                             (get (:support rel) e {})))
          ekey (memoize (fn [e] (mapv term-key e)))]
      (let [{:keys [found tree]}
            (graph/bfs-tree [[a nil]]
                            (fn [t prev]
                              (for [e (sort-by ekey compare (get (:edge-idx rel) t #{}))
                                    :let [[x y] e, n (if (= x t) y x)]
                                    :when (and (not (contains? prev n)) (seq (sup e)))]
                                [n [t e]]))
                            #(= % b))]
        (when found
          (loop [t b acc ()]
            (if-let [[p e] (get tree t)] (recur p (conj acc (sup e))) (vec acc))))))))

(defn path-alternatives
  "The handle sets a path's per-edge supporter sets give (`scoped-path-supporters`): one
  supporter of each edge, in every combination."
  [path]
  (reduce (fn [acc hs] (for [a acc, h hs] (conj a h))) [#{}] path))

(defn class-fully-visible?
  "Does `visible?` admit every believed supporter of every active edge in `term`'s class?
  Then the scoped election equals the global one, and a caller takes `representative`'s
  map lookup.  The test is per supporter, not per edge: hiding only the `rewriteOf` of an
  edge that a `sameAs` also supports keeps the class and moves the head."
  [tax term visible?]
  (let [rel (:equality @tax)
        out (:out rel #{})]
    (every? (fn [m]
              (every? (fn [e]
                        (every? (fn [[h _]] (or (contains? out h) (visible? h)))
                                (get (:support rel) e {})))
                      (get (:edge-idx rel) m #{})))
            (get (:members rel) (get (:class rel) term term) #{term}))))

(defn same-class? "Do `a` and `b` denote the same thing?" [tax a b]
  (= (representative tax a) (representative tax b)))

(defn equiv-class "Every term known equal to `term`, incl. itself." [tax term]
  (let [rel (:equality @tax)]
    (get (:members rel) (get (:class rel) term term) #{term})))

(defn class-supporters
  "The supporters, believed or not, of every active edge in `term`'s class."
  [tax term]
  (let [rel (:equality @tax)]
    (into #{} (comp (mapcat #(get (:edge-idx rel) % #{}))
                    (distinct)
                    (mapcat #(keys (get (:support rel) %))))
          (class-members rel term))))

(defn retirable?
  "Can some reader's scoped election (`scoped-class`) retire `term`?  Every merged member
  but the representative can.  The representative can when a `rewriteOf` names it
  preferred and its class holds a supporter that is not such a claim: a reader that sees
  that supporter and not the claim elects another member.  A representative no claim
  names preferred is the smallest member, and every reader's election keeps it."
  [tax term]
  (let [head (representative tax term)]
    (or (not= term head)
        (let [rel    (:equality @tax)
              claims (for [m      (equiv-class tax term)
                           e      (get (:edge-idx rel) m)
                           [_ p]  (get (:support rel) e)]
                       (= head (first (pref-pair e p))))]
          (boolean (and (some true? claims) (some false? claims)))))))

(defn merged?
  "Has anything merged `term` at all?  The O(1) presence check every scoped read takes
  first: a KB with no equalities, and a term in none of them, never pays for
  `scoped-class`."
  [tax term]
  (boolean (seq (get-in @tax [:equality :edge-idx term]))))

(defn merged-terms
  "Every symbol of an equality class of two or more, read unscoped."
  [tax]
  (into #{} (comp (filter next) cat) (vals (get-in @tax [:equality :members]))))

(defn merged-term-pred
  "A `term -> boolean` closed over one snapshot of the partition, or nil when the closure
  is empty, so a caller filtering every symbol of an answer set drops the filter
  outright for a KB that has merged nothing."
  [tax]
  (let [rel (:equality @tax)]
    (when (seq (:edges rel))
      (let [idx (:edge-idx rel)]
        (fn [term] (contains? idx term))))))

(defn deprecated?
  "Did a believed `rewriteOf` name `term` the dispreferred side?  False for a `sameAs`
  or `equals` member.  With `visible?`, only the supporters that reader admits count,
  read per supporter, since one edge may carry a `rewriteOf` and a `sameAs` at once."
  ([tax term] (deprecated? tax term nil))
  ([tax term visible?]
   (let [rel (:equality @tax)]
     (boolean
      (some (fn [e]
              (if-not visible?
                (some (fn [[_ d]] (= d term)) (get (:edge-prefs rel) e))
                (some (fn [[h p]]
                        (and (not (contains? (:out rel #{}) h))
                             (visible? h)
                             (= term (second (pref-pair e p)))))
                      (get (:support rel) e {}))))
            (get (:edge-idx rel) term #{}))))))

(defn- edge-pref-claims
  "The `[preferred dispreferred]` rewriteOf claims on edge `e` — all of them unscoped,
  only the ones `visible?` admits.  A `sameAs` / `equals`-only edge
  yields none, since its supporters name no preference (`pref-pair` returns nil)."
  [rel e visible?]
  (if-not visible?
    (get (:edge-prefs rel) e #{})
    (into #{}
          (keep (fn [[h p]]
                  (when (and (not (contains? (:out rel #{}) h)) (visible? h))
                    (pref-pair e p))))
          (get (:support rel) e {}))))

(defn spelling-representative
  "`term`'s representative over the `rewriteOf` edges alone, a `sameAs` / `equals` merge
  not followed: the mention read `res/representative-term` takes inside a quoted
  position.  Elected by `class-rep`'s rule over the `rewriteOf`-connected component, a
  constant before a reified constant (`class-min`); a term no `rewriteOf` touches is
  returned unchanged.  With `visible?`, only the believed
  edges that reader admits count."
  ([tax term] (spelling-representative tax term nil))
  ([tax term visible?]
   (let [rel (:equality @tax)]
     (loop [seen #{term} frontier [term] claims #{}]
       (if-let [t (peek frontier)]
         (let [cs  (into #{}
                         (mapcat #(edge-pref-claims rel % visible?))
                         (get (:edge-idx rel) t #{}))
               nxt (into #{} (comp (mapcat (fn [[p d]] [p d])) (remove seen)) cs)]
           (recur (into seen nxt) (into (pop frontier) nxt) (into claims cs)))
         (let [preferred  (into #{} (map first) claims)
               deprecated (into #{} (map second) claims)
               heads      (set/difference preferred deprecated)]
           (cond (seq heads)     (class-min heads)
                 (seq preferred) (class-min preferred)
                 :else           term)))))))

(defn equality-edges [tax] (get-in @tax [:equality :edges] #{}))

(defn equality-prefs
  "Every active `[preferred dispreferred]` claim — the directed `rewriteOf` graph,
  flattened out of the per-edge preference sets.  `wff` walks it to reject a cycle;
  nothing else needs the direction, since the partition itself is undirected."
  [tax]
  (into #{} (mapcat identity) (vals (get-in @tax [:equality :edge-prefs] {}))))

(defn equality-supporters
  "The handles of the believed sentexes asserting an active equality edge incident on
  `term`: the equalities migration reads a reader's copy's witnesses from."
  [tax term]
  (let [rel (:equality @tax)]
    (into #{}
          (comp (mapcat (fn [e] (keys (get (:support rel) e {}))))
                (remove (:out rel #{})))
          (get (:edge-idx rel) term #{}))))

;; ---- schematic rewrite rules (oriented equational rewriting) -------------
;; A schematic `(equals L R)` is oriented once (`vaelii.impl.rewrite/orient`) into a
;; rewrite `[lhs rhs]` and cached here with its handle and context.  `:rewrite-active` is
;; the believed subset of `:rewrite-support`, reconciled by `refresh-beliefs`.

(defn add-rewrite-rule
  "Cache the oriented rewrite `lhs → rhs` asserted by equation `handle` in `context`.
  Recorded in both the support map (for revival) and the active map (assumed believed
  on assert; a settle reconciles)."
  [tax handle lhs rhs context]
  (let [entry {:handle handle :lhs lhs :rhs rhs :context context}]
    (swap! tax (fn [t] (-> t
                           (assoc-in [:rewrite-support handle] entry)
                           (assoc-in [:rewrite-active handle] entry)))))
  tax)

(defn del-rewrite-rule!
  "Drop equation `handle`'s rewrite rule entirely — the last (and only) supporter is
  gone, so the rule leaves both maps."
  [tax handle]
  (swap! tax (fn [t] (-> t
                         (update :rewrite-support dissoc handle)
                         (update :rewrite-active dissoc handle))))
  tax)

(defn rewrite-rules
  "The active oriented rewrite rules: a seq of `{:handle :lhs :rhs :context}` for every
  schematic equation currently believed, which `vaelii.impl.kb/rewrite-term` reads to
  normalize terms.  Empty is the presence check that keeps normalization a no-op.
  Content-ordered by LHS then RHS (`nm/compare-form`, never printed), and memoized in the
  `:rewrite-order` side atom keyed by the identity of the `:rewrite-active` map.  See
  docs/equational.md, \"Order independence\"."
  [tax]
  (let [t      @tax
        active (:rewrite-active t)
        memo   (:rewrite-order t)
        cur    @memo]
    (if (identical? active (:for cur))
      (:rules cur)
      (let [rs (nm/sort-by-content-key (juxt :lhs :rhs) (vals active))]
        (reset! memo {:for active :rules rs})
        rs))))

(defn- refresh-rewrite
  "Reconcile `:rewrite-active` with belief: a rule is active iff its equation handle is
  believed.  Recomputed rather than diffed — the rule set is tiny."
  [t believed? moved]
  (if-not (moved-touches? moved (:rewrite-support t))
    t
    (assoc t :rewrite-active
           (into {} (filter (fn [[h _]] (believed? h))) (:rewrite-support t)))))

(defn- names-a-value?
  "Does flat-cache key `k` name a value (`nm/value?`) where its declaration names a type,
  a predicate or a function?  `wff` refuses such a declaration at assert, and an older
  writer's store can hold one; its key stays inactive."
  [[kind a b]]
  (case kind
    (:disjoint :diachronic :sib-exception :inverse) (some nm/value? a)      ; a = #{x y}
    (:metatype :sib-disjoint :distinct) (nm/value? a)
    :prop                               (nm/value? b)           ; b = pred
    (:genl-inverse :meet)               (or (nm/value? a) (nm/value? b))
    :cover                              (let [[whole parts] a]
                                          (or (nm/value? whole) (some nm/value? parts)))
    false))

(defn- refresh-cache-support
  "Reconcile the six flat caches (`disjoint`, the disjoint metatypes and their members,
  the sibling-disjoint marks, the `siblingDisjointException` pairs, the predicate
  properties, `inverse`) with current belief, as `refresh-relation`
  does for genl.  Each key in `ks` (`moved-keys`) and `:cache-dirty` is active iff some
  stored supporter is believed; install or uninstall its entry through `cache-install` /
  `cache-uninstall`, the assert path's own fns.  Every op is idempotent.  Discharges
  `:cache-dirty`.  A key with no stored supporter left is skipped."
  [t believed? ks]
  (let [touched (into (:cache-dirty t) ks)]
    (if (empty? touched)
      t
      (reduce (fn [t k]
                (let [[t sup] (held-supporters t k)]
                  (if (seq sup)
                    (let [cs (believed-ctxs sup believed?)]
                      (-> (if (and (seq cs) (not (names-a-value? k)))
                            (cache-install t k)
                            (cache-uninstall t k))
                          ;; the flat-cache twin of refresh-relation's third arm: an entry
                          ;; that stays active can still change contexts when one of
                          ;; several supporters moves belief
                          (set-cache-ctxs k cs)))
                    t)))
              (assoc t :cache-dirty #{})    ; this pass is what discharges them
              touched))))

(defn- key-edges
  "The edges `[a b]` of relation `rel-key` among the taxonomy keys `ks`."
  [ks rel-key]
  (into #{} (comp (filter #(= rel-key (nth % 0))) (map (fn [[_ a b]] [a b]))) ks))

(defn refresh-beliefs
  "Reconcile the cached relations with current belief: an edge or flat-cache entry is
  active iff some sentex asserting it is IN (`believed?`, `jtms/in?` at both callers).  Called after a relabel (from
  `settle`).  `moved` is the set of handles whose belief just flipped (`jtms/touched`, a
  superset): the two transitive relations and the flat caches scope by it (`moved-keys`);
  the equality partition and rewrite rules run a presence check (`moved-touches?`).  `nil`
  reconciles every key with a stored supporter, for a caller holding no region
  (`core/recover`).  The supersession pass widens its region by hand.  See docs/taxonomy.md,
  \"The belief reconcile is scoped to the moved region\"."
  ([tax believed?] (refresh-beliefs tax believed? nil))
  ([tax believed? moved]
   ;; `recover` is the only caller holding no region
   (with-open [_ (progress/start ::reconcile (str (if (nil? moved) "recover" "settle")
                                                  ": reconcile the taxonomy with belief")
                                 nil)]
     (let [children (volatile! #{})]
       (swap! tax (fn [t]
                    (let [[t ks] (moved-keys t moved)
                          g-es   (key-edges ks :genl)
                          cx-es  (key-edges ks :genlCx)
                          [t g-kids] (refresh-relation t :genl believed? g-es)
                          [t _]      (refresh-relation t :genlCx believed? cx-es)]
                      (vswap! children into g-kids)
                      (-> t
                          (update :equality refresh-equality believed? moved)
                          (refresh-rewrite believed? moved)
                          (refresh-cache-support believed?
                                                 (into #{} (filter #(of-relation? :flat %)) ks))))))
       (doseq [[a b] @children] (drop-statement-kinds tax a b))))
   tax))

(defn clear-relations!
  "Drop every cache and the supporter cache, so `recover` rebuilds them from the durable
  store and a stale entry (a disjoint pair, a property, an inverse, an equality merge)
  cannot outlive its sentex.  The supporters are stored content in the index and stay."
  [tax]
  (swap! tax (comp #(update % :epoch (fnil inc 0)) assoc)
         :genl (empty-relation) :genlCx (empty-relation)
         :equality (empty-equality)
         :disjoint #{} :disjoint-index {} :diachronic-index {} :disjoint-metatypes #{} :metatype-members {}
         :sibling-disjoint #{} :sib-exception-index {}
         :covers {} :cover-parts {} :partitions #{}
         :props {} :compound-targets #{}
         :rewrite-view-consumers {:gen 0 :antecedents #{} :watched #{}}
         :inverse {} :negates {} :genl-inverse-down {} :genl-inverse-up {} :functional-in-arg {} :commuting {} :meet {} :distinct {} :extents {} :slices {} :slice-decls {} :slice-orders {} :slice-loops {} :slice-loops-owed? false :slice-held {} :slice-apart {} :slice-moved #{} :slice-was nil
         :cache-dirty #{} :cache-ctxs {}
         :supporters empty-supporters
         :cache-moves (journal/restart nil)
         :rewrite-support {} :rewrite-active {})
  ;; the read memo is keyed by `:gen`, which the fresh `empty-relation`s reset to 0, so
  ;; it is dropped too; dropping `:rewrite-order` releases the rules it retains
  (reset! (:closure-memo @tax) {})
  (caches/lru-clear! (:closure-lru @tax))
  (reset! (:rewrite-order @tax) nil)
  (reset! (:genl-kind @tax) {})
  tax)

;; ---- introspection: reads of the cached state --------------------------

(defn genl-edges   [tax] (get-in @tax [:genl :edges] #{}))
(defn genlCx-edges [tax] (get-in @tax [:genlCx :edges] #{}))

(defn edge-contexts
  "The supporting contexts of active edge `e` in relation `rel-key`, as a set: its
  `:edge-ctxs` (docs/taxonomy.md, \"The closures are derived state\").  nil in the set is
  a supporter with no recorded context.  Empty when the edge is not active."
  [tax rel-key e]
  (get-in @tax [rel-key :edge-ctxs e] #{}))

(defn derives-from?
  "Does `handle` install a taxonomy key (`keys-of`): a `genl` or `genlCx` edge, or a
  flat-cache entry?  An equality supporter installs none."
  [tax handle]
  (boolean (seq (keys-of @tax handle))))

(defn cache-contexts
  "The supporting contexts of flat-cache entry `k` (`[:disjoint #{a b}]`,
  `[:prop kind pred]`, …) — the flat-cache twin of `edge-contexts`."
  [tax k]
  (get-in @tax [:cache-ctxs k] #{}))

(defn asserting-contexts-among
  "The contexts of `ctxs` that state a `genl` edge or a flat-cache declaration, as a set:
  `census-in` over the two, with no belief callback."
  [tax ctxs]
  (let [t  @tax
        cs (set ctxs)]
    (into (first (census-in t :genl cs)) (first (census-in t :flat cs)))))

(defn grounds-stated-in
  "The handles stated in a context of `ctxs` whose functor states a `genl` edge or a
  flat-cache declaration (`census-functors`).  A raw taxonomy's store holds no predicate
  extent, so there it answers every handle stated in `ctxs`."
  [tax ctxs]
  (let [t   @tax
        idx (:index t)]
    (if (:raw? t)
      (into [] (mapcat #(reads/as-stored-in-context idx %)) ctxs)
      (into [] (mapcat #(reads/as-stored-with-functor-in idx % (set ctxs)))
            (sort (into (census-functors t :genl) (census-functors t :flat)))))))

(defn- supporter-scope
  "The scope `scope-admits-supporter?` reads for a reader at `context` while an `except`
  is stored: the reader's ancestor set, the reader, and the belief-plus-`except` callback."
  [tax t context]
  {:contexts (context-up tax context) :context context :supporter-visible? (visible-fn t)})

(defn- reader-scope
  "The inputs a supporter read at `context` takes once: nil for an unscoped `context`,
  else the reader's `genlCx` ancestor set, or the supporter scope while an `except` or
  placed `defeat` is stored (`supporter-filter-active?`)."
  [tax t context]
  (when (scoped-context? context)
    (if (supporter-filter-active? t)
      {:scope (supporter-scope tax t context)}
      {:up (context-up tax context)})))

(defn- visible-supporter?
  "Does a reader with the read scope `s` (`reader-scope`) see the stored supporter `[h c]`?"
  [s h c]
  (if-let [scope (:scope s)]
    (scope-admits-supporter? scope h c)
    (or (nil? c) (contains? (:up s) c))))

(defn reader-sees-supporter?
  "Does a reader at `context` see the stored supporter `[h c]`?  Every supporter answers
  for an unscoped `context`.  Otherwise the supporter is visible when its context is in
  the reader's `genlCx` ancestor set, read through `scope-admits-supporter?` while an
  `except` or placed `defeat` is stored (`supporter-filter-active?`).  The caller filters
  belief."
  [tax h c context]
  (let [t @tax
        s (reader-scope tax t context)]
    (if s (visible-supporter? s h c) true)))

(defn reader-contexts
  "The contexts a supporter read at `context` reads: the reader's `genlCx` ancestor set,
  or `p/every-context` for an unscoped `context`."
  [tax context]
  (if (scoped-context? context)
    (context-up tax context)
    p/every-context))

(defn visible-supporters
  "The handles of flat-cache entry `k`'s recorded supporters a reader at `context` sees:
  each stated in `context`'s ancestor set or with no recorded context, read through
  `scope-admits-supporter?` while an `except` or placed `defeat` is stored
  (`supporter-filter-active?`).  Every supporter for an unscoped `context`.  The caller
  filters belief, except where that check reads it."
  [tax k context]
  (let [t @tax
        sup (supporters-of t k)
        s   (when (seq sup) (reader-scope tax t context))]
    (if (nil? s)
      (set (keys sup))
      (into #{} (keep (fn [[h c]] (when (visible-supporter? s h c) h))) sup))))

(defn flat-contexts
  "Every flat-cache entry's supporting contexts (`cache-contexts`), as one map.  A caller
  diffs two of them where `flat-moves` does not reach back (docs/nmtms.md)."
  [tax]
  (:cache-ctxs @tax))

(defn flat-moves
  "`[pos moved]`: the position of the journal `set-cache-ctxs` writes, and the flat-cache
  keys whose supporting contexts moved since the position `since` (an earlier `pos`), nil
  when the journal does not reach back that far or `since` is nil."
  [tax since]
  (let [j (:cache-moves @tax)]
    [(journal/position j) (when (some? since) (journal/since j since))]))

(defn installed-keys
  "The taxonomy keys the stored handle `h` installs, as a set, every family included."
  [tax h]
  (keys-of @tax h))

(defn supported-keys
  "The flat-cache keys the handles `hs` support, as a set."
  [tax hs]
  (let [t @tax]
    (into #{} (comp (mapcat #(keys-of t %)) (filter #(of-relation? :flat %))) hs)))

(defn separation-ends
  "The types at or below which a move of flat-cache entry `k` can change `disjoint?`: the
  pair of a `disjoint` or `siblingDisjointException` key, a `sibling_disjoint` parent, a
  metatype's members, a member, and a cover's whole and parts.  nil for a key no
  separation reads."
  [tax k]
  (case (first k)
    (:disjoint :diachronic :sib-exception) (set (second k))
    :sib-disjoint              #{(second k)}
    :metatype                  (get-in @tax [:metatype-members (second k)] #{})
    :member                    #{(nth k 2)}
    :cover                     (let [[whole parts] (second k)] (conj (set parts) whole))
    nil))

(defn- entry-visibility
  "`(fn [k])` answering whether flat-cache entry `k` has a supporter the reader at
  `context` sees.  The whole-KB presence check and the reader's ancestor set are read at
  build, at most once each.  A set `context` is the ancestor set itself; `own-reading`
  reads each supporter at its own context; an unscoped `context` sees every supporter."
  [tax context]
  (cond
    (set? context)
    (fn [k] (ctxs-visible? (get-in @tax [:cache-ctxs k]) context))

    (own-reading? context)
    (let [t @tax]
      (if-not (supporter-filter-active? t)
        (fn [_] true)
        (let [vis? (visible-fn t)]
          (fn [k] (boolean (some (fn [[h c]] (or (nil? c) (vis? h c)))
                                 (supporters-of t k)))))))

    (not (scoped-context? context))
    (fn [_] true)

    :else
    (let [t @tax]
      (if (supporter-filter-active? t)
        (let [scope (supporter-scope tax t context)]
          (fn [k] (boolean (some (fn [[h c]] (scope-admits-supporter? scope h c))
                                 (supporters-of t k)))))
        (let [up (closure-of tax :genlCx :fwd context)]
          (fn [k] (ctxs-visible? (get-in t [:cache-ctxs k]) up)))))))

(defn- delayed-entry-visibility
  "`entry-visibility` at `context`, built at the first key asked, for a caller that may
  test no entry."
  [tax context]
  (let [d (delay (entry-visibility tax context))]
    (fn [k] ((force d) k))))

(defn- cache-entry-visible?
  "Does a reader at `context` believe a supporter of the cached flat-cache entry `k`?
  A set `context` is the ancestor set itself (`ctxs-visible?`); an unscoped `context`
  sees every supporter; `own-reading` reads each supporter at its own context."
  [tax k context]
  ((entry-visibility tax context) k))

(defn types
  "Every node of an active `genl` edge, as a set: an edge with an IN supporter, a defeated
  one included.  With `context`, only the nodes of the edges visible from it."
  ([tax] (get-in @tax [:genl :nodes] #{}))
  ([tax context]
   (let [rel   (:genl @tax)
         scope (relation-scope tax :genl context)]
     (if (nil? scope)
       (:nodes rel)
       (let [t      @tax
             ectxs  (:edge-ctxs rel)
             visible? (if (map? scope)
                        (fn [[a b]] (some (fn [[h c]] (scope-admits-supporter? scope h c))
                                          (supporters-of t [:genl a b])))
                        (fn [e] (ctxs-visible? (get ectxs e) scope)))]
         (into #{} (comp (filter visible?) (mapcat identity)) (:edges rel)))))))
(defn contexts     [tax] (context-nodes @tax))
(defn disjoint-pairs [tax] (:disjoint @tax))

(defn separation-inputs
  "What a separation or a cover over two types reads of `tax` besides the `genl` closures,
  as one vector compared with `=`: the separating, diachronically separating and covering
  declarations and, unless `exceptions?` is false, the `siblingDisjointException`
  exemptions.  A declaration moving replaces its kind's value, so an unchanged kind
  compares on identity (`separation-moves`, `cover-moves`)."
  ([tax] (separation-inputs tax true))
  ([tax exceptions?]
   (let [t @tax]
     (cond-> [(:disjoint t) (:disjoint-metatypes t) (:metatype-members t)
              (:sibling-disjoint t) (:diachronic-index t) (:partitions t) (:covers t)]
       exceptions? (conj (:sib-exception-index t))))))

(defn separation-moves
  "The types whose separations can differ between two `separation-inputs` values `old` and
  `new`, as a set: the pair of each `disjoint`, `diachronicallyDisjoint` and
  `siblingDisjointException` entry one holds and the other does not, the members of a
  disjoint metatype that moved and each member that moved, a `sibling_disjoint` parent
  that moved, and the parts of a partition that moved.  A type whose global `genls` hold
  none of them reads the same separation of every partner under both values.  A cover
  moving adds no type.  A kind's entries are read only when the two values hold different
  ones."
  [old new]
  (let [[dj mt mm sib dia parts _ exc]       old
        [dj' mt' mm' sib' dia' parts' _ exc'] new
        moved   (fn [a b] (when-not (identical? a b)
                            (concat (remove #(contains? b %) a) (remove #(contains? a %) b))))
        changed (fn [a b] (when-not (identical? a b)
                            (filter #(not= (get a %) (get b %)) (distinct (concat (keys a) (keys b))))))]
    (-> #{}
        (into cat (moved dj dj'))
        (into (mapcat #(concat (get mm %) (get mm' %))) (moved mt mt'))
        (into (mapcat #(moved (get mm %) (get mm' %))) (changed mm mm'))
        (into (moved sib sib'))
        (into (mapcat #(cons % (moved (get dia %) (get dia' %))) (changed dia dia')))
        (into (mapcat second) (moved parts parts'))
        (into (mapcat #(cons % (moved (get exc %) (get exc' %)))) (changed exc exc')))))

(defn cover-moves
  "The wholes of the covering declarations one of two `separation-inputs` values `old` and
  `new` holds and the other does not, as a set.  Reads the cover declarations only when the two
  values hold different ones."
  [old new]
  (let [a (nth old 6) b (nth new 6)]
    (if (identical? a b)
      #{}
      (into #{} (filter #(not= (get a %) (get b %))) (concat (keys a) (keys b))))))

(defn- logged-since
  "The members logged under `log-key` of `rel` after generation `gen`, as a set."
  [rel log-key gen]
  (let [ms (get rel log-key)
        es (if (sorted? ms) (subseq ms > gen) (filter #(> (key %) gen) ms))]
    (persistent! (reduce (fn [acc [_ xs]] (reduce conj! acc xs)) (transient #{}) es))))

(defn moves-since
  "The lower ends of the edges of relation `rel-key` whose activation or supporting
  contexts moved after generation `gen` (`note-move`), as a set: a closure that moved
  since `gen` is one of a node at or below one of them.  A rebuild (`clear-relations!`)
  restarts the generation and the log (`relation-epoch`)."
  [tax rel-key gen]
  (logged-since (get @tax rel-key) :moves gen))

(defn shrinks-since
  "The lower ends of the edges of relation `rel-key` that left the active set, or whose
  supporting contexts moved, after generation `gen` (`note-shrink`), as a set: the ends
  of `moves-since` that did not only gain edges.  A relation whose log predates the
  shrink log (an image written before it) reads every moved end."
  [tax rel-key gen]
  (let [rel (get @tax rel-key)]
    (if (:shrinks rel)
      (logged-since rel :shrinks gen)
      (moves-since tax rel-key gen))))

(defn grows-since
  "The edges `[a b]` of relation `rel-key` that entered the active set after generation
  `gen` (`note-grow`), as a set, nil when the relation keeps no such log."
  [tax rel-key gen]
  (let [rel (get @tax rel-key)]
    (when (:grows rel) (logged-since rel :grows gen))))

(defn relation-gen
  "The generation counter of relation `rel-key` (`:genl` / `:genlCx`), bumped on every
  edge change: the memo key of a value derived from its closures."
  [tax rel-key]
  (get-in @tax [rel-key :gen] 0))

(defn relation-epoch
  "How many times `clear-relations!` has rebuilt `tax`'s relations.  A rebuild restarts
  each `relation-gen` at 0, so a key that must not compare equal across a `recover`
  carries this beside the generations (`special/taxonomy-generations`)."
  [tax]
  (:epoch @tax 0))

;; ---- genl (types) --------------------------------------------------------
;; Each read has a scoped form and a `-global` form (docs/taxonomy.md, "The global
;; readers, and who may use one").

(defn genls-global
  "Supertypes of `t`, incl `t`, through every active edge, with no context scope."
  [tax t]
  (closure-of tax :genl :fwd t))

(defn genls
  "Supertypes of `t`, incl `t`, through the edges visible from `context`.  `genls-global`
  is the unscoped read."
  [tax t context]
  (if-some [scope (relation-scope tax :genl context)]
    (closure-of-vis tax :genl :fwd t scope)
    (closure-of tax :genl :fwd t)))

(defn genls-asserted-in
  "Supertypes of t, incl t, through the active edges some supporter asserts from a
  context in the set `ctxs`, with no belief callback.  A predicate `genl` edge is forced
  monotonic, so for a predicate this is `genls` from a reader whose ancestor set is
  `ctxs`.  It reads no belief, so a caller that must not re-enter the supporter callback
  (`res/supporter-unhidden?`) reads it in place of a scoped `genls`."
  [tax t ctxs]
  (closure-of-vis tax :genl :fwd t ctxs))

(defn- genl-path
  "One path of active `genl` edges from `sub` to `super`, as its nodes, or nil: a walk
  pruned as `reachable-filtered?`'s is."
  [rel sub super]
  (let [adj   (:fwd rel)
        depth (when-not (:loose? rel) (:depth rel))
        scc   (:scc rel)
        dt    (some-> depth (get super))
        ctgt  (get scc super)
        over? (cond (nil? depth) (constantly true)
                    (nil? ctgt)  #(> (get depth % -1) dt)
                    :else        #(let [d (get depth % -1)]
                                    (or (> d dt) (and (= d dt) (= ctgt (get scc %))))))]
    (cond
      (= sub super)                        [sub]
      (and depth (or (nil? dt) (not (over? sub)))) nil
      :else
      (loop [parent {sub nil}, stack [sub]]
        (when-let [n (peek stack)]
          (let [ns (get adj n)]
            (if (contains? ns super)
              (loop [path (list n super), p (parent n)]
                (if (some? p) (recur (conj path p) (parent p)) (vec path)))
              (let [fresh (into [] (remove #(or (contains? parent %) (not (over? %)))) ns)]
                (recur (into parent (map #(vector % n)) fresh) (into (pop stack) fresh))))))))))

(defn genl-path-edges
  "The `[a b]` edges of one path of active `genl` edges from `sub` up to `super`
  (`genl-path`), held in the closure cache under the relation's `:gen`, or nil when there
  is none."
  [tax sub super]
  (let [t    @tax
        rel  (:genl t)
        lru  (:closure-lru t)
        pk   [:genl (:gen rel) :path sub super]
        held (caches/lru-get lru pk)
        path (if (some? held) held (caches/lru-put! lru pk (or (genl-path rel sub super) ::none)))]
    (when-not (= ::none path) (into [] (partition 2 1 path)))))

(defn genl-asserted-in?
  "Is `super` in `genls-asserted-in` of `sub` and `ctxs`?  Held in the closure
  cache (docs/taxonomy.md, \"What the pure reads of the hierarchy promise\")."
  [tax sub super ctxs]
  (let [t   @tax
        rel (:genl t)
        lru (:closure-lru t)
        k   [:genl (:gen rel) :asserted-in ctxs sub super]
        hit (caches/lru-get lru k)]
    (if (some? hit)
      hit
      (let [edges (genl-path-edges tax sub super)
            ectx  (:edge-ctxs rel)]
        (caches/lru-put! lru k
                         (boolean
                          (and edges
                               (or (every? (fn [[a b]] (ctxs-visible? (get ectx [a b]) ctxs)) edges)
                                   (reachable-filtered? sub super t :genl ctxs
                                                        (when-not (:loose? rel) (:depth rel))
                                                        (:scc rel))))))))))

(defn genls-asserted-among
  "The terms of the set `among` in `genls-asserted-in` of `sub` and `ctxs`, read off one
  depth-pruned walk up from `sub` that stops once it reaches every term of `among`."
  [tax sub among ctxs]
  (if (empty? among)
    #{}
    (let [t     @tax
          rel   (:genl t)
          depth (when-not (:loose? rel) (:depth rel))
          scc   (:scc rel)
          self  (if (contains? among sub) #{sub} #{})
          ;; a term the potential does not rank is reached by no walk
          among (cond->> (disj among sub)
                  depth (into #{} (filter #(some? (get depth %)))))
          mind  (when (and depth (seq among)) (reduce min (map #(get depth %) among)))
          over? (cond (nil? depth) (constantly true)
                      (nil? mind)  (constantly false)
                      :else        #(let [d (get depth % -1)]
                                      (or (> d mind) (and (= d mind) (some? (get scc %))))))
          want  (count among)]
      (if (or (zero? want) (not (over? sub)))
        self
        (loop [seen #{sub}, stack [sub], found #{}]
          (if-let [n (peek stack)]
            (let [ns    (visible-neighbours t :genl :fwd ctxs n)
                  found (into found (filter among) ns)]
              (if (= want (count found))
                (into self found)
                (let [fresh (into [] (remove #(or (contains? seen %) (not (over? %)))) ns)]
                  (recur (into seen fresh) (into (pop stack) fresh) found))))
            (into self found)))))))

(defn supporter-count-in
  "How many facts stating a supporter of a `rel-key` edge (`census-functors`) are stored in
  the contexts of the set `ctxs`, either polarity and whatever their belief.  A raw
  taxonomy counts its recorded supporters."
  [tax rel-key ctxs]
  (let [t   @tax
        idx (:index t)
        fs  (census-functors t rel-key)
        per (when-not (:raw? t) (mapv #(reads/stored-count-with-functor-in idx % ctxs) fs))]
    (if (and per (every? some? per))
      (reduce + 0 per)
      (transduce (comp (mapcat vals) (filter #(contains? ctxs %)) (map (constantly 1))) + 0
                 (vals (raw-supporters t rel-key))))))

(defn asserting-contexts-in
  "The contexts of the set `ctxs` that assert a supporter of a `rel-key` edge, or nil when
  `ctxs` holds every context asserting one, where a closure over the edges asserted in
  `ctxs` is the global closure."
  [tax rel-key ctxs]
  (census-among @tax rel-key ctxs))

(defn specs-global
  "Subtypes of `t`, incl `t`, through every active edge, with no context scope."
  [tax t]
  (closure-of tax :genl :rev t))

(defn- reach-within
  "The reach of `node` over `adj` (a fn node → neighbours) when it holds at most `lim`
  terms, else nil: the walk stops at the first term past `lim`."
  [node adj ^long lim]
  (when (<= 1 lim)                                    ; the reflexive answer alone is over it
    ;; one neighbour at a time, so a node with many children stops at `lim`
    (loop [seen (transient #{node}), stack [node]]
      (if-let [n (peek stack)]
        (let [[seen stack] (reduce (fn [[seen stack :as acc] x]
                                     (cond
                                       (get seen x)          acc
                                       (>= (count seen) lim) (reduced nil)
                                       :else                 [(conj! seen x) (conj stack x)]))
                                   [seen (pop stack)]
                                   (adj n))]
          (when seen (recur seen stack)))
        (persistent! seen)))))

(defn- closure-within
  "`closure-of`'s answer for `node` when it holds at most `limit` terms, else nil: a
  closure the cache holds is counted, otherwise a walk stops past `limit` and stores
  nothing."
  [tax rel-key dir-key node limit]
  (let [t    @tax
        rel  (get t rel-key)
        memo (caches/lru-get (:closure-lru t) [rel-key (:gen rel) dir-key node])
        lim  (long limit)]
    (if memo
      (when (<= (count memo) lim) memo)
      (reach-within node #(get (get rel dir-key) %) lim))))

(defn- closure-within-vis
  "`closure-within` over the edges effective in `scope`: `closure-of-vis`'s answer."
  [tax rel-key dir-key node scope limit]
  (let [t    @tax
        rel  (get t rel-key)
        memo (caches/lru-get (:closure-lru t) [rel-key (:gen rel) dir-key node scope])
        lim  (long limit)]
    (if memo
      (when (<= (count memo) lim) memo)
      (reach-within node #(visible-neighbours t rel-key dir-key scope %) lim))))

(defn genls-global-within
  "`genls-global` of `t` when it holds at most `limit` terms, else nil, with no walk past
  `limit` (`closure-within`)."
  [tax t limit]
  (closure-within tax :genl :fwd t limit))

;; ---- genls-global-union: something small of every type above each of many ----

(defn genls-global-union
  "The union of what the transducer `xf` makes of each term of `genls-global` of `t`.
  `memo`, a volatile map the caller makes for one `xf` over one still taxonomy, keeps
  answers by component representative (docs/taxonomy.md, \"What the pure reads of the
  hierarchy promise\")."
  [tax t xf memo]
  (let [rel  (:genl @tax)
        scc  (:scc rel)
        node (get scc t t)]
    (or (get @memo node)
        (reach-by-parents node #(get (:fwd rel) %) scc
                          #(get @memo %) #(vswap! memo assoc %1 %2) xf nil)
        (into #{} xf (closure-of tax :genl :fwd t)))))

(defn- union-held
  "The walk `genls-global-union-held` and `specs-global-union-held` share, along the
  `genl` adjacency `dir` (`:fwd` up, `:rev` down)."
  [tax t xf held hold! dir]
  (let [rel  (:genl @tax)
        scc  (:scc rel)
        node (get scc t t)]
    (or (held node)
        (reach-by-parents node #(get (dir rel) %) scc held hold! xf nil)
        (into #{} xf (closure-of tax :genl dir t)))))

(defn genls-global-union-held
  "`genls-global-union` of `t` with the answers by component representative read from
  `(held node)` and handed to `(hold! node answer)`, a store the caller keeps past one
  pass.  A call reads what an earlier call held, so the caller retires the answers of the
  nodes at or below a term `xf` makes something else of."
  [tax t xf held hold!]
  (union-held tax t xf held hold! :fwd))

(defn specs-global-union-held
  "`genls-global-union-held` over `specs-global` of `t`, built from the children's
  answers."
  [tax t xf held hold!]
  (union-held tax t xf held hold! :rev))

(defn genls-global-among
  "`genls-global` of `t` cut to the set `among`: with `memo`, kept for one `among`,
  `genls-global-union` with a filter; without, a walk down from each term of `among`
  (`reached-from?`)."
  ([tax t among]
   (let [rel   (:genl @tax)
         depth (when-not (:loose? rel) (:depth rel))]
     (into #{} (filter #(reached-from? t % (:rev rel) depth (:scc rel))) among)))
  ([tax t among memo]
   (if (empty? among)
     #{}
     (genls-global-union tax t (filter among) memo))))

(defn- closure-while
  "The nodes a walk from `t` along `dir-key` (`:fwd` up, `:rev` down) through every active
  edge of `rel-key` enters, entering only a node `enter?` accepts, `t` included.  Nothing
  enters the closure cache."
  [tax rel-key dir-key t enter?]
  (if-not (enter? t)
    #{}
    (let [state @tax
          adj   #(neighbours state rel-key dir-key %)]
      (loop [seen (transient #{t}), stack [t]]
        (if-let [n (peek stack)]
          (let [[seen stack] (reduce (fn [[seen stack :as acc] x]
                                       (if (or (get seen x) (not (enter? x)))
                                         acc
                                         [(conj! seen x) (conj stack x)]))
                                     [seen (pop stack)]
                                     (adj n))]
            (recur seen stack))
          (persistent! seen))))))

(defn specs-global-while
  "The subtypes of `t`, incl `t`, that a walk down entering only the types `enter?`
  accepts reaches (`closure-while`)."
  [tax t enter?]
  (closure-while tax :genl :rev t enter?))

(defn genls-global-meets?
  "Does `genls-global` of `t` hold a term `among` accepts, a set or a predicate?  A walk
  up that returns at the first such term and stores nothing.  `missed`, when given, is a
  volatile set kept by the caller for one `among` over one still taxonomy."
  ([tax t among] (genls-global-meets? tax t among nil))
  ([tax t among missed]
   (let [adj  (get-in @tax [:genl :fwd])
         gone (if missed @missed #{})
         hit? (if (fn? among) among #(contains? among %))]
     (if (contains? gone t)
       false
       (loop [seen (transient #{t}), stack [t]]
         (if-let [n (peek stack)]
           (or (hit? n)
               (let [fresh (remove #(or (get seen %) (contains? gone %)) (get adj n))]
                 (recur (reduce conj! seen fresh) (into (pop stack) fresh))))
           (do (when missed (vswap! missed into (persistent! seen)))
               false)))))))

(defn genls-global-meets-without?
  "Does `t` reach a term of the set `among` up every active `genl` edge but the one from
  `a` to `b`?  A walk up that returns at the first such term and stores nothing."
  [tax t among a b]
  (let [adj (get-in @tax [:genl :fwd])]
    (loop [seen (transient #{t}), stack [t]]
      (if-let [n (peek stack)]
        (or (contains? among n)
            (let [fresh (remove #(or (get seen %) (and (= n a) (= % b))) (get adj n))]
              (recur (reduce conj! seen fresh) (into (pop stack) fresh))))
        false))))

(defn specs-global-within
  "`specs-global` of `t` when it holds at most `limit` terms, else nil."
  [tax t limit]
  (closure-within tax :genl :rev t limit))

(defn genls-within
  "`genls` of `t` from `context` when it holds at most `limit` terms, else nil."
  [tax t context limit]
  (if-some [scope (relation-scope tax :genl context)]
    (closure-within-vis tax :genl :fwd t scope limit)
    (closure-within tax :genl :fwd t limit)))

(defn specs-within
  "`specs` of `t` from `context` when it holds at most `limit` terms, else nil."
  [tax t context limit]
  (if-some [scope (relation-scope tax :genl context)]
    (closure-within-vis tax :genl :rev t scope limit)
    (closure-within tax :genl :rev t limit)))

(defn specs
  "Subtypes of `t`, incl `t`, through the edges visible from `context`.  `specs-global`
  is the unscoped read."
  [tax t context]
  (if-some [scope (relation-scope tax :genl context)]
    (closure-of-vis tax :genl :rev t scope)
    (closure-of tax :genl :rev t)))

(defn- extremal
  "The members of `xs` at one end of the order `above` reads (`above`: a node's reflexive
  up-closure), as a set: with `low?` the minimal ones, without it the maximal ones.  With
  `member?`, at the maximal end, each node `member?` holds of drops the members below it,
  and `xs` must hold every maximal such node (docs/taxonomy.md, \"What the pure reads of
  the hierarchy promise\")."
  ([above low? xs] (let [among (set xs)] (extremal above low? among among)))
  ([above low? member? xs]
   (let [among (set xs)]
     (if (and (< (count among) 2) (identical? member? xs))
       among
       (let [over    (volatile! (into {} (map (juxt identity above)) among))
             up-of   (fn [t] (or (get @over t) (let [u (above t)] (vswap! over assoc t u) u)))
             ;; the nodes strictly above `t`; of a member set and `up` the smaller is walked
             supers  (fn [t]
                       (let [up (up-of t)]
                         (into [] (comp (filter #(and (member? %) (contains? up %)))
                                        (remove #(or (= t %) (contains? (up-of %) t))))
                               (if (and (set? member?) (< (count member?) (count up))) member? up))))
             dropped (reduce (fn [acc t]
                               (let [ss (supers t)]
                                 (cond low?     (into acc ss)
                                       (seq ss) (conj acc t)
                                       :else    acc)))
                             #{} among)]
         (reduce disj among dropped))))))

(defn- up-closure-fn
  "The read `extremal` takes as `above`: a node's reflexive up-closure in `rel-key`
  (`:genl` or `:genlCx`) through the edges visible from `context`, or through every
  active edge for a nil `context`."
  [tax rel-key context]
  (if-some [scope (relation-scope tax rel-key context)]
    #(closure-of-vis tax rel-key :fwd % scope)
    #(closure-of tax rel-key :fwd %)))

(defn min-types
  "The members of `types` with no other member strictly below them through the edges
  visible from `context`, as a set: `(min-types tax '[dog mammal animal] c)` is `#{dog}`
  where `dog ⊂ mammal ⊂ animal`.  `min-types-global` is the unscoped read (`extremal`)."
  [tax types context]
  (extremal (up-closure-fn tax :genl context) true types))

(defn max-types
  "The members of `types` with no other member strictly above them through the edges
  visible from `context`, as a set: `#{animal}` in `min-types`' example.
  `max-types-global` is the unscoped read."
  [tax types context]
  (extremal (up-closure-fn tax :genl context) false types))

(defn min-types-global
  "`min-types` through **every** active edge — no context scope."
  [tax types]
  (extremal (up-closure-fn tax :genl nil) true types))

(defn max-types-global
  "`max-types` through **every** active edge — no context scope."
  [tax types]
  (extremal (up-closure-fn tax :genl nil) false types))

(defn- nearest-of
  "The members of `nbrs`, `node`'s one-step neighbours, that no other member stands
  between, as a set: `ends` of them (`min-types` going up, `up?`, and `max-types` going
  down), with each neighbour in a cycle with `node` kept.  `above` maps a type to its
  reflexive up-closure."
  [above ends up? node nbrs]
  (let [among (set nbrs)]
    (if (< (count among) 2)
      among
      (let [twin? (if up?
                    #(contains? (above %) node)
                    (let [mine (above node)] #(contains? mine %)))
            twins (into #{} (filter twin?) among)]
        (into twins (ends (reduce disj among twins)))))))

(defn- nearest-neighbours
  "`direct-neighbours` reduced to the nearest ones (`nearest-of`): the minimal parents or
  the maximal children."
  [tax rel-key dir-key t context]
  (let [up?   (= :fwd dir-key)
        above (up-closure-fn tax rel-key context)]
    (nearest-of above #(extremal above up? %)
                up? t (direct-neighbours tax rel-key dir-key t context))))

(defn min-genls
  "The minimal supertypes of `t` through the edges visible from `context`, as a set: `t`'s
  direct parents (`direct-genls`) with no other one strictly below them.  A stated `(genl
  dog animal)` beside `dog ⊂ mammal ⊂ animal` leaves `animal` out."
  [tax t context]
  (nearest-neighbours tax :genl :fwd t context))

(defn max-specs
  "The maximal subtypes of `t` through the edges visible from `context`, as a set: `t`'s
  direct children (`direct-specs`) with no other one strictly above them."
  [tax t context]
  (nearest-neighbours tax :genl :rev t context))

(defn min-genls-global
  "`min-genls` through **every** active edge — no context scope."
  [tax t]
  (nearest-neighbours tax :genl :fwd t nil))

(defn max-specs-global
  "`max-specs` through **every** active edge — no context scope."
  [tax t]
  (nearest-neighbours tax :genl :rev t nil))

(defn- common-closure
  "The intersection of `closure` over the distinct members of `types`, a collection of
  types: the smallest closure first, so each step walks a set no larger than the
  answer so far.  `#{}` for an empty `types`."
  [closure types]
  (if-some [sets (seq (sort-by count (map closure (set types))))]
    (reduce set/intersection sets)
    #{}))

(defn common-genls
  "The intersection of the `genls` from `context` of the members of `types`, as a set:
  reflexive, so a member above all the others is in it.  `#{}` for an empty `types`.  A
  nil `context` reads every active edge."
  [tax types context]
  (common-closure #(genls tax % context) types))

(defn common-specs
  "The intersection of the `specs` from `context` of the members of `types`, as a set."
  [tax types context]
  (common-closure #(specs tax % context) types))

(defn- minimal-common
  "The body `min-common-genls` and `max-common-specs` share: `extreme` of the one member
  of `types`, else `extremes` of `common` less the members."
  [extreme extremes common tax types context]
  (let [members (set types)]
    (if (= 1 (count members))
      (extreme tax (first members) context)
      (extremes tax (reduce disj (common tax members context) members) context))))

(defn min-common-genls
  "The minimal strict common supertypes of `types` from `context`, as a set: `min-types` of
  `common-genls` less the members.  For `dog` and `cat` under `mammal ⊂ animal` it is
  `#{mammal}`; for `dog` and `mammal` it is `#{animal}`.  One distinct member answers
  `min-genls` of it."
  [tax types context]
  (minimal-common min-genls min-types common-genls tax types context))

(defn max-common-specs
  "The maximal strict common subtypes of `types` from `context`, as a set: `max-types` of
  `common-specs` less the members.  One distinct member answers `max-specs` of it."
  [tax types context]
  (minimal-common max-specs max-types common-specs tax types context))

(defn specs-of-all
  "The union of `specs-global` over the nodes in `nodes`, walked once and not memoized
  (docs/taxonomy.md, \"What the pure reads of the hierarchy promise\")."
  [tax nodes]
  (let [adj (:rev (get @tax :genl))]
    (loop [seen (transient (set nodes)), stack (vec nodes)]
      (if-let [n (peek stack)]
        (let [fresh (remove #(get seen %) (get adj n))]
          (recur (reduce conj! seen fresh) (into (pop stack) fresh)))
        (persistent! seen)))))

(defn genl?-global
  "Is `sub` at or below `super` through the active edges, with no context scope?"
  [tax sub super]
  (reachable-in? tax :genl sub super))

(defn genl?-global-any
  "Does `sub` reach any type of `supers` over the active edges, with no context scope?
  One read of the relation answers every target."
  [tax sub supers]
  (let [rel (:genl @tax)]
    (boolean (some #(reaches? rel sub %) supers))))

(defn genl?-global-held
  "`genl?-global`, held in the closure cache under the `genl` generation, for a caller
  asking one pair many times."
  [tax sub super]
  (let [t   @tax
        rel (:genl t)
        lru (:closure-lru t)
        k   [:genl (:gen rel) :reaches sub super]
        hit (caches/lru-get lru k)]
    (if (some? hit)
      hit
      (caches/lru-put! lru k (boolean (reaches? rel sub super))))))

(defn genl?
  "Is `sub` at or below `super` through the edges visible from `context`?  `genl?-global`
  is the unscoped read."
  [tax sub super context]
  (if-some [scope (relation-scope tax :genl context)]
    (let [t   @tax
          rel (:genl t)]
      (reachable-filtered? sub super t :genl scope
                           (when-not (:loose? rel) (:depth rel))
                           (:scc rel)))
    (reachable-in? tax :genl sub super)))

(defn strict-genl?
  "Is `sub` a strict subtype of `super` through the edges visible from `context`: at or
  below it, and not above it?  Two types in a `genl` cycle are coextensive at a reader that
  sees the cycle, so neither is strictly below the other there."
  [tax sub super context]
  (and (not= sub super) (genl? tax sub super context) (not (genl? tax super sub context))))

(defn genls-among
  "`genls` of `t` from `context` cut to the set `among`: `genls-global-among` over `memo`,
  kept for one `among` over one still taxonomy, then `genl?` from `context` of each term
  where a scope applies."
  [tax t context among memo]
  (let [up (genls-global-among tax t among memo)]
    (if (relation-scope tax :genl context)
      (into #{} (filter #(or (= t %) (genl? tax t % context))) up)
      up)))

;; ---- what a reachability rests on ---------------------------------------
;; A witness is one path with one supporter per edge, chosen on content (docs/taxonomy.md,
;; "Strength of a subsumption path").

(defn- more-general-supporter
  "The first member of `cands` (`[handle ctx]` pairs) whose context every other
  candidate's context sees, or nil when no member's is.  A nil context is seen from
  everywhere, so the first nil-context member is the answer."
  [tax cands]
  (or (first (filter (fn [[_ c]] (nil? c)) cands))
      (first (filter (fn [[_ c]]
                       (every? (fn [[_ c2]] (contains? (closure-of tax :genlCx :fwd c2) c))
                               cands))
                     cands))))

(defn- drop-out-supporters
  "`cands`, `[handle ctx]` pairs, without each supporter whose context passes `check?` and
  which the reading in force (`visible-fn`) reads OUT at that context.  A nil-context
  supporter is kept.  `cands` is unchanged when it holds one supporter, when no callback
  is installed, and when every candidate would go, which a read during a settle can see."
  [t rel-key cands check?]
  (if-let [in? (when (next cands) (visible-fn t rel-key))]
    (let [kept (filterv (fn [[h c]] (or (nil? c) (not (check? c)) (in? h c))) cands)]
      (if (seq kept) kept cands))
    cands))

(defn- slice-step
  "The supporter standing for the step from slice `a` up to slice `b` among an edge's
  `[handle ctx]` supporters: `[[::step hs] CxUniverse]`, `hs` the `slice-step-supporters`
  a reader with `scope` can use, or nil."
  [t a b scope]
  (when (step-pair? t a b)
    (when-let [hs (slice-step-supporters t a b scope)]
      (clojure.lang.MapEntry/create [::step hs] root-cx))))

(defn- step-handles
  "The `[handle ctx]` pairs `h` stands for when it is a `slice-step`, else nil."
  [h]
  (when (and (vector? h) (= ::step (nth h 0))) (nth h 1)))

(defn- expand-steps
  "The witness path `path` with each `slice-step` replaced by what it rests on."
  [path]
  (when path
    (if (some #(step-handles (nth % 0)) path)
      (into [] (mapcat #(or (step-handles (nth % 0)) [%])) path)
      path)))

(defn- of-steps
  "`f`, a read of one supporter handle, answering for a `slice-step` too: `join` over what
  it answers for each handle the step rests on.  nil for a nil `f`."
  [f join]
  (when f (fn [h] (if-let [hs (step-handles h)] (join (map (comp f first) hs)) (f h)))))

(defn- weakest-class
  "The weakest of defeat classes `cs`, or nil when one is unknown."
  [cs]
  (when (every? some? cs) (reduce strength/min cs)))

(defn- visible-edge-supporters
  "The believed supporters of active edge `e` a reader with `scope` (`relation-scope`, nil
  unscoped) can use, as a vector of `[handle ctx]`: under a map `scope` each
  `scope-admits-supporter?` admits, otherwise each stated in a context `:edge-ctxs` holds
  and `scope` sees, two in one context narrowed by `drop-out-supporters`.  Held for a
  reading pass (`pass-held`)."
  [t rel-key [a b :as e] scope]
  (let [read #(let [live  (or (-> t (get rel-key) (get :edge-ctxs) (get e)) #{})
                    cands (reduce-kv (fn [acc h c]
                                       (if (if (map? scope)
                                             (scope-admits-supporter? scope h c)
                                             (and (contains? live c)
                                                  (or (nil? scope) (nil? c) (scope c))))
                                         (conj acc (clojure.lang.MapEntry/create h c))
                                         acc))
                                     [] (supporters-of t [rel-key a b]))]
                (if-let [step (when (slices-ordered? t rel-key) (slice-step t a b scope))]
                  (conj cands step)
                  (if (map? scope)
                    cands
                    (let [shared (into #{} (keep (fn [[c n]] (when (> n 1) c)))
                                       (frequencies (map second cands)))]
                      (if (seq shared) (drop-out-supporters t rel-key cands shared) cands)))))]
    (if *visible-neighbours-cache* (pass-held [::supporters rel-key e scope] read) (read))))

(defn genl-edge-supporters
  "The handles of the supporters through which `genl?` from `context` walks `genl` edge
  `[sub super]` (`visible-edge-supporters`), as a set: `(genl sub super)` sentexes and the
  `covering`, `separating` or `partition` declarations installing the edge.  Empty when
  the edge is not active."
  [tax sub super context]
  (into #{} (map first)
        (visible-edge-supporters @tax :genl [sub super] (relation-scope tax :genl context))))

(defn- most-general-of
  "The most general of the non-empty vector `cands` of `[handle ctx]`
  (`more-general-supporter`) in content order, else the first in that order: the
  context's printed name, then the printed sentence (`:supporter-sentence`) for two in one
  context (docs/taxonomy.md, \"What the pure reads of the hierarchy promise\")."
  [tax cands]
  (if (or (nil? (next cands)) (step-handles (nth (peek cands) 0)))
    (peek cands)
    ;; keyed through the guarded printer because a context may be a NAT
    (let [sentence (when-not (apply distinct? (map second cands)) (:supporter-sentence @tax))
          ordered  (nm/sort-by-content-key
                    (if sentence
                      (fn [[h c]] [(nm/print-key c) (nm/print-key (sentence h))])
                      (fn [[_ c]] (nm/print-key c)))
                    compare cands)]
      (or (more-general-supporter tax ordered) (nth ordered 0)))))

(defn- edge-supporter
  "`most-general-of` the supporters of edge `e` a reader with `vis` can use
  (`visible-edge-supporters`), or nil when there are none."
  [tax t rel-key e vis]
  (let [cands (visible-edge-supporters t rel-key e vis)]
    (when (seq cands) (most-general-of tax cands))))

(defn- top-supporter-class
  "The strongest class among the non-empty `cands` (`strength/max`) by `supporter-class`
  (`handle → class`), which reads a supporter it cannot classify (OUT, or mid-settle) as
  `:default`, so a walk reads no `:monotonic` edge it cannot confirm."
  [cands supporter-class]
  (reduce (fn [c [h _]] (strength/max c (or (supporter-class h) :default))) :default cands))

(defn- edge-class
  "The defeat class active edge `e` holds at, as `vis` sees it, or nil when no supporter is
  visible at all."
  [t rel-key e vis supporter-class]
  (let [cands (visible-edge-supporters t rel-key e vis)]
    (when (seq cands) (top-supporter-class cands supporter-class))))

(defn- at-top-class
  "The candidates of non-empty `cands` at their strongest class (`top-supporter-class`).  A
  supporter the class read cannot classify (OUT or mid-settle) is dropped when others at
  the top classify, so a witness rests on an IN premise; when none classifies, the set
  stands as `top-supporter-class` reads it."
  [cands supporter-class]
  (let [top      (top-supporter-class cands supporter-class)
        at-top   (filterv (fn [[h _]] (= top (or (supporter-class h) :default))) cands)
        believed (filterv (fn [[h _]] (some? (supporter-class h))) at-top)]
    (if (seq believed) believed at-top)))

(defn- strongest-edge-supporter
  "`most-general-of` the supporters of edge `e` at its strongest class (`at-top-class`), as
  `[handle ctx]`, or nil when the edge has no visible supporter."
  [tax t rel-key e vis supporter-class]
  (let [cands (visible-edge-supporters t rel-key e vis)]
    (when (seq cands)
      (most-general-of tax (at-top-class cands supporter-class)))))

(def ^:private prune-after
  "Expansions `bfs-witness-path` makes before it reads the types between the source and
  the target and keeps only the neighbours among them: a walk shorter than this reads no
  closure."
  64)

(defn- bfs-witness-path
  "The breadth-first shortest path `sub ->* super` over `nbrs`, expanded in `nbrs` order
  and crossing an edge `[p x]` only where `admit?` allows it (asked of an unvisited
  neighbour), as the vector of `(witness edge)` per edge, `super` end first.  nil when
  no path exists or a crossed edge's witness is nil.  Past `prune-after` expansions it
  expands only a node `@reaches?` holds of, which names the same path."
  [sub super nbrs admit? witness reaches?]
  (let [i    (volatile! 0)
        step (fn [n tree]
               (let [pruned? (>= @i prune-after)]
                 (when-not (and pruned? (not (@reaches? n)))
                   (vswap! i inc)
                   (for [x (filter #(admit? [n %])
                                   (cond->> (remove #(contains? tree %) (nbrs n))
                                     pruned? (filter @reaches?)))]
                     [x n]))))
        {:keys [found tree]} (graph/bfs-tree [[sub nil]] step #(= % super))]
    (when found
      (loop [x found, acc []]
        (if (= x sub)
          acc
          (let [p (get tree x)]
            (when-let [s (witness [p x])]
              (recur p (conj acc s)))))))))

(def ^:private no-route
  "The length `route-length` holds for a type with no admitted path to the target."
  Long/MAX_VALUE)

(defn- route-length
  "The fewest edges `admit?` allows on a path from `n` to the target over `nbrs`, or
  `no-route`, read from and held in the HashMap `lengths`, which holds the target at 0.
  The walk is depth first, enters only types `reaches?` holds of, and holds the length of
  every type it leaves, so a `lengths` kept across walks to one target enters each type
  once.  nil when the walk meets a type it is still inside: a cycle, which a length
  recurrence cannot read."
  [n nbrs admit? reaches? ^java.util.HashMap lengths]
  (or (.get lengths n)
      (let [inside (java.util.HashSet.)
            stack  (java.util.ArrayDeque.)
            step   (fn [d] (if (= no-route d) no-route (inc (long d))))
            enter! (fn [x] (.add inside x) (.push stack (object-array [x (seq (nbrs x)) no-route])))]
        (enter! n)
        (loop []
          (if-let [^objects fr (.peek stack)]
            (let [x (aget fr 0)]
              (if-let [ns (aget fr 1)]
                (let [p (first ns)]
                  (aset fr 1 (next ns))
                  (if-not (admit? [x p])
                    (recur)
                    (if-some [d (.get lengths p)]
                      (do (aset fr 2 (Long/valueOf (min (long (aget fr 2)) (long (step d))))) (recur))
                      (cond
                        (.contains inside p) nil
                        (reaches? p)         (do (enter! p) (recur))
                        :else                (do (.put lengths p no-route) (recur))))))
                (let [d (aget fr 2)]
                  (.pop stack)
                  (.remove inside x)
                  (.put lengths x d)
                  (when-let [^objects up (.peek stack)]
                    (aset up 2 (Long/valueOf (min (long (aget up 2)) (long (step d))))))
                  (recur))))
            (.get lengths n))))))

(defn- routed-witness-path
  "`bfs-witness-path`'s answer read off the route lengths in `lengths` (`route-length`):
  from each type, the first neighbour in `nbrs` order one edge nearer `super`.
  `::unrouted` when the length walk meets a cycle.  One `lengths` serves every source for
  one `super`, `nbrs` and `admit?`."
  [sub super nbrs admit? witness reaches? ^java.util.HashMap lengths]
  (when-not (.containsKey lengths super) (.put lengths super 0))
  (let [d (route-length sub nbrs admit? reaches? lengths)]
    (cond
      (nil? d)          ::unrouted
      (= no-route d)    nil
      :else
      (loop [x sub, d (long d), acc []]
        (if (= x super)
          (into [] (rseq acc))
          (let [p (first (filter #(and (admit? [x %]) (= (dec d) (.get lengths %))) (nbrs x)))]
            (when-let [s (witness [x p])]
              (recur p (dec d) (conj acc s)))))))))

(defn- direct-witness
  "`[(witness [sub super])]`, the path `bfs-witness-path` names, when `adj` holds an edge
  from `sub` straight to `super` that `admit?` allows and the witness is not nil; else nil,
  for the walk to answer."
  [adj sub super admit? witness]
  (when (and (some #(= super %) (adj sub)) (admit? [sub super]))
    (when-let [w (witness [sub super])] [w])))

(defn- reaches-target
  "A test false of each type the depth potential shows has no path to `super` in relation
  `rel-key` (`reachable?`): a type outside `super`'s component whose depth is not greater
  than `super`'s.  It reads no closure, and is true of some types with no path."
  [tax rel-key super]
  (let [rel   (get @tax rel-key)
        depth (prune-depth @tax rel-key)
        scc   (:scc rel)
        dt    (get depth super)]
    (fn [p]
      (or (nil? depth)
          (nil? dt)
          (> (long (get depth p -1)) (long dt))
          (and (some? (get scc p)) (= (get scc p) (get scc super)))))))

(defn- reach-support*
  "`reach-support`'s walk, which each of its arities calls directly.  A `router` holds the
  sorted neighbours, edge ranks, edge witnesses and route lengths (`routed-witness-path`)
  per relation, scope, threshold and target; a route through a cycle falls back to
  `bfs-witness-path`."
  [tax rel-key sub super context supporter-class thresholds ^java.util.HashMap router]
  (cond
    (= sub super) []
    (and (= rel-key :genlCx) (implicit-reach? tax sub super))
    (reach-support* tax rel-key root-cx super context supporter-class thresholds router)
    :else
    (let [t   @tax
          scope (relation-scope tax rel-key context)
          adj (if (nil? scope) #(neighbours t rel-key :fwd %) #(visible-neighbours t rel-key :fwd scope %))
          held    (fn [k make] (or (.get router k) (let [v (make)] (.put router k v) v)))
          ;; `nm/print-key` sorts a NAT node and ignores an ambient `*print-length*`
          sorted #(nm/sort-by-content-key nm/print-key compare (adj %))
          nbrs (if router
                 (let [^java.util.HashMap by (held [::sorted rel-key scope] #(java.util.HashMap.))]
                   (fn [n] (or (.get by n) (caches/held-if-settled #(sorted n) #(do (.put by n %) %)))))
                 (fn [n] (pass-held [::sorted rel-key scope n] #(sorted n))))
          ;; the types between `sub` and `super` under every scope (docs/taxonomy.md)
          reaches? (delay (let [up      (closure-of tax rel-key :fwd sub)
                                between (closure-while tax rel-key :rev super #(contains? up %))]
                            #(contains? between %)))
          target  (when router (delay (reaches-target tax rel-key super)))
          walk    (fn [threshold admit? witness]
                    (let [r (when router
                              (routed-witness-path sub super nbrs admit? witness @target
                                                   (held [::lengths rel-key scope threshold super]
                                                         #(java.util.HashMap.))))]
                      (if (or (nil? router) (= ::unrouted r))
                        (bfs-witness-path sub super nbrs admit? witness reaches?)
                        r)))
          direct #(direct-witness adj sub super %1 %2)]
      ;; a walk from a source with no edge it sees finds no path
      (cond
        (empty? (adj sub))     nil
        (nil? supporter-class)
        (let [witness #(edge-supporter tax t rel-key % scope)]
          (or (direct (fn [_] true) witness)
              (walk nil (fn [_] true) witness)))
        :else
        ;; each edge's class read once for both thresholds, and once per router
        (let [^java.util.HashMap ranks (if router
                                         (held [::ranks rel-key scope] #(java.util.HashMap.))
                                         (java.util.HashMap.))
              rank  (fn [e]
                      (or (.get ranks e)
                          (let [r (strength/rank-of (edge-class t rel-key e scope supporter-class))]
                            (.put ranks e r)
                            r)))
              admit (fn [threshold] (fn [e] (>= (long (rank e)) (long (strength/rank-of threshold)))))
              witness (fn [e] (if router
                                (let [^java.util.HashMap ws (held [::witnesses rel-key scope] #(java.util.HashMap.))]
                                  (if (.containsKey ws e)
                                    (.get ws e)
                                    (let [w (strongest-edge-supporter tax t rel-key e scope supporter-class)]
                                      (.put ws e w)
                                      w)))
                                (strongest-edge-supporter tax t rel-key e scope supporter-class)))]
          ;; the first threshold's walk is the one an edge straight to `super` ends
          (or (direct (admit :monotonic) witness)
              (some (fn [threshold] (walk threshold (admit threshold) witness))
                    thresholds)))))))

(defn reach-support
  "A witness for `sub ->* super` in relation `rel-key` that `context` sees (nil walks
  unscoped), as the `[handle ctx]` of one supporter per edge along one path, `super` end
  first: `[]` for `sub` = `super`, nil for no path.  Without `supporter-class` it is the
  first shortest path in name order, found for exactly the pairs `genl?` holds of, each
  edge naming its most general supporter.  With `supporter-class` (`handle ->
  defeat-class`) it is the widest-bottleneck path over the classes `thresholds` tries,
  highest first, each edge naming its strongest supporter.  A `router` holds the walks'
  reads for one `supporter-class` (docs/taxonomy.md, \"Strength of a subsumption path\")."
  ([tax rel-key sub super context] (reach-support tax rel-key sub super context nil))
  ([tax rel-key sub super context supporter-class]
   (reach-support tax rel-key sub super context supporter-class [:monotonic :default] nil))
  ([tax rel-key sub super context supporter-class thresholds]
   (reach-support tax rel-key sub super context supporter-class thresholds nil))
  ([tax rel-key sub super context supporter-class thresholds router]
   (if (= rel-key :genlCx)
     (expand-steps (reach-support* tax rel-key sub super context (of-steps supporter-class weakest-class)
                                   thresholds router))
     (reach-support* tax rel-key sub super context supporter-class thresholds router))))

(defn context-specificity
  "The size of context `c`'s `genlCx` ancestor set, 0 for a nil `c`: a context strictly
  below another scores higher."
  [tax c]
  (if (nil? c) 0 (count (closure-of tax :genlCx :fwd c))))

;; ---- every route a reader can hold a dependant through --------------------
;; The searches below return every route no other route covers (docs/taxonomy.md,
;; "Strength of a subsumption path"; docs/inherit.md).

(defn- seen-from?
  "Is context `a` seen from context `b` — `b` itself or one of its `genlCx` ancestors?
  A nil `a` was recorded by a writer with no context and is seen from everywhere."
  [tax a b]
  (or (nil? a)
      (= a b)
      (and (some? b) (contains? (closure-of tax :genlCx :fwd b) a))))

(defn context-floor
  "The most specific members of `ctxs`, as a set: a nil member and every member another
  member sees are dropped, since a reader seeing the rest sees those too.  Two members
  that see each other count once, and the member kept is the first in printed order."
  [tax ctxs]
  (let [cs (into [] (comp (remove nil?) (distinct)) ctxs)]
    (if (nil? (next cs))
      (set cs)
      (reduce (fn [acc c]
                (if (some #(seen-from? tax c %) acc)
                  acc
                  (conj (into #{} (remove #(seen-from? tax % c)) acc) c)))
              #{}
              (nm/sort-by-content-key nm/print-key compare cs)))))

(defn floor-covers?
  "Does a reader that sees every context of floor `f2` see every context of floor `f1`:
  is each member of `f1` seen from a member of `f2`?"
  [tax f1 f2]
  (or (= f1 f2)
      (every? (fn [a] (some #(seen-from? tax a %) f2)) f1)))

(defn- covers?
  "Does label `[rank1 floor1 hid1]` cover `[rank2 floor2 hid2]`: at least as strong, seen
  from every reader that sees the other, and resting on no handle an except can hide
  (`hid`, a set or nil) that the other does not rest on too?  A nil rank takes no part in
  the comparison."
  [tax [r1 f1 h1] [r2 f2 h2]]
  (and (or (nil? r1) (nil? r2) (>= r1 r2))
       (or (empty? h1) (every? #(contains? h2 %) h1))
       (floor-covers? tax f1 f2)))

(defn uncovered
  "The members of `alts` whose label no other member's label covers, in their given
  order.  `label` maps a member to `[rank floor]` (rank nil where strength takes no
  part), or to `[rank floor hid]`, `hid` the set of its handles an except can hide.  Of
  two members that cover each other, the earlier is kept, so a caller that hands `alts`
  over in content order gets a result that is a function of the content."
  [tax label alts]
  (if (nil? (next alts))
    (vec alts)
    (let [ls (mapv label alts)
          n  (count ls)]
      (into []
            (keep-indexed
             (fn [i a]
               (let [li (nth ls i)]
                 (when-not (some (fn [j]
                                   (let [lj (nth ls j)]
                                     (and (not= i j)
                                          (covers? tax lj li)
                                          (or (< j i) (not (covers? tax li lj))))))
                                 (range n))
                   a))))
            alts))))

(defn- floor-specificity
  "The specificity of the most specific member of floor `f`, 0 for an empty floor."
  [tax f]
  (reduce (fn [m c] (max m (context-specificity tax c))) 0 f))

(defn- trail-step
  "A step to `node` over supporter `w` with content key `k`, as `trail-order` compares it:
  the printed node, then the key, or the printed context where there is none."
  [node w k]
  [(nm/print-key node) (or k (nm/print-key (nth w 1)))])

(defn- trail-order
  "The content order of two partial routes the queue key of `uncovered-routes` ties, each
  a trail of `trail-step`s from the start.  Two trails equal here name the same route.  Two
  trails grown from one entry share their steps up to it, which compare equal by identity."
  [a b]
  (let [n (min (count a) (count b))]
    (loop [i 0]
      (if (< i n)
        (let [sa (nth a i)
              sb (nth b i)
              c  (if (identical? sa sb) 0 (compare sa sb))]
          (if (zero? c) (recur (inc i)) c))
        (compare (count a) (count b))))))

(defn uncovered-routes
  "Every route `start ->* goal` whose label no other route's covers (`covers?`), as a
  vector of routes, each the `[handle ctx]` supporters along it with the `goal` end first.
  `[[]]` when `start` is `goal`; `[]` when no route exists.  `step` maps a node to its
  outgoing steps `[next [handle ctx] rank hid?]` in content order, with an optional fifth
  element, the supporter's content key.  `rank` is the supporter's strength rank or nil, and
  `hid?` is true when an except can hide the supporter.  A route's label is its weakest
  rank, the floor of its supporters' contexts (`context-floor`) and its hidable
  supporters; a partial route a held label covers is dropped.  The queue order is total
  (`trail-order`), so the kept route is a function of content.  `goal` is a node, or a
  predicate a node satisfies.  See docs/inherit.md."
  [tax start goal step]
  (if (if (fn? goal) (goal start) (= start goal))
    [[]]
    (let [pq       (java.util.PriorityQueue. 16 ^java.util.Comparator
                                             (fn [a b] (let [c (compare (nth a 0) (nth b 0))]
                                                         (if (zero? c) (trail-order (nth a 5) (nth b 5)) c))))
          ;; a walk meets few distinct labels, so a label carries its queue key and an index,
          ;; and `covers?` and a step's next label are held per index; `one?` holds while every
          ;; label built is the first one
          labels   (java.util.HashMap.)
          one?     (volatile! true)
          label    (fn [rank floor hid]
                     (let [k [rank floor hid]]
                       (or (.get labels k)
                           (let [l [rank floor hid (- (or rank 0)) (floor-specificity tax floor)
                                    (vec (sort (map nm/print-key floor))) (.size labels)]]
                             (when (pos? (.size labels)) (vreset! one? false))
                             (.put labels k l)
                             l))))
          push!    (fn [l node from path len trail]
                     (.add pq [[(nth l 3) (nth l 4) len (nm/print-key node)
                                (nm/print-key from) (nth l 5)]
                               node l path len trail]))
          pairs    (java.util.HashMap.)
          lcovers? (fn [a b]
                     (let [k (bit-or (bit-shift-left (long (nth a 6)) 32) (long (nth b 6)))]
                       (if-some [v (.get pairs k)]
                         v
                         (let [v (covers? tax a b)] (.put pairs k v) v))))
          moves    (java.util.HashMap.)
          moved    (fn [l r c hidden]
                     (let [k [(nth l 6) r c hidden]]
                       (or (.get moves k)
                           (let [rank (nth l 0), floor (nth l 1), hid (nth l 2)
                                 v    (label (cond (nil? r) rank (nil? rank) r :else (min rank r))
                                             (if (or (nil? c) (contains? floor c))
                                               floor
                                               (context-floor tax (conj floor c)))
                                             (if hidden (conj (or hid #{}) hidden) hid))]
                             (.put moves k v)
                             v))))
          covered? (fn [ls l] (some #(lcovers? % l) ls))
          keep-in  (fn [ls l] (conj (filterv #(not (lcovers? l %)) ls) l))
          routes   (fn [found] (mapv (fn [[_ path]] (vec (rseq path))) found))]
      (push! (label nil #{} nil) start "" [] 0 [])
      (loop [held {}, found [], flabels []]
        ;; one label in the whole walk and a route found under it: every entry still
        ;; queued carries that label, which the route covers, so the walk is over
        (if (and (seq found) @one?)
          (routes found)
          (if-let [[_ node l path len trail] (.poll pq)]
            (let [rank (nth l 0), floor (nth l 1), hid (nth l 2)]
              (cond
                (or (covered? flabels l) (covered? (get held node) l))
                (recur held found flabels)

                (if (fn? goal) (goal node) (= node goal))
                (let [kept (filterv #(not (lcovers? l (first %))) found)]
                  (recur held (conj kept [l path]) (conj (mapv first kept) l)))

                :else
                (let [held (update held node (fnil keep-in []) l)
                      len2 (inc len)]
                  (doseq [[n2 w r hid? k] (step node)
                          :let  [c  (nth w 1)
                                 h? (and hid? (not (contains? hid (nth w 0))))
                                 l2 (if (and (or (nil? r) (and rank (<= rank r)))
                                             (or (nil? c) (contains? floor c))
                                             (not h?))
                                      l
                                      (moved l r c (when h? (nth w 0))))]
                          :when (not (or (covered? (get held n2) l2)
                                         (covered? flabels l2)))]
                    (push! l2 n2 node (conj path w) len2 (conj trail (trail-step n2 w k))))
                  (recur held found flabels))))
            (routes found)))))))

(defn edge-steps
  "`step` for `uncovered-routes` over relation `rel-key` as `context` sees it: from a
  node, each visible neighbour once per visible supporter of the edge that no other visible
  supporter covers.  `dir-key` `:fwd` steps along the edges and `:rev` against them.  With
  `supporter-class` each supporter carries its strength rank; with `hidable` (`handle ->
  boolean`) each supporter an except can hide is marked; with the class `floor`, only the
  supporters `supporter-class` reads at least that strong.  Without `hidable`, a `router`
  (`reach-support`'s, one class reading) holds each node's steps."
  ([tax rel-key context supporter-class hidable]
   (edge-steps tax rel-key context supporter-class hidable :fwd nil))
  ([tax rel-key context supporter-class hidable dir-key]
   (edge-steps tax rel-key context supporter-class hidable dir-key nil))
  ([tax rel-key context supporter-class hidable dir-key floor]
   (edge-steps tax rel-key context supporter-class hidable dir-key floor nil))
  ([tax rel-key context supporter-class hidable dir-key floor ^java.util.HashMap router]
   (let [t     @tax
         scope (relation-scope tax rel-key context)
         adj   (if (nil? scope) #(neighbours t rel-key dir-key %) #(visible-neighbours t rel-key dir-key scope %))
         supporter-class (of-steps supporter-class weakest-class)
         hidable (of-steps hidable #(boolean (some identity %)))
         e-of  (if (= :fwd dir-key) (fn [n n2] [n n2]) (fn [n n2] [n2 n]))
         rank  (when supporter-class
                 #(strength/rank-of (or (supporter-class %) :default)))
         hid?  (if hidable #(boolean (hidable %)) (constantly false))
         label (fn [[h c]] [(when rank (rank h)) (if (nil? c) #{} #{c}) (when (hid? h) #{h})])
         step  (fn [acc n2 w] (conj! acc [n2 w (when rank (rank (nth w 0))) (hid? (nth w 0))]))
         steps (fn [node]
                 (persistent!
                  (reduce (fn [acc n2]
                            (let [cands (cond->> (visible-edge-supporters t rel-key (e-of node n2) scope)
                                          floor (filterv #(>= (long (rank (nth % 0))) (strength/rank-of floor))))]
                              (cond
                                (empty? cands)      acc
                                (nil? (next cands)) (step acc n2 (nth cands 0))
                                :else               (reduce #(step %1 n2 %2)
                                                            acc
                                                            (uncovered tax label
                                                                       (nm/sort-by-content-key
                                                                        (fn [[_ c]] (nm/print-key c))
                                                                        compare cands))))))
                          (transient [])
                          (pass-held [::sorted rel-key dir-key scope node]
                                     #(nm/sort-by-content-key nm/print-key compare (adj node))))))]
     (if (and router (nil? hidable))
       (let [k [::steps rel-key dir-key scope floor (some? supporter-class)]
             ^java.util.HashMap held (or (.get router k)
                                         (let [m (java.util.HashMap.)] (.put router k m) m))]
         (fn [node]
           (or (.get held node)
               (let [v (steps node)] (.put held node v) v))))
       steps))))

(defn- every-uncovered-route
  "`uncovered-routes` from `start` to `goal` over `step`, with no step to a type
  `reaches-target` rules out in `rel-key`, and no walk when `start`'s one step ends at
  `goal` (docs/taxonomy.md, \"Strength of a subsumption path\")."
  [tax rel-key start goal step]
  (let [s (when (not= start goal) (step start))]
    (if (and (= 1 (count s)) (= goal (nth (first s) 0)))
      [[(nth (first s) 1)]]
      (let [reaches? (reaches-target tax rel-key goal)
            on-path? (fn [st] (let [n (nth st 0)] (or (= goal n) (reaches? n))))]
        (uncovered-routes tax start goal
                          (fn [node]
                            (let [ss (step node)]
                              (if (every? on-path? ss) ss (filterv on-path? ss)))))))))

(defn general-reach-supports
  "Every witness for `sub ->* super` in `rel-key` that `context` sees and no other witness
  covers (`uncovered-routes`), each the `[handle ctx]` of one supporter per edge along
  one path, `super` end first.  `[[]]` for `sub` = `super`; `[]` when `context` sees no
  path."
  [tax rel-key sub super context]
  (mapv expand-steps (every-uncovered-route tax rel-key sub super (edge-steps tax rel-key context nil nil))))

(defn reach-supports
  "`general-reach-supports` with each supporter's defeat class (`supporter-class`) in the
  label: a route covers another only if its weakest class is at least as strong.  With
  `hidable` (`handle → boolean`), a route resting on a supporter an except can hide covers
  only the routes resting on that supporter too.  With the class `floor`, only the routes
  whose every supporter reads at least `floor`.  A `router` holds the steps (`edge-steps`)."
  ([tax rel-key sub super context supporter-class]
   (reach-supports tax rel-key sub super context supporter-class nil nil nil))
  ([tax rel-key sub super context supporter-class hidable]
   (reach-supports tax rel-key sub super context supporter-class hidable nil nil))
  ([tax rel-key sub super context supporter-class hidable floor]
   (reach-supports tax rel-key sub super context supporter-class hidable floor nil))
  ([tax rel-key sub super context supporter-class hidable floor router]
   (mapv expand-steps
         (every-uncovered-route tax rel-key sub super
                                (edge-steps tax rel-key context supporter-class hidable :fwd floor router)))))

(defn reach-strength
  "The defeat class of the strongest route `sub ->* super` in `rel-key` that `context`
  sees: `:monotonic`, `:default`, or nil when unreachable.  `:monotonic` for `sub` = `super`.
  `supporter-class` is the read `reach-support` takes.  Derived from `reach-support`'s
  widest-bottleneck path (docs/taxonomy.md, \"Strength of a subsumption path\")."
  [tax rel-key sub super context supporter-class]
  (if (= sub super)
    :monotonic
    (when-let [path (reach-support tax rel-key sub super context supporter-class)]
      (reduce (fn [floor [h _]] (strength/min floor (or (supporter-class h) :default)))
              :monotonic path))))

(def ^:dynamic *exposure-instance-budget*
  "How many candidate instances one bounded merge sweep enumerates
  (`special/equate-under-context-edge`, `special/revived-declaration-sweeps`).  A sweep
  cut short files a `:context-edge-exposure-truncated` or `:genl-edge-revival-truncated`
  violation (docs/equality.md)."
  8192)

;; ---- genlCx (contexts) ---------------------------------------------------

(defn context-up-global
  "Contexts `c` inherits from through the active genlCx cache, with no `except` holes:
  the unscoped read, which exception evaluation uses.  Every other caller wants
  `context-up` (docs/contexts.md)."
  [tax c]
  (closure-of tax :genlCx :fwd c))

(defn context-down-global
  "Contexts that inherit from `c`, incl `c`, through the active genlCx cache, with **no**
  `except` holes: `context-down`'s unscoped read, for `context-up-global`'s callers."
  [tax c]
  (closure-of tax :genlCx :rev c))

(defn context-routed-global
  "The contexts joined to `c` by stored `genlCx` edges in direction `dir-key` (`:fwd` up,
  `:rev` down), unscoped, less CxUniverse: `reach-support` takes the implicit edge to
  CxUniverse, so it names no supporter for a path there."
  [tax dir-key c]
  (disj (stored-closure-of tax :genlCx dir-key c) root-cx))

(defn context-up
  "Contexts c inherits from, incl c, after context-visible genlCx exceptions."
  [tax c]
  (if-some [scope (relation-scope tax :genlCx c)]
    (closure-of-vis tax :genlCx :fwd c scope)
    (context-up-global tax c)))

(defn context-parents-global
  "The contexts `c` reaches over **one** active `genlCx` edge, with no `except` holes."
  [tax c]
  (neighbours @tax :genlCx :fwd c))

(defn context-walk-parents
  "`context-parents-global` less each slice around `c` that another of them leads to
  (`covering-steps`): enough for a walk to every context `c` inherits from."
  [tax c]
  (walk-neighbours @tax :genlCx :fwd c))

(defn context-children-global
  "The contexts that reach `c` over **one** active `genlCx` edge, with no `except` holes:
  `context-parents-global`'s reverse, an adjacency read with no closure walk."
  [tax c]
  (neighbours @tax :genlCx :rev c))

(defn min-context-parents
  "The minimal contexts `c` inherits from: the contexts `c` reaches over one `genlCx` edge
  with no other such context strictly below them.  `min-genls` over `genlCx`, read as
  `context-up` reads, after the `except` holes `c` reads (`relation-scope`).  Not
  reflexive.  One memoized up-closure read per direct parent."
  [tax c]
  (nearest-neighbours tax :genlCx :fwd c c))

(defn max-context-children
  "The maximal contexts that inherit from `c`: the contexts that reach `c` over one
  `genlCx` edge with no other such context strictly above them.  `max-specs` over `genlCx`,
  and `min-context-parents`' reverse.  While some `except` targets a `genlCx` supporter
  (`relation-filter-active?`) each direct child is judged by its own `min-context-parents`;
  otherwise the raw adjacency is the answer (docs/contexts.md)."
  [tax c]
  (if-not (relation-filter-active? @tax :genlCx)
    (nearest-neighbours tax :genlCx :rev c nil)
    (into #{}
          (filter #(contains? (min-context-parents tax %) c))
          (context-children-global tax c))))

(defn- walk-besides
  "The contexts `c` inherits from, incl `c`, over the `genlCx` edges effective in `scope`
  (`relation-scope`; the active adjacency when nil) but each edge `off?` holds of and every
  edge `usable?` refuses.  `adj` gives a context's neighbours by direction.  A walk that
  comes back to `c` has found a cycle and answers `#{c}`, so the move reports contexts its
  readers may already see: candidates to recheck.  Off a cycle the implicit edge to
  CxUniverse stays, and an edge to CxUniverse moves no context."
  [t scope c off? usable? adj]
  (let [up1 (fn [n] (with-root-parents
                      n (filter #(and (not (off? n %)) (usable? n %))
                                (if (some? scope)
                                  (visible-neighbours t :genlCx :fwd scope n)
                                  (adj :fwd n)))))]
    (loop [acc #{c}, todo (into [] (up1 c))]
      (if-let [n (peek todo)]
        (cond (= n c)           #{c}
              (contains? acc n) (recur acc (pop todo))
              :else             (recur (conj acc n) (into (pop todo) (up1 n))))
        acc))))

(defn- up-besides
  "`walk-besides` over the stored edges but `[sub super]`."
  [t scope c [sub super] usable?]
  (walk-besides t scope c (fn [a b] (and (= a sub) (= b super))) usable?
                #(get-in t [:genlCx %1 %2] #{})))

(defn- start-exits
  "One walk up from `c` over the edges `up-besides` takes with no edge skipped, which
  `reached-besides` reads for each skipped edge out of `c`.  Each context reached is
  labeled with the parent of `c` its routes start through: that parent, or `::several` once
  two parents lead to it.  A label changes at most twice, so a context is expanded at most
  twice.  The walk does not continue through `c`, whose own label is the parents a route
  back to `c` starts through.  The implicit edge to CxUniverse is labeled `::implicit`,
  since no skipped edge removes it.  Answers `{:all contexts, :only {parent contexts},
  :back label}`, `:only` holding the contexts with one label."
  [t scope c usable?]
  (let [held (volatile! {})
        up1  (fn [n]
               (or (get @held n)
                   (let [ps (with-root-parents
                              n (filter #(usable? n %)
                                        (if (some? scope)
                                          (visible-neighbours t :genlCx :fwd scope n)
                                          (get-in t [:genlCx :fwd n] #{}))))]
                     (vswap! held assoc n ps)
                     ps)))
        mark (fn [[labels todo :as state] n label]
               (let [old (get labels n)
                     new (if (or (nil? old) (= old label)) label ::several)]
                 (cond (= old new) state
                       (= n c)     [(assoc labels n new) todo]
                       :else       [(assoc labels n new) (conj todo n)])))]
    (loop [[labels todo] (reduce (fn [state p]
                                   (mark state p (if (and (root-context? p) (rooted? c)) ::implicit p)))
                                 [{} []] (up1 c))]
      (if-let [n (peek todo)]
        (let [label (get labels n)]
          (recur (reduce #(mark %1 %2 label) [labels (pop todo)] (up1 n))))
        {:all  (into #{c} (keys labels))
         :only (reduce-kv (fn [m n label]
                            (if (or (= n c) (= label ::several)) m (update m label (fnil conj #{}) n)))
                          {} labels)
         :back (get labels c)}))))

(defn- reached-besides
  "What `up-besides` answers from `c` with the edge `[c super]` skipped, read off
  `start-exits`: every context reached but those reached through `super` alone, or `#{c}`
  when a route that starts through another parent comes back to `c`."
  [{:keys [all only back]} c super]
  (if (or (nil? back) (= back super))
    (reduce disj all (get only super))
    #{c}))

(defn reader-classes
  "The reader classes under `sub` (the contexts in `under`, `sub`'s global descendant set),
  as a sorted map from each class's key to its representative reader.  A reader's key is
  the set of contexts of `except-ctxs` in its global ancestor set; readers with one key read
  every `genlCx` supporter alike, since the excepts in force are read off the raw ancestor
  set (`relation-scope`).  `sub` represents the readers whose key is its own; each other
  class is represented by its least member in content order."
  [tax sub under except-ctxs]
  (let [base   (into (sorted-set) (filter (set (context-up-global tax sub))) except-ctxs)
        others (remove base except-ctxs)
        member (reduce (fn [m c]
                         (let [dn (context-down-global tax c)
                               in (if (< (count dn) (count under))
                                    (filter #(contains? under %) dn)
                                    (filter #(contains? dn %) under))]
                           (reduce #(update %1 %2 (fnil conj base) c) m in)))
                       {} others)]
    (reduce (fn [acc [d k]]
              (update acc k #(if (or (nil? %) (pos? (long (compare (term-key %) (term-key d))))) d %)))
            (sorted-map-by #(compare (vec %1) (vec %2)) base sub)
            member)))

(def ^:private move-gain-readers
  "The most readers under a moved edge's `sub` that `context-move`'s `:gains` splits by
  what each gains: one walk up each, so past this many the move reads `:gains` nil and
  its sweeps read the whole of `:below`."
  1024)

(def ^:dynamic *move-ancestors*
  "Each settle binds a volatile with [genlCx forward map, ancestors by reader, total
  terms]. Outside a settle the binding is nil. Only the walk with all edges present
  depends on that map alone. The walk without moved edges reads the move's exclusions
  and opposition."
  nil)

(def ^:private move-ancestor-limit
  "The ancestor terms held per settle for full walks, and per batch for masked walks and
  for the labeled walks of `start-exits`."
  65536)

(defn- move-ancestors
  "Return the contexts reader `r` sees in taxonomy state `t`, sharing them while its
  `genlCx` forward map and generation stay the same."
  [t r]
  (let [mem *move-ancestors*
        {:keys [fwd gen]} (:genlCx t)
        [prev by-reader weight prev-gen] (when mem @mem)
        same? (and (identical? prev fwd) (= prev-gen gen))]
    (or (when same? (get by-reader r))
        (let [seen (graph/reach-all [r] #(with-root-parents % (walk-neighbours t :genlCx :fwd %)))]
          (when mem
            (let [n (+ (if same? (long (or weight 0)) 0) (count seen))]
              (cond
                (<= n move-ancestor-limit)
                (vreset! mem [fwd (assoc (when same? by-reader) r seen) n gen])
                (not same?) (vreset! mem nil))))
          seen))))

(defn move-batch
  "One group of moves sharing the same excluded edges and opposition check. Each
  drain, argument check and mint sweep builds its own, never shared between them.
  `caller` names which of the three it is, for the line `note-local-batch!` logs.
  The steps between slices moved with the edges (`take-slice-moves!`) come last."
  [kb edges caller & [{:keys [step? before arrived]}]]
  (let [idx (:index kb)]
    {:edges   (set edges)
     :step?   step?
     :before  before
     :arrived arrived
     :usable? (fn [a b] (not (reads/stored-opposed? idx (list 'genlCx a b))))
     :index   idx
     :clock   (:clock kb)
     :caller  caller
     :local?  (volatile! false)
     :cache   (volatile! nil)
     :exits   (volatile! nil)}))

(defn- note-local-batch!
  "Log once per batch that an opposed genlCx body keeps its walks local to each move.
  The line names the caller and how many edges the batch excludes, not the edges."
  [{:keys [caller edges local?]}]
  (when-not @local?
    (vreset! local? true)
    (trove/log! {:level :debug :id ::batch-walks-local
                 :data {:caller caller :edges (count edges)}})))

(defn- batch-table
  "The table `[held weight]` that `batch` holds in its volatile `slot`, for walks over the
  `genlCx` relation of the move's snapshot under `usable?`.  Answers nil when the walk
  stays local: with no batch, under a predicate not the batch's, or while any genlCx body
  is opposed, even between an index mutation and its clock tick.  The graph is read from
  the snapshot and the opposition clock at the call.  A different graph, generation or clock
  starts a fresh table, and only the latest is kept."
  [{:keys [fwd gen]} batch slot usable?]
  (when (and batch (identical? usable? (:usable? batch))
             (or (not (reads/stores-opposed-with-functor? (:index batch) 'genlCx))
                 (do (note-local-batch! batch) false)))
    (let [mem (slot batch)
          now (observe/change-clock (:clock batch))
          [prev g c held] @mem]
      (if (and (identical? prev fwd) (= gen g) (= now c))
        held
        (let [fresh (volatile! [{} 0])]
          (vreset! mem [fwd gen now fresh])
          fresh)))))

(defn- batch-walk
  "Share a walk without the batch's edges only for that exact mask and predicate
  (`batch-table`), bounded as for move-ancestors."
  [rel batch edge usable? walk]
  (if-let [table (when (contains? (:edges batch) edge) (batch-table rel batch :cache usable?))]
    (fn [r]
      (let [[by-reader weight] @table]
        (or (get by-reader r)
            (let [seen (walk r)
                  n    (+ (long weight) (count seen))]
              (when (<= n move-ancestor-limit)
                (vreset! table [(assoc by-reader r seen) n]))
              seen))))
    walk))

(defn- batch-besides
  "`up-besides` from the edge's own `sub`.  The first edge of `batch` out of `sub` in a
  scope walks by itself, since most starts have one.  The second labels one walk
  (`start-exits`, held in `batch-table`), which answers it and every later edge.  Each edge
  walks by itself when the walk stays local.  A scope map carries its reader, reading and
  change clock, so equal scopes read one set of edges.  A start asked once weighs one term.
  A start past `move-ancestor-limit` replaces those held, so the latest is always held."
  [t batch scope [sub super :as edge] usable?]
  (if-let [table (batch-table (:genlCx t) batch :exits usable?)]
    (let [k [scope sub]
          [held weight] @table
          exits (get held k)
          hold! (fn [x size]
                  (let [n (+ (long weight) (long size) (if exits -1 0))]
                    (vreset! table (if (<= n (long move-ancestor-limit)) [(assoc held k x) n] [{k x} size]))
                    x))]
      (if (nil? exits)
        (do (hold! ::asked 1)
            (up-besides t scope sub edge usable?))
        (reached-besides
         (if (not= ::asked exits)
           exits
           (caches/held-if-settled
            #(start-exits t scope sub usable?)
            #(hold! % (count (:all %)))))
         sub super)))
    (up-besides t scope sub edge usable?)))

(defn- without-steps
  "The neighbours by direction and context for a walk over taxonomy state `t` that leaves
  out the steps `steps` moved (`:step?` of a `move-batch`).  It reads the steps there were
  before the move (`:before`) when none has gone since, else every one, for the caller to filter."
  [t steps]
  (cond (:before steps) (fn [dir-key n] (into (get-in t [:genlCx dir-key n] #{}) ((:before steps) dir-key n)))
        (:step? steps)  (fn [dir-key n] (neighbours t :genlCx dir-key n))
        :else           (fn [dir-key n] (walk-neighbours t :genlCx dir-key n))))

(defn- arrival-gains
  "`walked-gains` for a step of the one new slice a batch brings, or nil for any other move.
  A slice inside the new one gains it alone when it saw what lies around it already, and so
  does every reader below; the new slice gains all it sees.  Only the slices next to the
  new one are asked, so no reader inside is walked from.  A placement can lose its place
  only under a new slice that joins two contexts, or where two lead up from it."
  [t under up [sub super] {:keys [edges arrived before index]}]
  (when (and arrived before (or (= sub arrived) (= super arrived))
             (every? (fn [[a b]] (or (= a arrived) (= b arrived))) edges)
             (not (reads/stores-opposed-with-functor? index 'genlCx)))
    (let [around (into #{} (keep (fn [[a b]] (when (= a arrived) b))) edges)
          inside (into #{} (keep (fn [[a b]] (when (= b arrived) a))) edges)
          adj    (without-steps t {:before before})
          walk   (fn [now? starts]
                   (graph/reach-all starts #(with-root-parents % (if now? (walk-neighbours t :genlCx :fwd %) (adj :fwd %)))))]
      (when (and (not-any? around inside)
                 (every? (fn [c] (or (every? #(contains? (before :fwd c) %) around)
                                     (let [saw (walk false [c])] (every? saw around))))
                         inside))
        (let [inner (disj (set under) arrived)
              row   (fn [gain readers]
                      (let [seen (walk true readers)]
                        {:gain gain :readers readers :seen seen :below (into #{} (remove up) seen)}))]
          {:groups    (->> (cond-> []
                             (seq inner) (conj (row #{arrived} inner))
                             (contains? under arrived)
                             (conj (row (into #{} (remove (walk false [arrived])) (walk true [arrived])) #{arrived})))
                           (remove (comp empty? :gain))
                           (sort-by #(mapv term-key (sort-by term-key (:gain %))))
                           vec)
           :displaced (if (next around)
                        (set under)
                        (into #{} (filter #(next (walk-neighbours t :genlCx :fwd %))) under))
           :seen      (walk true under)})))))

(defn- walked-gains
  "`context-move`'s `:gains` and `:displaced` over the snapshot `t`, as `{:groups
  :displaced :seen}`, or nil past `move-gain-readers`.  `:groups`: the readers of `under`
  that see a context through the edge `[sub super]` alone, grouped by that set, as `[{:gain
  G :readers R :seen S :below B} …]` in content order of the gain: `G` the contexts each
  reader of `R` sees now and not without the edge and the edges of `off` (the others moved
  with it), `S` the contexts a reader of `R` sees now, `B` the part of `S` that `up` does
  not hold.  `:displaced`: the contexts of `under` where a placement can lose its place to
  a more general one (`special/surplus-placements`), assuming no `except` hides an
  ingredient.  `:seen`: the contexts the readers of `under` see now."
  [t under up edge off usable?]
  (when (<= (count under) move-gain-readers)
    (let [rel     (:genlCx t)
          batch   (when (map? off) off)
          mask    (conj (if batch (:edges batch) (set off)) edge)
          step?   (or (:step? batch) (constantly false))
          adj     (without-steps t batch)
          memo    (fn [f] (let [m (volatile! {})]
                            (fn [r] (or (get @m r) (let [v (f r)] (vswap! m assoc r v) v)))))
          after   (memo (fn [r] (move-ancestors t r)))
          parents (fn [n] (filter #(and (not (contains? mask [n %])) (not (step? n %)) (usable? n %))
                                  (with-root-parents n (adj :fwd n))))
          without (memo (batch-walk rel batch edge usable? #(graph/reach-all [%] parents)))
          gain    (fn [r] (into #{} (remove (without r)) (after r)))
          by-gain (reduce (fn [acc r]
                            (let [s (after r)
                                  g (gain r)]
                              (if (empty? g)
                                acc
                                (update acc g (fn [e] (-> (or e {:readers #{} :seen #{}})
                                                          (update :readers conj r)
                                                          (update :seen into s)))))))
                          {} under)
          gainers (into #{} (comp (map (comp :readers val)) cat) by-gain)
          moves?  (fn [p]
                    (let [ap (after p)
                          wp (without p)
                          gp (gain p)
                          cs (filter #(and (not= % p) (or (contains? gp %) (contains? gainers %))) ap)
                          k  (into #{} (filter wp)
                                   (reduce #(if (contains? %1 %2) %1 (into %1 (after %2))) #{} cs))
                          low (reduce (fn [m x] (if (and (some? m) (contains? (without m) x)) m x))
                                      nil (disj k p))]
                      (and (seq k)
                           (not (and (some? low) (every? (without low) k))))))]
      {:groups    (->> by-gain
                       (map (fn [[g {:keys [readers seen]}]]
                              {:gain g :readers readers :seen seen :below (into #{} (remove up) seen)}))
                       (sort-by #(mapv term-key (sort-by term-key (:gain %))))
                       vec)
       :displaced (into #{} (filter moves?) under)
       :seen      (into #{} (mapcat after) under)})))

(defn- move-gains
  "`arrival-gains` of the move of `edge` where it answers, else `walked-gains`."
  [t under up edge off usable?]
  (or (when (map? off) (arrival-gains t under up edge off))
      (walked-gains t under up edge off usable?)))

(defn- genlCx-aug-rev
  "The children of `c` over the active `genlCx` edges with the implicit edge to CxUniverse
  added: the contexts whose `with-root-parents` hold `c`.  A context CxUniverse reaches
  gains every context node of the relation (`with-root`)."
  [t c]
  (if (= c root-cx)
    (set (context-nodes t))
    (walk-neighbours t :genlCx :rev c)))

(defn context-down-union
  "The contexts that inherit from a context of `cs`, in one walk: `context-down-global`
  over the set."
  [tax cs]
  (graph/reach-all (set cs) #(genlCx-aug-rev @tax %)))

(defn context-seen
  "The contexts some reader under `sub` sees over the active `genlCx` edges: one walk up
  from `sub`'s down-set (`context-move`'s `:seen`)."
  [tax sub]
  (let [under (set (context-down-global tax sub))
        t     @tax]
    (graph/reach-all under #(with-root-parents % (walk-neighbours t :genlCx :fwd %)))))

(defn pass-reach
  "The `genlCx` moves `edges` (`[sub super]` pairs) of one settle pass, their `:under`,
  `:seen` and `:below` read in one walk over the moved region.  A move's `:under` is the
  contexts below its `sub` (`context-down-global`), `:seen` the contexts reachable from
  those over the active edges, and `:below` `:seen` less `up(super)`.  Each context is
  labeled with the moves whose `:under` and `up(super)` hold it.  `under-of`, `seen-of` and
  `below-of` answer one move's set (nil for an edge not in `edges`), `union-of` a subset's
  `{:under :below}`, and a context's bits are its component's, so a cycle terminates
  (docs/contexts.md)."
  [tax edges]
  (let [t       @tax
        fwd     (fn [n] (walk-neighbours t :genlCx :fwd n))
        aug-fwd (fn [n] (with-root-parents n (fwd n)))
        edges   (into [] (distinct) edges)
        m       (count edges)]
    (if (zero? m)
      {:edges #{} :union-of (fn [_] {:under #{} :below #{}})
       :under-of (fn [_] nil) :seen-of (fn [_] nil) :below-of (fn [_] nil)}
      (let [idx      (persistent! (reduce (fn [acc [i e]] (assoc! acc e i))
                                          (transient {}) (map-indexed vector edges)))
            set-bit  (fn [^java.util.BitSet bs i] (.set bs (int i)) bs)
            sub-bits (reduce (fn [acc [i [sub _]]]
                               (update acc sub #(set-bit (or % (java.util.BitSet.)) i)))
                             {} (map-indexed vector edges))
            sup-bits (reduce (fn [acc [i [_ super]]]
                               (update acc super #(set-bit (or % (java.util.BitSet.)) i)))
                             {} (map-indexed vector edges))
            under    (graph/reach-all (into #{} (map first) edges)
                                      #(genlCx-aug-rev t %))
            comps    (let [cs (volatile! [])]
                       (graph/scc (into under (map second) edges) aug-fwd
                                  (fn [members] (vswap! cs conj members)))
                       (vec @cs))
            nc       (count comps)
            unit-of  (persistent!
                      (reduce (fn [acc [k members]]
                                (reduce (fn [a n] (assoc! a n k)) acc members))
                              (transient {}) (map-indexed vector comps)))
            node-ids (vec (keys unit-of))
            own-sub  (mapv #(reduce (fn [^java.util.BitSet acc n]
                                      (if-let [^java.util.BitSet b (get sub-bits n)]
                                        (do (.or acc b) acc) acc))
                                    (java.util.BitSet.) %) comps)
            own-sup  (mapv #(reduce (fn [^java.util.BitSet acc n]
                                      (if-let [^java.util.BitSet b (get sup-bits n)]
                                        (do (.or acc b) acc) acc))
                                    (java.util.BitSet.) %) comps)
            parents  (mapv (fn [k members]
                             (into #{} (comp (mapcat fwd) (keep unit-of)
                                             (remove #{k})) members))
                           (range nc) comps)
            children (reduce (fn [acc y]
                               (let [yk (unit-of y)]
                                 (reduce (fn [a pk]
                                           (if (and pk (not= pk yk))
                                             (update a pk (fnil conj #{}) yk) a))
                                         acc (into #{} (keep unit-of) (aug-fwd y)))))
                             (vec (repeat nc #{})) node-ids)
            root-reach (graph/reach-all [root-cx] fwd)
            root-down ^java.util.BitSet (reduce (fn [^java.util.BitSet bs [i [sub _]]]
                                                  (if (contains? root-reach sub)
                                                    (do (.set bs (int i)) bs)
                                                    bs))
                                                (java.util.BitSet.) (map-indexed vector edges))
            owner    (let [os (reduce (fn [acc k]
                                        (let [^java.util.BitSet bs (.clone ^java.util.BitSet (own-sub k))]
                                          (doseq [p (parents k)] (.or bs ^java.util.BitSet (acc p)))
                                          (assoc acc k bs)))
                                      (vec (repeat nc nil)) (range nc))]
                       (if (.isEmpty root-down)
                         os
                         (mapv (fn [k]
                                 (let [^java.util.BitSet bs (os k)]
                                   (if (some #(context-node? t %) (comps k))
                                     (do (.or bs root-down) bs)
                                     bs)))
                               (range nc))))
            seen-b   (reduce (fn [acc k]
                               (let [^java.util.BitSet bs (.clone ^java.util.BitSet (owner k))]
                                 (doseq [ch (children k)] (.or bs ^java.util.BitSet (acc ch)))
                                 (assoc acc k bs)))
                             (vec (repeat nc nil)) (range (dec nc) -1 -1))
            up-b     (reduce (fn [acc k]
                               (let [^java.util.BitSet bs (.clone ^java.util.BitSet (own-sup k))]
                                 (doseq [ch (children k)] (.or bs ^java.util.BitSet (acc ch)))
                                 (assoc acc k bs)))
                             (vec (repeat nc nil)) (range (dec nc) -1 -1))
            below-b  (mapv (fn [k]
                             (let [^java.util.BitSet bs (.clone ^java.util.BitSet (seen-b k))]
                               (.andNot bs ^java.util.BitSet (up-b k))
                               bs))
                           (range nc))
            collect  (fn [bs i]
                       (let [bit (int i)]
                         (into #{} (keep (fn [n]
                                           (when (.get ^java.util.BitSet (bs (unit-of n)) bit) n)))
                               node-ids)))
            union-of (fn [es]
                       (let [mask (java.util.BitSet.)]
                         (doseq [e es :let [i (get idx e)] :when (some? i)] (.set mask (int i)))
                         (if (.isEmpty mask)
                           {:under #{} :below #{}}
                           {:under (into #{} (keep (fn [n]
                                                     (when (.intersects ^java.util.BitSet
                                                            (owner (unit-of n)) mask)
                                                       n)))
                                         node-ids)
                            :below (into #{} (keep (fn [n]
                                                     (when (.intersects ^java.util.BitSet
                                                            (below-b (unit-of n)) mask)
                                                       n)))
                                         node-ids)})))]
        {:edges    (set edges)
         :union-of union-of
         :under-of (fn [e] (when-let [i (get idx e)] (collect owner i)))
         :seen-of  (fn [e] (when-let [i (get idx e)] (collect seen-b i)))
         :below-of (fn [e] (when-let [i (get idx e)] (collect below-b i)))}))))

(defn context-move
  "What the move of the `genlCx` edge `[sub super]` (stored, removed or flipped in label)
  shows or hides: the contexts some reader under `sub` sees through the edge and no other
  route.  `except-ctxs` holds the contexts stating an `except` reaching a `genlCx`
  supporter's support.  `usable?` refuses an edge the walks without the edge must not cross.
  `seen` holds the move's `:seen` delay.  `off` gives the other moved edges or a `move-batch`,
  whose moved steps a step is read without.  Keys: `:raw` (the global stratum), `:moved` (per reader class, `reader-classes`),
  `:shown` / `:hidden`, `:readers`, `:up`, and the delays `:under`, `:seen`, `:below`,
  `:gained-below`, `:gains`, `:displaced`.  `move-gains` answers the last two; they are nil
  while an `except` a reader under `sub` sees reaches a supporter, past `move-gain-readers`.  See docs/contexts.md, \"One context move\"."
  ([tax sub super except-ctxs usable?] (context-move tax sub super except-ctxs usable? nil nil))
  ([tax sub super except-ctxs usable? off] (context-move tax sub super except-ctxs usable? off nil))
  ([tax sub super except-ctxs usable? off seen]
   (let [t       @tax
         edge    [sub super]
         batch   (when (map? off) off)
         active? (or (contains? (get-in t [:genlCx :fwd sub] #{}) super) (step-pair? t sub super))
         step?   (when (map? off) (:step? off))
         off?    (if (and step? (step? sub super))
                   step?
                   (fn [a b] (and (= a sub) (= b super))))
         adj     (without-steps t (when (identical? off? step?) off))
         besides (if (slices-ordered? t :genlCx)
                   #(walk-besides t % sub off? usable? adj)
                   #(batch-besides t batch % edge usable?))
         up      (conj (set (context-up-global tax super)) super)
         raw     (into #{} (remove (besides nil)) up)
         under   (delay (set (context-down-global tax sub)))
         ;; one walk up from all of `under`: a union of each member's cached ancestor set
         ;; costs |under| × |ancestors|, cubic over a chain of moves in one pass
         seen    (cond
                   (nil? seen) (delay (let [t @tax]
                                        (graph/reach-all @under #(with-root-parents % (walk-neighbours t :genlCx :fwd %)))))
                   (delay? seen) seen
                   :else (delay seen))
         below   (delay (into #{} (remove up) @seen))
         walk    (delay (when (empty? except-ctxs) (move-gains t @under up edge off usable?)))
         classes (if (empty? except-ctxs)
                   {#{} sub}
                   (reader-classes tax sub @under except-ctxs))
         moved   (into #{}
                       (mapcat (fn [r]
                                 (let [scope (relation-scope tax :genlCx r)]
                                   (if (nil? scope)
                                     raw
                                     (remove (besides scope)
                                             (conj (set (closure-of-vis tax :genlCx :fwd super scope))
                                                   super))))))
                       (vals classes))]
     {:edge    edge
      :active? active?
      :raw     raw
      :moved   moved
      :shown   (if active? moved #{})
      :hidden  (if active? #{} moved)
      :readers (set (vals classes))
      :gains   (delay (:groups @walk))
      :displaced (delay (some-> @walk (dissoc :groups)))
      :up      up
      :under   under
      :seen    seen
      :below   below
      :gained-below
      (cond
        (root-context? super) (delay #{})
        (seq except-ctxs) below
        :else
        (delay (let [now     @tax
                     ;; the contexts that reach `super` without the edge, `super` included
                     kept    (graph/reach-all [super] (fn [n] (filter #(and (not (off? % n)) (usable? % n))
                                                                      (adj :rev n))))
                     gainers (remove kept @under)]
                 (into #{} (remove up)
                       (graph/reach-all gainers (fn [n] (remove #(and (= n sub) (= % super))
                                                                (with-root-parents n (walk-neighbours now :genlCx :fwd n)))))))))})))

(defn context-down
  "Contexts that inherit from `c`, including `c`, after context-visible genlCx
  exceptions.  While some `except` targets a `genlCx` supporter (`relation-filter-active?`)
  the raw candidates are filtered by each candidate's own forward answer, memoized per
  context and reading (`*network-belief*`, `*search*`) and keyed by the change clock;
  otherwise the raw closure is the answer.  At CxUniverse the raw closure is the answer:
  no `except` removes the implicit edge."
  [tax c]
  (let [raw (closure-of tax :genlCx :rev c)
        t   @tax]
    (if (or (root-context? c) (not (relation-filter-active? t :genlCx)))
      raw
      (let [rel  (:genlCx t)
            gen  (:gen rel)
            clock (observe/change-clock (:clock t))
            memo (:closure-memo t)
            m    @memo
            cur  (when (= gen (get-in m [:genlCx :gen])) (get m :genlCx))
            dv   (:down-vis cur)
            k    [c *network-belief* *search*]
            tl   (caches/tally-of memo :T7)]
        (or (when-let [s (when (= clock (:clock dv)) (get (:by-ctx dv) k))]
              (caches/hit tl)
              s)
            (caches/held-if-settled
             #(caches/recomputed tl (into #{} (filter (fn [d] (sees? tax d c))) raw))
             (fn [s]
               (caches/compare-retired tl k [gen clock] s)
               (swap! memo
                      (fn [mm]
                        (let [e  (get mm :genlCx)
                              e  (if (= gen (:gen e)) e {:gen gen :fwd {} :rev {}})
                              dv (:down-vis e)
                              dv (if (= clock (:clock dv)) dv {:clock clock :by-ctx {}})]
                          (assoc mm :genlCx
                                 (assoc e :down-vis (assoc-in dv [:by-ctx k] s))))))
               s)))))))

(defn genlCx?-global
  "Does context sub see context super through **any** active edge — no context
  scope.  The `genlCx` twin of `genl?-global`, and `sees?`'s unscoped read; `wff`
  uses it to refuse a cycle, which is a property of the whole edge set."
  [tax sub super]
  (or (reachable-in? tax :genlCx sub super) (implicit-reach? tax sub super)))

(defn genlCx-stored?-global
  "Does context sub reach context super over the stored active edges alone, without the
  implicit edge to CxUniverse?  `wff` refuses a `genlCx` edge that closes a stored cycle
  with it."
  [tax sub super]
  (reachable-in? tax :genlCx sub super))

(defn contexts-seen-with-global
  "The contexts of `xs` that a context at or below `c` sees, through every active
  `genlCx` edge: `x` at or above `c`, at or below `c`, or sharing a descendant with `c`.
  The last test walks the contexts below `c` and those below `x` one step each in turn
  and stops when one walk ends.  The walk below `c` is one for the call, and once it ends
  one walk up from its contexts answers every `x`, so the call costs the smaller of
  `c`'s down-set and the `xs`' down-sets together, plus that upward walk, and never
  builds the larger down-set."
  [tax c xs]
  (if (root-context? c)
    (set xs)
    (let [up    (context-up-global tax c)
          kids  #(seq (context-children-global tax %))
          ;; one step of a depth-first walk of the contexts at or below a start: the stack
          ;; holds child seqs, so a context with n children costs one step, not n
          step  (fn [[seen stack]]
                  (let [s     (peek stack)
                        n     (first s)
                        stack (if-let [more (next s)] (conj (pop stack) more) (pop stack))]
                    (if (contains? seen n)
                      [seen stack]
                      [(conj seen n) (if-let [cs (kids n)] (conj stack cs) stack)])))
          start (fn [a] [#{a} (if-let [cs (kids a)] (list cs) ())])
          done? #(empty? (second %))
          ;; the walk below `c`, one for the whole call: each `x`'s walk advances it a step
          ;; per step of its own, so the `xs` together advance it through `c`'s down-set at
          ;; most once
          wc    (volatile! (start c))
          ;; the contexts at or above a context at or below `c`, once that walk ended: one
          ;; upward walk, each context visited once
          above (delay (loop [seen (first @wc), stack (vec (first @wc))]
                         (if-let [n (peek stack)]
                           (let [ps (into [] (remove seen) (context-parents-global tax n))]
                             (recur (into seen ps) (into (pop stack) ps)))
                           seen)))
          ;; `x` and `c` share a descendant, found in the smaller of their down-sets
          shares? (fn [x]
                    (loop [wx (start x)]
                      (cond (done? @wc) (contains? @above x)
                            (done? wx)  (boolean (some #(genlCx?-global tax % c) (first wx)))
                            :else       (do (vswap! wc step) (recur (step wx))))))]
      (into #{} (filter #(or (contains? up %) (genlCx?-global tax % c) (shares? %))) xs))))

(defn sees? "Does context k see assertions in context y?" [tax k y]
  (or (if-some [scope (relation-scope tax :genlCx k)]
        (let [t @tax]
          (reachable-filtered? k y t :genlCx scope (prune-depth t :genlCx) (:scc (:genlCx t))))
        (reachable-in? tax :genlCx k y))
      (and (rooted? k) (sees? tax root-cx y))))

(defn seeing-member
  "The member of `ctxs` that sees every other member, or nil.  It is a maximal common
  descendant; two members that see each other tie by `term-min` (docs/contexts.md,
  \"Context placement of justifications\")."
  [tax ctxs]
  (let [seers (filter (fn [k] (every? #(sees? tax k %) ctxs)) ctxs)]
    (when (seq seers) (term-min seers))))

(defn- placement-rep
  "The one context that stands for `k`'s mutually-visible group (`term-min`), or `k` when it
  is in no cycle.  Applied to both exits of its callers (docs/contexts.md)."
  [tax k]
  (get (:scc (:genlCx @tax)) k k))

(defn- common-descendant-set
  "Every context that sees all of `cs` — the intersection of the down closures,
  stopping at the first empty intermediate rather than intersecting the rest into
  nothing.  CxUniverse is dropped first, since every context sees it; `cs` holding
  CxUniverse alone answers `#{CxUniverse}`, the one member a caller can place at."
  [tax cs]
  (let [cs' (remove root-context? cs)]
    (cond
      (seq cs') (reduce (fn [acc c]
                          (let [i (set/intersection acc (context-down tax c))]
                            (if (seq i) i (reduced i))))
                        (context-down tax (first cs')) (rest cs'))
      (seq cs)  #{root-cx}
      :else     #{})))

(defn max-cxs
  "The maximal (most general) contexts in `ctxs` under the current visibility relation,
  for a set the caller already filtered: `extremal` over each one's `context-up`, each
  survivor collapsed to its cycle's one name (`placement-rep`).  With `member?`, any
  context `member?` holds of strikes one below it (`extremal`).  See docs/contexts.md."
  ([tax ctxs] (let [s (set ctxs)] (max-cxs tax s s)))
  ([tax ctxs member?]
   (into #{} (map #(placement-rep tax %)) (extremal #(context-up tax %) false member? ctxs))))

(defn- descendant-frontier
  "The common descendants that a walk down the `genlCx` edges from `c0` meets first:
  the walk descends through the contexts `in?` rejects and stops at each it accepts.

  Every maximal common descendant is among them.  The common descendants are closed
  downward, so each context on a path from `c0` down to a maximum sits outside them, and
  the walk passes through it.  The walk visits `c0`'s descendants that are not common
  descendants, which the intersection of the down closures reads as well, and none of the
  common descendants below the ones it meets."
  [tax c0 in?]
  (let [t @tax]
    (loop [todo [c0] seen #{c0} found #{}]
      (if-let [k (peek todo)]
        (if (in? k)
          (recur (pop todo) seen (conj found k))
          (let [kids (remove seen (walk-neighbours t :genlCx :rev k))]
            (recur (into (pop todo) kids) (into seen kids) found)))
        found))))

(defn- maximal-common-descendants*
  "The general path of `maximal-common-descendant-contexts`, below — every case its
  one-context fast exit does not answer.  The answer is a function of the context set,
  the `genlCx` relation and its supporters' visibility under the reading
  (`*network-belief*`, `*search*`), so a reading pass holds it under those
  (`pass-held`)."
  [tax ctxs]
  ;; `into []` with the transducer: `clojure.core/distinct`'s seq arity throws on a set
  (let [cs (into [] (distinct) ctxs)]
    (pass-held
     [::maximal-common-descendants (set cs) *network-belief* *search*]
     #(if-let [k (seeing-member tax cs)]
        #{(placement-rep tax k)}
        (if (relation-filter-active? @tax :genlCx)
          ;; an except on a `genlCx` supporter hides edges the raw adjacency still holds,
          ;; which the walk would pass through
          (max-cxs tax (common-descendant-set tax cs))
          (let [cs    (into [] (remove root-context?) cs)
                downs (mapv (fn [c] (context-down tax c)) cs)
                in?   (fn [k] (every? (fn [d] (contains? d k)) downs))
                c0    (nth cs (apply min-key (fn [i] (count (nth downs i))) (range (count cs))))]
            (max-cxs tax (descendant-frontier tax c0 in?) in?)))))))

(defn maximal-common-descendant-contexts
  "The maximal elements of the common descendants of `ctxs` (the contexts K with each ctx
  in up(K)), as a set: possibly empty, possibly several.  Places a forward-derived sentex
  given the contexts of the rule and its antecedent facts.  Early exits: a member that sees
  every other (`seeing-member`), and an intersection that empties.  Mutually visible
  contexts collapse to one by `term-min`.  See docs/contexts.md."
  [tax ctxs]
  (let [c0 (first ctxs)]
    (if (and observe/*chain-fast-paths*
             (some? c0)
             (every? #(= c0 %) (next ctxs)))
      ;; every member is the one context: the general path's `seeing-member` answer, without
      ;; building the distinct vector.  `placement-rep` still runs.
      #{(placement-rep tax c0)}
      (maximal-common-descendants* tax ctxs))))

(defn common-descendants
  "Every context that sees all of `ctxs` — the intersection of their down closures.
  The set `maximal-common-descendant-contexts` takes the maxima of, for a caller that
  needs to ask something *of each member* rather than only where the most general ones
  are (`clashes/exposed-clashes` asks each whether it can prove a disjointness)."
  [tax ctxs]
  (common-descendant-set tax (into [] (distinct) ctxs)))

(defn common-descendant?
  "Does any context see every member of `ctxs` — is the common-descendant-set
  non-empty?  The boolean of `maximal-common-descendant-contexts`, for the callers
  that only ever ask existence (`settle`'s nogood pairing asks it of every opposed
  belief pair): the maximality filter never runs, the comparable case never reads a
  closure, and the fallback intersection stops at the first empty."
  [tax ctxs]
  ;; `into []` with the transducer, for `maximal-common-descendants*`'s reason
  (let [cs (into [] (distinct) ctxs)]
    (boolean (and (seq cs)
                  (or (seeing-member tax cs)
                      (seq (common-descendant-set tax cs)))))))

(defn- with-pair-meets
  "The set `acc` with what `meet`, `(fn [a b])` answering a set of contexts, answers for
  each of its pairs."
  [meet acc]
  (into acc
        ;; contexts are symbols, so order them directly — a `str` would be
        ;; rebuilt for both on every pair of an n² sweep, and the result
        ;; is a set, so the pair-dedup order is immaterial anyway
        (for [a acc, b acc
              :when (neg? (compare a b))
              m (meet a b)]
          m)))

(defn- close-under-meets
  "`ctxs` closed under `meet`, `(fn [a b])` answering a set of contexts, over its pairs.
  Fewer than two contexts close with no call."
  [meet ctxs]
  (let [start (set ctxs)]
    (if (< (count start) 2)
      start
      (loop [acc start]
        (let [more (with-pair-meets meet acc)]
          (if (= more acc) acc (recur more)))))))

(defn- pairwise-meet-closure
  "`meet-closure` by comparing every pair of the set to a fixpoint: the path for a relation
  `label-meet-closure` does not read."
  [tax ctxs]
  (close-under-meets #(maximal-common-descendant-contexts tax [%1 %2]) ctxs))

(defn- most-specific
  "The contexts in the set `labels` that no other one of them sees.  Fewer than two are
  answered with no comparison, and contexts that all see each other answer none."
  [tax labels]
  (if (< (count labels) 2)
    labels
    (remove (fn [a] (some (fn [b] (and (not= a b) (sees? tax b a))) labels)) labels)))

(defn- label-meet-closure
  "`meet-closure` of the set `seeds` in one pass over an acyclic `genlCx` relation with
  repaired depths and no `except` holes.  A seed is its own label.  Any other context takes
  the `most-specific` of its parents' labels: one is its label, and two or more make the
  context a meet, which is its own label.  The pass labels each non-seed context with two
  parents and its ancestors up to the first seed, parents first by `:depth`, or by the size
  of the ancestor set where slices are ordered by no stored edge.  See
  docs/contexts.md, \"How the closure is computed\"."
  [tax seeds]
  (let [t       @tax
        slices? (slices-ordered? t :genlCx)
        fwd     (if slices? #(walk-neighbours t :genlCx :fwd %) (:fwd (:genlCx t)))
        joins   (into [] (filter #(and (not (contains? seeds %)) (< 1 (count (fwd %)))))
                      (if slices? (context-nodes t) (keys fwd)))
        reached (graph/reach-all joins #(when-not (contains? seeds %) (fwd %)))
        height  (if slices? #(count (context-up-global tax %)) (:depth (:genlCx t)))]
    (loop [todo (sort-by height reached), labels {}, closed seeds]
      (if-let [[c & more] (seq todo)]
        (let [ls (if (contains? seeds c)
                   [c]
                   (most-specific tax (into #{} (keep labels) (fwd c))))]
          (cond
            (empty? ls) (recur more labels closed)
            (next ls)   (recur more (assoc labels c c) (conj closed c))
            :else       (recur more (assoc labels c (first ls)) closed)))
        closed))))

(defn- few-pairs?
  "Does comparing every pair of `n` contexts cost less than one `label-meet-closure` over
  `rel`?  One pair costs about 32 contexts of the pass.  This choice moves cost, not the
  answer."
  [rel n]
  (< (* 16 (long n) (dec (long n))) (count (:fwd rel))))

(defn meet-closure
  "`ctxs` closed under `maximal-common-descendant-contexts` of its pairs: every context
  where two or more of them meet, plus the members.  Fewer than two contexts close with no
  read.  A `genlCx` relation with a cycle, unrepaired depths or an `except` reaching a
  supporter is read pair by pair (`pairwise-meet-closure`).  Any other is labelled in one
  pass (`label-meet-closure`) once the set holds too many pairs to compare (`few-pairs?`).
  See docs/contexts.md."
  [tax ctxs]
  (let [seeds (set ctxs)
        t     @tax
        rel   (:genlCx t)]
    (cond
      (< (count seeds) 2) seeds
      (or (:loose? rel) (seq (:scc rel)) (relation-filter-active? t :genlCx)
          (and (slices-ordered? t :genlCx) (slices-mutual? t)))
      (pairwise-meet-closure tax seeds)
      :else
      (loop [acc seeds]
        (if (few-pairs? rel (count acc))
          (let [more (with-pair-meets #(maximal-common-descendant-contexts tax [%1 %2]) acc)]
            (if (= more acc) acc (recur more)))
          (label-meet-closure tax acc))))))

(defn meet-closure-global
  "`meet-closure` over the active `genlCx` edges with no `except` holes: each pair's
  maximal common descendants under `context-down-global` and `context-up-global`.  For a
  read that takes its ancestor sets from `context-up-global`."
  [tax ctxs]
  (close-under-meets
   (fn [a b]
     (cond (root-context? a) #{b}
           (root-context? b) #{a}
           :else (into #{} (map #(placement-rep tax %))
                       (extremal #(context-up-global tax %) false
                                 (set/intersection (context-down-global tax a)
                                                   (context-down-global tax b))))))
   ctxs))

;; ---- disjointness --------------------------------------------------------

(defn add-disjoint
  ([tax a b handle] (add-disjoint tax a b handle nil))
  ([tax a b handle ctx] (add-supported tax [:disjoint #{a b}] handle ctx)))
(defn del-disjoint! [tax a b handle] (del-supported! tax [:disjoint #{a b}] handle))

(defn add-diachronic
  ([tax a b handle] (add-diachronic tax a b handle nil))
  ([tax a b handle ctx] (add-supported tax [:diachronic #{a b}] handle ctx)))
(defn del-diachronic! [tax a b handle] (del-supported! tax [:diachronic #{a b}] handle))

;; ---- sibling-disjoint exceptions: the exemption from the separation marks --------
;; docs/taxonomy.md, "Disjointness", the `siblingDisjointException` entry.

;; `hash-set`, not a set literal: `(siblingDisjointException a a)` is stored (the
;; related-types family reports it), and a literal over two equal values throws.
(defn add-sib-exception
  ([tax a b handle] (add-sib-exception tax a b handle nil))
  ([tax a b handle ctx] (add-supported tax [:sib-exception (hash-set a b)] handle ctx)))
(defn del-sib-exception! [tax a b handle] (del-supported! tax [:sib-exception (hash-set a b)] handle))

(defn- member-keys
  "The `[:member m t]` keys with a stored supporter: those the stored facts of functor `m`
  install, or a raw taxonomy's walk."
  [t m]
  (let [member? (fn [k] (and (= :member (nth k 0)) (= m (nth k 1))))]
    (if (:raw? t)
      (into #{} (filter member?) (keys (reads/as-stored-supporter-map (:index t))))
      (into #{} (comp (mapcat #(keys-of t %)) (filter member?)) (extent-handles t [m])))))

(defn- forget-metatype
  "Drop `m` entirely: the mark, its recorded members, and their contexts and dirty marks
  under the member keys `ks`, whose supporters `unmark-disjoint-metatype!` retires from the
  index store."
  [t m ks]
  (-> t
      (update :disjoint-metatypes disj m)
      (update :metatype-members dissoc m)
      (as-> t (reduce #(set-cache-ctxs %1 %2 nil) t ks))
      (update :cache-dirty #(reduce disj % ks))
      (update-in [:supporters :by-key] #(apply dissoc % ks))))

(defn mark-disjoint-metatype
  ([tax m handle] (mark-disjoint-metatype tax m handle nil))
  ([tax m handle ctx] (add-supported tax [:metatype m] handle ctx)))
(defn unmark-disjoint-metatype!
  "Drop `handle`'s support for the mark on `m`.  The last supporter going forgets `m`
  (`forget-metatype`), and its members' supporters leave the index store with it."
  [tax m handle]
  (retire! tax [:metatype m] handle)
  (let [t       @tax
        members (when (zero? (long (reads/stored-supporter-count-global (:index t) [:metatype m])))
                  (into {} (map (fn [k] [k (supporters-of t k)])) (member-keys t m)))]
    (doseq [[k sup] members, h (keys sup)] (retire! tax k h))
    (swap! tax (fn [t]
                 (let [t (update-in t [:supporters :by-handle]
                                    #(apply dissoc % (mapcat (comp keys val) members)))]
                   (supported-del t [:metatype m] handle #(forget-metatype % m (keys members)))))))
  tax)
(defn disjoint-metatype? [tax m] (contains? (:disjoint-metatypes @tax) m))
(defn disjoint-metatypes [tax] (:disjoint-metatypes @tax))

(def separation-functors
  "The functors whose sentence moves which pairs are separated, beside `disjoint`, a
  `genl` edge (a cover's installed ones included) and a disjoint metatype's membership."
  '#{partition separating disjoint_metatype sibling_disjoint siblingDisjointException})

(defn stored-disjoint-metatype?
  "Whether some stored sentex marks `m` a disjoint metatype, believed or not: the presence
  check `special/structural-integrate`'s member arm reads (docs/taxonomy.md,
  \"Disjointness\")."
  [tax m]
  (pos? (long (reads/stored-supporter-count-global (:index @tax) [:metatype m]))))
(defn stored-disjoint-metatypes
  "Every metatype some stored sentex marks, believed or not: the set
  `special/post-taxonomy-supporters!`'s member pass walks."
  [tax]
  (stored-metatypes @tax))

(defn add-metatype-member
  ([tax m t handle] (add-metatype-member tax m t handle nil))
  ([tax m t handle ctx] (add-supported tax [:member m t] handle ctx)))
(defn del-metatype-member! [tax m t handle] (del-supported! tax [:member m t] handle))
(defn metatype-members [tax m] (get-in @tax [:metatype-members m] #{}))

;; ---- sibling disjointness ------------------------------------------------
;; Only the mark is stored, so `unmark-sibling-disjoint!` is the plain `del-supported!`
;; and not `forget-metatype` (docs/taxonomy.md, "Disjointness").

(defn mark-sibling-disjoint
  ([tax c handle] (mark-sibling-disjoint tax c handle nil))
  ([tax c handle ctx] (add-supported tax [:sib-disjoint c] handle ctx)))
(defn unmark-sibling-disjoint! [tax c handle] (del-supported! tax [:sib-disjoint c] handle))
(defn sibling-disjoints [tax] (:sibling-disjoint @tax))

;; ---- covering: the parts that exhaust a whole ----------------------------
;; docs/taxonomy.md, "Covering: a whole and the parts named against it".

(defn cover-key
  "The support key one whole-and-parts declaration is held under: `[:cover [whole parts]
  kind]`, with `parts` deduplicated and sorted by printed name, so a KB without the
  commutativity marks records the key a canonicalized one records."
  [whole parts kind]
  [:cover [whole (vec (sort-by nm/print-key (distinct parts)))] kind])

(defn add-cover
  ([tax whole parts kind handle] (add-cover tax whole parts kind handle nil))
  ([tax whole parts kind handle ctx] (add-supported tax (cover-key whole parts kind) handle ctx)))

(defn del-cover! [tax whole parts kind handle]
  (del-supported! tax (cover-key whole parts kind) handle))

(defn separating-covers
  "Every `partition` and `separating` declaration, as `[whole parts kind]`
  (`separating-kind?`)."
  [tax] (:partitions @tax))

(defn coverings
  "Every `covering` and `partition` declaration, as `{whole #{[parts kind]}}`
  (`covering-kind?`)."
  [tax] (:covers @tax))

(defn covers-naming
  "Every `covering` and `partition` declaration naming `part` among its parts, as
  `[whole parts kind]`."
  [tax part]
  (get-in @tax [:cover-parts part] #{}))

(defn covers-naming-visible
  "`covers-naming` cut to the declarations `context` sees; an unscoped `context` sees
  every one."
  [tax part context]
  (let [ds (covers-naming tax part)]
    (if (and (scoped-context? context) (seq ds))
      (let [vis? (delayed-entry-visibility tax context)]
        (filterv (fn [[whole parts kind]] (vis? [:cover [whole parts] kind])) ds))
      (vec ds))))

(defn- genls-at
  "`t`'s supertypes as `context` reads them: through the edges some supporter states in
  an ancestor set (`genls-asserted-in`), from a concrete context (`genls`), or through
  every edge (`genls-global`)."
  [tax t context]
  (cond (set? context)            (genls-asserted-in tax t context)
        (or (scoped-context? context) (own-reading? context)) (genls tax t context)
        :else                     (genls-global tax t)))

(defn- exemption
  "`(fn [x y])` → does a `siblingDisjointException` over the pair `x`, `y` exempt it from
  the separation marks for a reader at `context`: one with a supporter `context` reads
  (`entry-visibility`), or, for an unscoped `context`, any stored one."
  [tax context]
  (let [idx (:sib-exception-index @tax)]
    (cond
      (empty? idx)
      (constantly false)

      (or (set? context) (scoped-context? context) (own-reading? context))
      (let [vis? (delayed-entry-visibility tax context)]
        (fn [x y] (and (contains? (get idx x) y)
                       (vis? [:sib-exception (hash-set x y)]))))

      :else
      (fn [x y] (contains? (get idx x) y)))))

(defn believed-exemption
  "`exemption` for a reader with ancestor set `up` that reads belief: `(fn [x y])` → does
  a `siblingDisjointException` over the pair `x`, `y` have a supporter stated in `up` that
  `hidden?` does not name?  `hidden?` names the handles the reader does not believe or
  see, or is nil."
  [tax up hidden?]
  (let [idx (:sib-exception-index @tax)]
    (if (empty? idx)
      (constantly false)
      (fn [x y]
        (boolean
         (and (contains? (get idx x) y)
              (some (fn [[h c]] (and (or (nil? c) (contains? up c)) (not (and hidden? (hidden? h)))))
                    (supporters-of @tax [:sib-exception (hash-set x y)]))))))))

(defn exception-between?
  "Does a stored `siblingDisjointException` name a type of the set `as` and one of the set
  `bs`, over every reader?"
  [tax as bs]
  (let [idx     (:sib-exception-index @tax)
        [ps qs] (if (<= (count as) (count bs)) [as bs] [bs as])]
    (boolean (and (seq idx)
                  (some (fn [x] (some #(contains? qs %) (get idx x))) ps)))))

(defn sib-exceptions?
  "Is any `siblingDisjointException` stored?"
  [tax]
  (boolean (seq (:sib-exception-index @tax))))

(defn covers-of
  "Every covering declaration over `whole`, as `[parts kind]`."
  [tax whole]
  (get-in @tax [:covers whole] #{}))

(defn covers-over
  "Every `covering` and `partition` declaration over `t` or a supertype of `t` that
  `context` sees, as `[whole parts]`.  `context` may be an ancestor set (`genls-at`)."
  [tax t context]
  (let [covers  (:covers @tax)]
    (if (empty? covers)
      []
      (let [scoped? (or (set? context) (scoped-context? context))
            as      (genls-at tax t context)
            vis?    (when scoped? (delayed-entry-visibility tax context))
            wholes  (if (< (count covers) (count as))
                      (filter #(contains? as %) (keys covers))
                      (filter #(contains? covers %) as))]
        (into []
              (mapcat (fn [whole]
                        (keep (fn [[parts kind]]
                                (when (or (not scoped?) (vis? [:cover [whole parts] kind]))
                                  [whole parts]))
                              (get covers whole))))
              wholes)))))

(defn covers-over-global-fn
  "`(fn [t])` → `covers-over` of `t` unscoped, for a caller asking it of many types.  The
  fn reads the wholes above `t` through one `genls-global-among` memo, dropped when the
  `genl` relation or the stored covers move."
  [tax]
  (let [memo (volatile! nil)]
    (fn [t]
      (let [{:keys [covers genl]} @tax]
        (if (empty? covers)
          []
          (let [[c g among m] @memo
                [among m]     (if (and (identical? c covers) (identical? g genl))
                                [among m]
                                (let [fresh [(set (keys covers)) (volatile! {})]]
                                  (vreset! memo (into [covers genl] fresh))
                                  fresh))]
            (into [] (mapcat (fn [whole] (map (fn [[parts _]] [whole parts]) (get covers whole))))
                  (genls-global-among tax t among m))))))))

;; ---- the separation test: one frame read by the test and the enumerations ----
;; docs/taxonomy.md, "What the question is asked of" and "Enumerating instead of testing".

(defn- separable-terms
  "The types a separation can reach another through: those declared disjoint from
  something, the members of a disjoint metatype, the sibling-disjoint parents and the
  parts of a separating cover.  Held in the closure cache under `inputs`."
  [tax inputs]
  (let [t   @tax
        lru (:closure-lru t)
        k   [:separable-terms inputs]]
    (or (caches/lru-get lru k)
        (caches/lru-put! lru k
                         (-> (set (keys (:disjoint-index t)))
                             (into (mapcat #(get (:metatype-members t) %)) (:disjoint-metatypes t))
                             (into (:sibling-disjoint t))
                             (into (mapcat second) (:partitions t)))))))

(defn- separable-genls
  "`genls-global` of `a` cut to `separable-terms`, built from the parents' cuts
  (`reach-by-parents`) and held in the closure cache under the `genl` generation and the
  separation inputs.  A build handed back (a cycle `:scc` has not recorded, a parent's cut
  evicted) cuts the closure instead."
  [tax a]
  (let [t     @tax
        rel   (:genl t)
        lru   (:closure-lru t)
        sep   (separation-inputs tax)
        terms (separable-terms tax sep)
        key   (fn [n] [:genl (:gen rel) :separable sep n])
        scc   (:scc rel)
        node  (get scc a a)]
    (if (empty? terms)
      #{}
      (or (caches/lru-get lru (key node))
          (reach-by-parents node #(get (:fwd rel) %) scc
                            #(caches/lru-get lru (key %))
                            #(caches/lru-put! lru (key %1) %2)
                            (filter terms) nil)
          (into #{} (filter terms) (genls-global tax a))))))

(defn separable?
  "Does a separation reach `t` from above: is `t` or a supertype of `t` in
  `separable-terms`?"
  [tax t]
  (boolean (seq (separable-genls tax t))))

(defn sentence-separation-ends
  "The types `sentence` names whose subtypes' separations it moves, arriving or leaving,
  as a set: the lower end of each `genl` edge it installs (`installed-edges`) whose upper end
  is `separable?`, the types a stated `disjoint`, `siblingDisjointException` or
  `sibling_disjoint` mark names, the parts of a `partition` or `separating` declaration, the
  members of a `disjoint_metatype` mark, and for a membership in a disjoint metatype the
  type it names and the metatype's members.  The sentence twin of `separation-ends`;
  taxonomy reads alone."
  [tax sentence]
  (let [f (when (seq? sentence) (nm/functor sentence))]
    (if-not (symbol? f)
      #{}
      (let [args (nm/args sentence)]
        (cond-> (into #{} (keep (fn [[sub super]] (when (separable? tax super) sub)))
                      (installed-edges sentence))
          (contains? '#{disjoint siblingDisjointException sibling_disjoint} f)
          (into (filter symbol?) args)
          (contains? '#{partition separating} f)
          (into (second (cover-parts sentence)))
          (= 'disjoint_metatype f)
          (into (metatype-members tax (first args)))
          (and (= 1 (count args)) (disjoint-metatype? tax f))
          (-> (into (metatype-members tax f)) (into (filter symbol?) args)))))))

(defn- intact-scc
  "The part of `rel`'s component map (`:scc`) whose components stay strongly connected
  through the edges `scope` sees, held through `held` / `hold!` under `k`.  A component
  the scope breaks is left out."
  [t rel scope held hold! k]
  (let [scc (:scc rel)]
    (if (empty? scc)
      scc
      (or (held k)
          (let [whole? (fn [[r ms]]
                         (every? (fn [[m]]
                                   (let [vis (set (visible-neighbours t :genl :fwd scope m))]
                                     (every? #(or (not= r (get scc %)) (contains? vis %))
                                             (get (:fwd rel) m))))
                                 ms))
                v      (into {} (comp (filter whole?) (mapcat val)) (group-by val scc))]
            (hold! k v)
            v)))))

(defn- separable-genls-at
  "`genls-at` of `a` from `context` cut to `separable-terms`, or a superset holding no
  other separable type.  For an ancestor set, built from the parents' cuts through the
  edges it sees (`reach-by-parents`, `intact-scc`) and held in the closure cache; a
  concrete context, and a type whose build hands back, answer the scoped closure uncut."
  [tax a context]
  (let [sep   (separation-inputs tax)
        terms (separable-terms tax sep)
        scope (when (seq terms)
                (cond (set? context)            context
                      (or (scoped-context? context) (own-reading? context))
                      (relation-scope tax :genl context)))
        t     @tax
        rel   (:genl t)
        lru   (:closure-lru t)
        held  #(caches/lru-get lru %)
        hold! #(caches/lru-put! lru %1 %2)]
    (cond
      (empty? terms)                           #{}
      (and (nil? scope) (not (set? context)))  (separable-genls tax a)
      (not (set? context))                     (genls-at tax a context)
      :else
      (let [scc  (intact-scc t rel scope held hold! [:genl (:gen rel) :intact-scc scope])
            node (get scc a a)
            key  (fn [n] [:genl (:gen rel) :separable-at scope sep n])
            got  (held (key node))]
        (cond
          (= ::uncut got) (genls-at tax a context)
          (some? got)     got
          :else
          (or (reach-by-parents node #(visible-neighbours t :genl :fwd scope %) scc
                                #(let [h (held (key %))] (when-not (= ::uncut h) h))
                                #(hold! (key %1) %2)
                                (filter terms) nil)
              (do (hold! (key node) ::uncut)
                  (genls-at tax a context))))))))

(defn- separations?
  "Does the taxonomy hold a `disjoint` pair, a disjoint metatype, a sibling-disjoint
  parent or a separating cover?"
  [tax]
  (let [t @tax]
    (boolean (or (seq (:disjoint-index t)) (seq (:disjoint-metatypes t))
                 (seq (:sibling-disjoint t)) (seq (:partitions t))))))

(defn- separation-frame
  "What a disjointness question about `a` reads before any candidate is named, as
  `{:scoped? :seps :metas :sibs :parts :pair-vis? :member-vis?}`: `a`'s separable
  supertypes with what each is declared disjoint from, the metatypes and separating
  covers holding one of them, the sibling-disjoint parents among them, and the visibility
  predicates `context` imposes.  A nil, variable or unscoped `context` gives
  constantly-true predicates."
  [tax a context]
  (let [scoped? (or (set? context) (scoped-context? context) (own-reading? context))
        ;; only the sibling arm's chain reads the whole closure, `all-as`
        as      (if scoped? (separable-genls-at tax a context) (separable-genls tax a))
        all-as  (if scoped? (delay (genls-at tax a context)) (delay (genls-global tax a)))
        t       @tax
        members (:metatype-members t)
        vis?    (when scoped? (delayed-entry-visibility tax context))
        pair-vis?   (if scoped?
                      (fn [x y] (vis? [:disjoint #{x y}]))
                      (fn [_ _] true))
        meta-vis?   (if scoped?
                      (fn [m] (vis? [:metatype m]))
                      (fn [_] true))
        member-vis? (if scoped?
                      (fn [m ty] (vis? [:member m ty]))
                      (fn [_ _] true))
        sib-vis?    (if scoped?
                      (fn [c] (vis? [:sib-disjoint c]))
                      (fn [_] true))
        part-vis?   (if scoped?
                      (fn [whole ps kind] (vis? [:cover [whole ps] kind]))
                      (fn [_ _ _] true))
        ;; `a`'s separable supertypes, each with what it is declared disjoint from
        seps  (let [didx (:disjoint-index t)]
                (into [] (keep (fn [x] (when-let [ys (get didx x)] [x ys]))) as))
        ;; `[m members in-a]` per metatype holding a supertype of `a`
        metas (into []
                    (keep (fn [m]
                            (let [ms (get members m)]
                              (when (and (seq ms) (meta-vis? m))
                                (let [in-a (filterv #(and (contains? as %) (member-vis? m %)) ms)]
                                  (when (seq in-a) [m ms in-a]))))))
                    (:disjoint-metatypes t))
        ;; `[c under-c? below-a]` per sibling-disjoint parent above `a`: `under-c?` reads a
        ;; type's own supertypes, and `below-a` holds the proper specializations of `c` above `a`
        sibs  (into []
                    (keep (fn [c]
                            (when (and (contains? as c) (sib-vis? c))
                              (let [under-c? (fn [x]
                                               (contains? (genls-at tax x context) c))
                                    below-a  (filterv #(and (not= % c) (under-c? %)) @all-as)]
                                (when (seq below-a) [c under-c? below-a])))))
                    (:sibling-disjoint t))
        ;; `[parts in-a key]` per separating cover with a part above `a`
        parts (into []
                    (keep (fn [[whole ps kind]]
                            (when (part-vis? whole ps kind)
                              (let [in-a (filterv #(contains? as %) ps)]
                                (when (seq in-a) [ps in-a [:cover [whole ps] kind]])))))
                    (:partitions t))]
    {:scoped? scoped? :seps seps :metas metas :sibs sibs :parts parts
     :pair-vis? pair-vis? :member-vis? member-vis?}))

(defn separation-test
  "`disjointness-test`, or nil when no declaration reaches `a`: a caller testing many
  candidates against `a` learns from the nil that every one answers false, and tests
  none.  Unscoped (`context` nil), the test is symmetric: when `a`'s answers `b`,
  `b`'s answers `a`, so a nil for `a` also means no candidate's test answers `a`."
  ([tax a context]
   (when (separations? tax) (separation-test tax a context (exemption tax context))))
  ([tax a context exempt?]
   (let [{:keys [scoped? seps metas sibs parts pair-vis? member-vis?]}
         (when (separations? tax) (separation-frame tax a context))]
     (when-not (and (empty? seps) (empty? metas) (empty? sibs) (empty? parts))
       ;; genl-relatedness is read globally (docs/taxonomy.md, "Disjointness")
       (let [genl-related? (fn [x y] (or (genl?-global tax x y) (genl?-global tax y x)))]
         (fn [b]
           (let [bs     (if scoped? (separable-genls-at tax b context) (separable-genls tax b))
                 all-bs (if scoped? (delay (genls-at tax b context)) (delay (genls-global tax b)))]
             (boolean
              (or (some (fn [[x ys]]
                          (some (fn [y] (and (not= x y) (contains? bs y) (pair-vis? x y)))
                                ys))
                        seps)
                  ;; the metatype arm, driven from the members
                  (some (fn [[m ms in-a]]
                          (let [in-b (filterv #(and (contains? bs %) (member-vis? m %)) ms)]
                            (some (fn [x]
                                    (some #(and (not= x %) (not (genl-related? x %))
                                                (not (exempt? x %)))
                                          in-b))
                                  in-a)))
                        metas)
                  ;; the sibling arm
                  (some (fn [[c under-c? below-a]]
                          (let [below-b (filterv #(and (not= % c) (under-c? %)) @all-bs)]
                            (some (fn [x]
                                    (some (fn [y] (and (not= x y) (not (genl-related? x y))
                                                       (not (exempt? x y))))
                                          below-b))
                                  below-a)))
                        sibs)
                  ;; the cover arm
                  (some (fn [[ps in-a]]
                          (let [in-b (filterv #(contains? bs %) ps)]
                            (some (fn [x]
                                    (some #(and (not= x %) (not (genl-related? x %))
                                                (not (exempt? x %)))
                                          in-b))
                                  in-a)))
                        parts))))))))))

(defn disjointness-test
  "A predicate `type -> boolean` answering `(disjoint? tax a <type> context)`, with what
  depends on `a` and `context` alone read once (`separation-frame`).  `exempt?` is the
  `siblingDisjointException` read `(fn [x y])` the three mark arms consult: by default the
  exceptions `context` reads (`exemption`); `(constantly false)` reads none."
  ([tax a context] (disjointness-test tax a context (exemption tax context)))
  ([tax a context exempt?]
   (or (separation-test tax a context exempt?) (constantly false))))

(defn separating-partners
  "The types a visible declaration separates `a` from, through the four arms of
  `disjointness-test` under its guards and exemptions: `(disjoint a ?t)` is `specs` of
  this set.  `exempt?` is as for `disjointness-test`."
  ([tax a context] (separating-partners tax a context (exemption tax context)))
  ([tax a context exempt?]
   (let [{:keys [scoped? seps metas sibs parts pair-vis? member-vis?]} (separation-frame tax a context)
         ;; global, as in `separation-test`
         genl-related? (fn [x y] (or (genl?-global tax x y) (genl?-global tax y x)))]
     (persistent!
      (as-> (transient #{}) acc
        (reduce (fn [acc [x ys]]
                  (reduce (fn [acc y]
                            (if (and (not= x y) (pair-vis? x y)) (conj! acc y) acc))
                          acc ys))
                acc seps)
        (reduce (fn [acc [m ms in-a]]
                  (reduce (fn [acc y]
                            (if (and (member-vis? m y)
                                     (some #(and (not= % y) (not (genl-related? % y)) (not (exempt? % y)))
                                           in-a))
                              (conj! acc y)
                              acc))
                          acc ms))
                acc metas)
        ;; the sibling arm: every proper specialization of `c`
        (reduce (fn [acc [c _ below-a]]
                  (reduce (fn [acc y]
                            (if (and (not= y c)
                                     (some (fn [x] (and (not= x y) (not (genl-related? x y))
                                                        (not (exempt? x y))))
                                           below-a))
                              (conj! acc y)
                              acc))
                          acc (if scoped? (specs tax c context) (specs-global tax c))))
                acc sibs)
        ;; the cover arm: every other part
        (reduce (fn [acc [ps in-a]]
                  (reduce (fn [acc y]
                            (if (some #(and (not= % y) (not (genl-related? % y))
                                            (not (exempt? % y)))
                                      in-a)
                              (conj! acc y)
                              acc))
                          acc ps))
                acc parts))))))

(defn separating-keys
  "The flat-cache keys of the declarations `context` sees that separate `a` from `b`, as a
  set: each `[:disjoint #{x y}]` pair, each disjoint metatype's `[:metatype m]` mark with its
  two `[:member m _]` memberships, each `[:sib-disjoint c]` parent and each separating
  cover's `[:cover [whole parts] kind]`, over a supertype `x` of `a` and a different
  supertype `y` of `b`.  Empty when `a` and `b` are not disjoint at `context`.  `exempt?` is
  as for `disjointness-test`; `(constantly false)` names every separation stated over the
  pair."
  ([tax a b context] (separating-keys tax a b context (exemption tax context)))
  ([tax a b context exempt?]
   (let [{:keys [seps metas sibs parts pair-vis? member-vis?]} (separation-frame tax a context)]
     (if (and (empty? seps) (empty? metas) (empty? sibs) (empty? parts))
       #{}
       ;; global, as in `separation-test`
       (let [bs      (genls-at tax b context)
             sep?    (fn [x y] (and (not= x y)
                                    (not (genl?-global tax x y)) (not (genl?-global tax y x))
                                    (not (exempt? x y))))]
         (into #{}
               cat
               [(for [[x ys] seps, y ys
                      :when (and (not= x y) (contains? bs y) (pair-vis? x y))]
                  [:disjoint #{x y}])
                (for [[m ms in-a] metas
                      x in-a
                      y ms
                      :when (and (contains? bs y) (member-vis? m y) (sep? x y))
                      k [[:metatype m] [:member m x] [:member m y]]]
                  k)
                (for [[c under-c? below-a] sibs
                      :when (some (fn [x] (some #(and (not= % c) (under-c? %) (sep? x %)) bs))
                                  below-a)]
                  [:sib-disjoint c])
                (for [[ps in-a k] parts
                      :when (some (fn [x] (some #(and (contains? bs %) (sep? x %)) ps)) in-a)]
                  k)]))))))

(defn separation-routes
  "Each way the declarations separate `a` from `b` over the unscoped closures with no
  `siblingDisjointException` read, as `{:keys #{k} :links [[sub super]] :pair [x y]}`:
  `separating-keys`' entries, the separated supertypes `x` of `a` and `y` of `b`, and the
  `genl` subsumptions climbed (`a` to `x`, `b` to `y`, and for a `sibling_disjoint` parent
  `c` also `x` and `y` to `c`; a reflexive one is left out).  Empty exactly when
  `disjointness-test` reading no exemption answers false from `a`'s side.  A route through a
  mark carries `:mark? true`, which an exception can exempt (`route-exempted?`)."
  [tax a b]
  (let [{:keys [seps metas sibs parts]} (separation-frame tax a nil)
        bs     (separable-genls tax b)
        all-bs (delay (genls-global tax b))
        unrel? (fn [x y] (and (not= x y) (not (genl?-global tax x y)) (not (genl?-global tax y x))))
        route  (fn [ks x y & links]
                 {:keys ks :pair [x y] :mark? true
                  :links (into [] (remove (fn [[s t]] (= s t))) (concat [[a x] [b y]] links))})]
    (concat
     (for [[x ys] seps, y ys :when (and (not= x y) (contains? bs y))]
       (dissoc (route #{[:disjoint #{x y}]} x y) :mark?))
     (for [[m ms in-a] metas, x in-a, y ms :when (and (contains? bs y) (unrel? x y))]
       (route #{[:metatype m] [:member m x] [:member m y]} x y))
     (for [[c under-c? below-a] sibs, x below-a, y @all-bs
           :when (and (not= y c) (under-c? y) (unrel? x y))]
       (route #{[:sib-disjoint c]} x y [x c] [y c]))
     (for [[ps in-a k] parts, x in-a, y ps :when (and (contains? bs y) (unrel? x y))]
       (route #{k} x y)))))

(defn route-exempted?
  "Does a `siblingDisjointException` that `context` reads (a context or an ancestor set),
  or that the read `exempt?` (`(fn [x y])`, `believed-exemption`) names, exempt the
  separated pair of the mark route `route` (`separation-routes`, `:mark?`)?  False for a
  route through a stated `disjoint` and for a route with no `:pair`."
  ([tax route context] (route-exempted? route (exemption tax context)))
  ([{:keys [pair mark?]} exempt?]
   (boolean (and mark? pair (exempt? (first pair) (second pair))))))

(defn monotonic-route-witness
  "What a reader at `context` reads the separation route `route` (`separation-routes`)
  through when the route answers a denial (docs/taxonomy.md, \"A separation answers a
  denial\"), as `{:keys :pair :supports :edges}`, or nil: a believed supporter the reader
  sees per key (`:monotonic` for a `[:member m y]`), no exemption (`route-exempted?`), and
  a `:monotonic` path per subsumption climbed (`reach-support`).  `supporter-class` is a
  live `handle -> defeat-class` read, nil for OUT.  `exempt?` is as for
  `disjointness-test`, by default the exceptions `context` reads (`exemption`)."
  ([tax route context supporter-class]
   (monotonic-route-witness tax route context supporter-class (exemption tax context)))
  ([tax {:keys [keys links pair] :as route} context supporter-class exempt?]
   (let [mono? #(= :monotonic (supporter-class %))]
     (when-not (route-exempted? route exempt?)
       (when-let [sups (reduce (fn [acc k]
                                 (if-let [h (first (filter (if (= :member (first k)) mono? supporter-class)
                                                           (sort (visible-supporters tax k context))))]
                                   (conj acc h)
                                   (reduced nil)))
                               [] (nm/sort-by-content-key nm/print-key compare keys))]
         (when-let [edges (reduce (fn [acc [sub super]]
                                    (let [path (reach-support tax :genl sub super context
                                                              supporter-class [:monotonic])]
                                      (if (and path (every? #(mono? (first %)) path))
                                        (into acc path)
                                        (reduced nil))))
                                  [] links)]
           {:keys keys :pair pair :supports sups :edges edges}))))))

(defn separation-routes-held
  "`separation-routes` of `a` and `b` as a vector, held in the closure cache under the
  `genl` generation and the separation inputs."
  [tax a b]
  (let [t   @tax
        lru (:closure-lru t)
        k   [:separation-routes (:gen (:genl t)) (separation-inputs tax) a b]]
    (or (caches/lru-get lru k)
        (caches/lru-put! lru k (vec (separation-routes tax a b))))))

(defn pair-separated?
  "Does a declaration separate the type `a` from the type `b` over the unscoped closures,
  with no `siblingDisjointException` read?  A superset over every reader, symmetric, and
  held in the closure cache under the `genl` generation and the separation inputs."
  [tax a b]
  (let [t   @tax
        lru (:closure-lru t)
        k   [:pair-separated (:gen (:genl t)) (separation-inputs tax) a b]
        v   (caches/lru-get lru k)]
    (if (some? v)
      v
      (caches/lru-put! lru k (boolean (some-> (separation-test tax a nil (constantly false))
                                              (apply [b])))))))

(defn- unrel? [tax x y]
  (and (not= x y) (not (genl?-global tax x y)) (not (genl?-global tax y x))))

(defn diachronically-pair-separated?
  "Does a `diachronicallyDisjoint` declaration separate the type `a` from the type `b`
  over the unscoped closures: a supertype `x` of `a` and a different, unrelated supertype
  `y` of `b` named by one declaration.  A superset over every reader, symmetric.  The time
  meet is the caller's (`nat/times-meet?`)."
  [tax a b]
  (let [idx (:diachronic-index @tax)]
    (boolean
     (and (seq idx)
          (let [as (genls-global tax a) bs (genls-global tax b)]
            (some (fn [[x ys]]
                    (and (contains? as x)
                         (some #(and (contains? bs %) (unrel? tax x %)) ys)))
                  idx))))))

(defn diachronic-partners
  "The types a `diachronicallyDisjoint` declaration separates the type `a` from over the
  unscoped closures, as a set: the subtypes of each declared partner of a supertype of
  `a`, less the types `genl`-related to `a`.  A superset over every reader; the time meet
  is the caller's."
  [tax a]
  (let [idx (:diachronic-index @tax)]
    (when (seq idx)
      (let [as (genls-global tax a)]
        (into #{}
              (comp (filter (fn [[x _]] (contains? as x)))
                    (mapcat second)
                    (mapcat #(specs-global tax %))
                    (remove #(or (genl?-global tax a %) (genl?-global tax % a))))
              idx)))))

(defn diachronic-test
  "A predicate `type -> boolean` answering whether a `diachronicallyDisjoint` declaration
  `context` reads separates `a` from the type: a supertype of `a` and a different,
  unrelated supertype of the type named by one declaration the reader sees.  Nil when no
  declaration reaches `a`.  The time meet is the caller's (`nat/times-meet?`)."
  [tax a context]
  (let [idx (:diachronic-index @tax)]
    (when (seq idx)
      (let [as  (genls-at tax a context)
            vis? (delayed-entry-visibility tax context)]
        (when (seq as)
          (fn [b]
            (let [bs (genls-at tax b context)]
              (boolean
               (some (fn [[x ys]]
                       (and (contains? as x)
                            (some (fn [y]
                                    (and (contains? bs y)
                                         (unrel? tax x y)
                                         (vis? [:diachronic #{x y}])))
                                  ys)))
                     idx)))))))))

(defn diachronic-separation-routes
  "Each way a `diachronicallyDisjoint` declaration separates `a` from `b` over the
  unscoped closures, as `{:keys #{[:diachronic #{x y}]} :pair [x y] :links [[sub super]]}`:
  the declared pair, `x` a supertype of `a` and `y` a supertype of `b`, and the `genl`
  subsumptions climbed, a reflexive one left out.  Empty when no declaration reaches both.
  The time meet is the caller's (`chain/route-placements`)."
  [tax a b]
  (let [idx (:diachronic-index @tax)]
    (when (seq idx)
      (let [as (genls-global tax a) bs (genls-global tax b)]
        (into []
              (for [[x ys] idx
                    :when (contains? as x)
                    y ys
                    :when (and (contains? bs y) (unrel? tax x y))]
                {:keys  #{[:diachronic #{x y}]}
                 :pair  [x y]
                 :links (into [] (remove (fn [[s t]] (= s t))) [[a x] [b y]])}))))))

(defn separating-pairs
  "Every ordered pair `[x y]`, `x` ≠ `y`, that a visible declaration separates through
  the four arms of `disjointness-test`: `separating-partners` with neither side given, so
  `(disjoint ?x ?y)` is `specs(x) × specs(y)` over these."
  [tax context]
  (let [scoped? (scoped-context? context)
        t       @tax
        exempt? (exemption tax context)
        vis?    (if scoped? (delayed-entry-visibility tax context) (fn [_] true))]
    (concat
     (for [s (:disjoint t)
           :let  [[x y] (declared-pair s)]
           :when (and (not= x y) (vis? [:disjoint s]))
           pair  [[x y] [y x]]]
       pair)
     (for [m  (:disjoint-metatypes t)
           :when (vis? [:metatype m])
           :let  [ms (filterv #(vis? [:member m %]) (get (:metatype-members t) m))]
           x  ms
           y  ms
           :when (and (not= x y)
                      (not (genl?-global tax x y))       ; global, per disjointness-test
                      (not (genl?-global tax y x))
                      (not (exempt? x y)))]
       [x y])
     (for [c  (:sibling-disjoint t)
           :when (vis? [:sib-disjoint c])
           :let  [ss (disj (if scoped? (specs tax c context) (specs-global tax c)) c)]
           x  ss
           y  ss
           :when (and (not= x y)
                      (not (genl?-global tax x y))       ; global, per disjointness-test
                      (not (genl?-global tax y x))
                      (not (exempt? x y)))]
       [x y])
     (for [[whole ps kind] (:partitions t)
           :when (vis? [:cover [whole ps] kind])
           x  ps
           y  ps
           :when (and (not= x y)
                      (not (genl?-global tax x y))       ; global, per disjointness-test
                      (not (genl?-global tax y x))
                      (not (exempt? x y)))]
       [x y]))))

(defn disjoint?
  "Are types `a` and `b` provably disjoint: is some supertype of `a` separated from a
  different supertype of `b` by a declaration `disjointness-test` reads?  `context` scopes
  the closures and the declarations.  An ancestor set reads what some supporter states in
  the set, with no belief callback (`genls-asserted-in`).  See docs/taxonomy.md,
  \"Disjointness\"."
  ([tax a b] ((disjointness-test tax a nil) b))
  ([tax a b context] ((disjointness-test tax a context) b)))

;; ---- disjointness witnesses: what a clash's joint visibility rests on ----

(defn- requirement
  "The context choices a supporting-context set imposes on a witness, or nil when it
  imposes none: a supporter with no recorded context is seen from everywhere."
  [cs]
  (when-not (contains? cs nil) (not-empty cs)))

(defn- path-requirements
  "Lazy seq of per-path requirement vectors from `sub` up to `tgt` over `:fwd` —
  one element per path, each a vector of context-choice sets, one per constraining
  edge on that path.  Reflexive: `sub` = `tgt` yields the single empty vector.
  Cycle-guarded, so a stray cycle terminates."
  [rel sub tgt seen]
  (if (= sub tgt)
    (list [])
    (lazy-seq
     (mapcat (fn [nxt]
               (when-not (contains? seen nxt)
                 (let [req (requirement (get (:edge-ctxs rel) [sub nxt] #{}))]
                   (map (fn [tail] (if req (into [req] tail) tail))
                        (path-requirements rel nxt tgt (conj seen sub))))))
             (get (:fwd rel) sub)))))

(defn- requirement-choices
  "Lazy cartesian product over requirement sets: each yield is one concrete witness
  context set — one context chosen per constraining ingredient."
  [reqs]
  (if (empty? reqs)
    (list #{})
    (for [c     (first reqs)
          rest* (requirement-choices (rest reqs))]
      (conj rest* c))))

(defn- leg-witnesses
  "Lazy seq of witness context sets, one per choice of a path for each `[from to]` leg in
  `legs` and of a context per requirement: the path requirements accumulate onto `acc`,
  followed by `extra`.  The legs recurse instead of nesting one `for` binding each: every
  nested binding lengthens the AOT class file name, and eight of them pass the 255-byte
  limit of ext4 and APFS."
  [rel legs acc extra]
  (if-let [[[from to] & more] (seq legs)]
    (for [p (path-requirements rel from to #{})
          w (leg-witnesses rel more (into acc p) extra)]
      w)
    (requirement-choices (into acc extra))))

(defn disjointness-witnesses
  "Lazy seq of witness context sets for the provable disjointness of `a` and `b`: each is
  the supporting contexts of one complete derivation (a genl path from `a` to one separated
  type, a path from `b` to the other, and the separating declaration in any of the four
  spellings).  A reader sees the clash iff it sees every context in some witness; a
  supporter with no recorded context imposes nothing.  Lazy on every level.  Reads no
  `siblingDisjointException`: empty exactly when no reader separates the pair,
  `disjointness-test` reading no exemption."
  [tax a b]
  (let [t       @tax
        rel     (:genl t)
        cctxs   (:cache-ctxs t)
        req     (fn [k] (requirement (get cctxs k #{})))
        pairs   (:disjoint t)
        members (:metatype-members t)
        as      (genls-global tax a)
        bs      (genls-global tax b)]
    (concat
     (for [x as, y bs
           :when (and (not= x y) (contains? pairs #{x y}))
           w (leg-witnesses rel [[a x] [b y]] [] (keep req [[:disjoint #{x y}]]))]
       w)
     (for [m (:disjoint-metatypes t)
           :let  [ms (get members m #{})]
           :when (seq ms)
           x as, y bs
           :when (and (not= x y) (contains? ms x) (contains? ms y)
                      (not (genl?-global tax x y)) (not (genl?-global tax y x)))  ; genl-related overlap, never disjoint
           w (leg-witnesses rel [[a x] [b y]] [] (keep req [[:metatype m] [:member m x] [:member m y]]))]
       w)
     ;; the sibling arm also climbs from `x` and `y` to the parent `c`
     (for [c (:sibling-disjoint t)
           :let  [mreq (req [:sib-disjoint c])]
           x as, y bs
           :when (and (not= x y) (not= x c) (not= y c)
                      (genl?-global tax x c) (genl?-global tax y c)
                      (not (genl?-global tax x y)) (not (genl?-global tax y x)))
           w (leg-witnesses rel [[a x] [b y] [x c] [y c]] [] (when mreq [mreq]))]
       w)
     ;; the cover arm; `ps` is the vector `cover-key` sorted
     (for [[whole ps kind] (:partitions t)
           :let  [creq (req [:cover [whole ps] kind])
                  psx  (set ps)]
           x as, y bs
           :when (and (not= x y) (contains? psx x) (contains? psx y)
                      (not (genl?-global tax x y)) (not (genl?-global tax y x)))
           w (leg-witnesses rel [[a x] [b y]] [] (when creq [creq]))]
       w))))

;; ---- predicate properties -----------------------------------------------

(defn mark-compound-rewrite
  "Record one compound rewrite binding's support; no equality class is merged."
  [tax target handle ctx]
  (add-supported tax [:compound-rewrite target] handle ctx))

(defn unmark-compound-rewrite!
  "Remove this binding's supporter, retaining a target with other supporters."
  [tax target handle]
  (del-supported! tax [:compound-rewrite target] handle))

(defn compound-rewrites?
  "Does any context hold an active compound rewrite binding?  The answer is global and
  says nothing of what a reader sees."
  [tax]
  (boolean (seq (:compound-targets @tax))))

(defn mark-prop
  ([tax kind pred handle] (mark-prop tax kind pred handle nil))
  ([tax kind pred handle ctx] (add-supported tax [:prop kind pred] handle ctx)))
(defn unmark-prop! [tax kind pred handle] (del-supported! tax [:prop kind pred] handle))
(def ^:private keyed-kinds
  "The property kinds that sort a sentex's arguments at the entry point — `symmetric` and
  `commutative` — and so are read from every context (`has-prop?`)."
  #{:symmetric :commutative})

(defn- keyed-entry-believed?
  "Does `context` believe a supporter of flat-cache entry `k`, each supporter read as
  visible from every context?  See docs/canonicalization.md, \"A mark a reader does not
  believe\"."
  [tax k context]
  (let [t @tax]
    (or (not (supporter-filter-active? t))
        (let [vis? (visible-fn t)]
          (boolean (some #(vis? % context) (keys (supporters-of t k))))))))

(defn has-prop?
  "Does `pred` carry property `kind` — anywhere, or (with `context`) declared from
  a context the reader can see?  `:symmetric` and `:commutative` are read from every
  context: with a context they answer whether it believes a statement
  (`keyed-entry-believed?`; docs/contexts.md, \"Where a relation property is read from\")."
  ([tax kind pred] (contains? (get (:props @tax) kind) pred))
  ([tax kind pred context]
   (let [t @tax]
     (and (contains? (get (:props t) kind) pred)
          (or (not (or (scoped-context? context) (own-reading? context)))
              (if (and (contains? keyed-kinds kind) (not (own-reading? context)))
                (keyed-entry-believed? tax [:prop kind pred] context)
                (cache-entry-visible? tax [:prop kind pred] context)))))))

(def ^:private no-props
  "The one empty set `props` answers.  `checks/stratification-graph-current?` compares a
  mark set by identity, and cloverage's rewrite of a literal `#{}` builds a new set at each
  evaluation."
  #{})

(defn props "The set of predicates carrying property `kind`." [tax kind] (get (:props @tax) kind no-props))

(defn mention-marks
  "The two kinds of head that make a position a mention (a term named as syntax), as
  `{:quoting #{…} :modal #{…}}`, read once per walk.  `:quoting` is `sx/quoting-functors`
  (`Quote`, `Quasiquote`); `:modal` is the `modal_predicate` marks, read globally.  See
  docs/taxonomy.md, \"Predicate metadata reads\"."
  [tax]
  {:quoting sx/quoting-functors :modal (props tax :modal)})

(defn props-over
  "`p` and every super-predicate of it carrying property `kind`, anywhere or (with
  `context`) declared from a context the reader can see, walking only the `genl` edges
  visible from it; empty when none does.  See docs/taxonomy.md, \"Predicate metadata
  reads\"."
  ([tax kind p] (props-over tax kind p nil))
  ([tax kind p context]
   (let [marked (get-in @tax [:props kind])]
     (if (empty? marked)
       #{}
       (into #{}
             (comp (filter marked) (filter #(has-prop? tax kind % context)))
             (if (some? context) (genls tax p context) (genls-global tax p)))))))

(defn props-over-among
  "`props-over` with no context, read off the `kind` `:props` set's cut of `p`'s global
  closure (`genls-global-among`).  `memo` is a volatile map the caller keeps for one
  `:props` value over one still taxonomy."
  [tax kind p memo]
  (let [marked (get-in @tax [:props kind])]
    (if (empty? marked)
      #{}
      (into #{} (filter #(has-prop? tax kind % nil)) (genls-global-among tax p marked memo)))))

(def closure-relations
  "The two relations whose transitive closure the engine caches and answers itself,
  `genl` and `genlCx`: the `:edge` storage kind's terms (docs/predicates.md)."
  (set (keys (pr/by-storage :edge))))

(def arg-declaration-props
  "Per argument-constraint kind, the `:props` set its subject is marked under:
  `(arg parentOf 1 person)` marks `parentOf` as declaring `arg`.  The set is global.  See
  docs/predicates.md and docs/taxonomy.md, \"Predicate metadata reads\"."
  (into (sorted-map)
        (map (juxt identity pr/prop-kind))
        (pr/family :argument-constraint)))

(def functional-family-marks
  "The spellings of the functional mark, each with its written shape: `:mark` for
  `(functional P)`, `:mark-in-arg` for `(functionalInArg P n)`.  The marked predicate is
  argument 1 of either (docs/predicates.md)."
  (pr/by-family :functional))

(defn- cache-supporters [tax k] (into #{} (keys (supporters-of @tax k))))
(defn prop-supporters
  "The handles of the sentexes declaring property `kind` of `pred`, as a set, defeated
  members included, so a justification resting on them revives with its supporter."
  [tax kind pred] (cache-supporters tax [:prop kind pred]))

(defn prop-supporter-contexts
  "`prop-supporters` with the context each was stated in, as `{handle context}`."
  [tax kind pred] (supporters-of @tax [:prop kind pred]))

(defn add-extent
  "Record that the context `k` is named by the application `e`, whose literal times the
  `:extents` index holds."
  [tax k e handle ctx]
  (add-supported tax [:extent k e] handle ctx))
(defn del-extent! [tax k e handle] (del-supported! tax [:extent k e] handle))

(defn contexts-around
  "The contexts whose expression is `e` with another literal time at `pos`, one that
  contains `e`'s, those at the same bounds among them; nil when `e` holds no literal time
  there.  No declaration is read: whether containment orders them is the caller's."
  [tax e pos]
  (te/containing (get-in @tax [:extents (extent-key e pos)]) (nth e pos)))

(defn contexts-within
  "`contexts-around`, for the times that lie in `e`'s."
  [tax e pos]
  (te/contained (get-in @tax [:extents (extent-key e pos)]) (nth e pos)))

(defn add-slice-order
  "Record that the contexts named by applications of `f` are ordered by `r` over their
  times at argument position `pos`: a `contextArgSubrelation` declaration."
  [tax f pos r handle ctx]
  (add-supported tax [:slice-order f [pos r]] handle ctx))
(defn del-slice-order! [tax f pos r handle] (del-supported! tax [:slice-order f [pos r]] handle))

(defn settle-slices!
  "Bring what places slices in step with settled belief, logging each slice whose steps
  move (`note-slices`); answers whether one did.  `:slice-orders` is the declarations
  (`:slice-decls`) with a supporter `in-force?` holds of.  A placed `defeat` takes one from
  every reader with no label moving, and an `except` is each reader's own (`relation-scope`).
  `:slice-apart` is what the delay `apart` holds, the pairs ordered both ways, each a set;
  it is forced only while a slice or a pair stands.  `:slice-loops` is read again when an
  order or a pair moves, and while any loop stands."
  [tax in-force? apart]
  (let [t     @tax
        apart (when (or (seq (:slices t)) (seq (:slice-apart t))) (force apart))]
    (when (or (seq (:slice-decls t)) (seq (:slice-loops t)) (seq apart) (seq (:slice-apart t)))
      (let [stands? (fn [f d] (some in-force? (keys (supporters-of t [:slice-order f d]))))
            orders  (into {}
                          (keep (fn [[f ds]]
                                  (when-let [ds (not-empty (into #{} (filter #(stands? f %)) ds))]
                                    [f ds])))
                          (:slice-decls t))
            pairs   (reduce (fn [m [a b]] (-> m (update a (fnil conj #{}) b) (update b (fnil conj #{}) a)))
                            {} (map vec apart))
            old     (:slice-apart t)
            t1      (if (= pairs old)
                      t
                      (relooped (note-slices t (assoc t :slice-apart pairs)
                                             (filter #(and (contains? (:slices t) %) (not= (get pairs %) (get old %)))
                                                     (distinct (concat (keys pairs) (keys old)))))))
            t2      (reduce (fn [t f] (order-slices t f (get orders f))) t1
                            (distinct (concat (keys orders) (keys (:slice-orders t)))))
            t2      (if (or (:slice-loops-owed? t2) (seq (:slice-loops t2))) (relooped t2) t2)
            moved?  (not= (map t2 [:slice-orders :slice-loops :slice-apart]) (map t [:slice-orders :slice-loops :slice-apart]))]
        (when-not (identical? t t2) (reset! tax t2))
        moved?))))

(defn slice-moves?
  "Is a slice logged whose steps moved since the last `take-slice-moves!`?"
  [tax]
  (boolean (seq (:slice-moved @tax))))

(defn- step-moves
  "The steps that differ between two taxonomy states `was` and `t` at the slices `ks`, as
  `{:edges #{[a b]} :step? pred :off #{[a b]}}`.  `:edges` holds, of the steps each slice
  gained or lost, up and down, the ones no other of them leads to (`slice-covers`).
  `:step?` answers whether `[a b]` is a step of `t` that `was` had not.  `:off` holds every
  step lost though what it rested on stands: one a loop or an order back turned off.
  `:before`, when no step went, gives a slice's `covering-steps` before the move, and
  `:arrived` is the one slice of `ks` when it is new and no edge touches it."
  [was t ks]
  (let [memo  (volatile! {})
        gone? (volatile! false)
        block (delay (blocked-index was))
        moved (fn [k dir-key]
                (let [now (slices-of t dir-key k)
                      old (slices-of was dir-key k)
                      out (fn [st ks] (when (seq ks) (slice-covers st dir-key k ks)))]
                  (when-not (set/subset? old now) (vreset! gone? true))
                  (for [k2 (concat (out t (into #{} (remove old) now)) (out was (into #{} (remove now) old)))]
                    (if (= :fwd dir-key) [k k2] [k2 k]))))
        edges (into #{} (comp (mapcat (fn [k] (concat (moved k :fwd) (moved k :rev))))
                              (remove (fn [[a b]] (contains? (get (:slice-held t) a) b))))
                    ks)]
    (cond-> {:edges edges
             :off   (into #{} (for [a ks
                                    :when (or (contains? (:slice-loops t) a) (contains? (:slice-apart t) a))
                                    b (slices-of was :fwd a)
                                    :when (and (time-in? t a b)
                                               (not (step-on? t a b))
                                               (not (contains? (get (:slice-held t) a) b)))]
                                [a b]))
             :step? (fn [a b] (and (step-pair? t a b) (not (step-pair? was a b))))}
      (and (not @gone?) (= 1 (count ks))
           (let [k (first ks) rel (:genlCx t)]
             (not (or (contains? (:slices was) k) (seq (get (:fwd rel) k)) (seq (get (:rev rel) k))))))
      (assoc :arrived (first ks))

      (not @gone?)
      (assoc :before (fn [dir-key n]
                       (if (contains? (:slices was) n)
                         (or (get @memo [dir-key n])
                             (let [v (covering-steps was @block dir-key n)] (vswap! memo assoc [dir-key n] v) v))
                         #{}))))))

(defn take-slice-moves!
  "`step-moves` since the last call, or nil when no slice is logged, the log emptied."
  [tax]
  (when (slice-moves? tax)
    (let [t @tax]
      (swap! tax assoc :slice-moved #{} :slice-was nil)
      (step-moves (:slice-was t) t (:slice-moved t)))))

(defn supported-steps
  "The steps between slices that rest on a handle `h`, as `step-moves` gives a set of steps:
  `:edges` the covering ones, `:step?` whether a step is one.  `h` is a slice's `natFormula`
  map or a `contextArgSubrelation` declaration, and the answer is nil when it is neither."
  [tax h]
  (let [t  @tax
        ks (keys-of t h)
        ss (into #{} (keep (fn [[kind k e]] (when (and (= :extent kind) (contains? (get (:slices t) k) e)) k))) ks)
        fs (into #{} (keep (fn [[kind f d]] (when (and (= :slice-order kind) (contains? (get (:slice-orders t) f) d)) f))) ks)]
    (when (or (seq ss) (seq fs))
      (let [all  (into ss (mapcat #(slices-named-by t %)) fs)
            in?  (if (seq fs)
                   (fn [a b] (and (contains? all a) (contains? all b)))
                   (fn [a b] (or (contains? ss a) (contains? ss b))))]
        {:edges (into #{} (mapcat (fn [k]
                                    (concat (map #(vector k %) (slice-covers t :fwd k (slice-steps t :fwd k)))
                                            (when (contains? ss k)
                                              (map #(vector % k) (slice-covers t :rev k (slice-steps t :rev k)))))))
                      all)
         :step? (fn [a b] (and (in? a b) (step-pair? t a b)))}))))

(defn step?
  "Is the containment of the slice `a` in the slice `b` a step the context reads cross?"
  [tax a b]
  (step-pair? @tax a b))

(defn edge-held?
  "Is a `genlCx` edge from the slice `a` to the slice `b` stored, believed or not
  (`:slice-held`)?"
  [tax a b]
  (contains? (get (:slice-held @tax) a) b))

(defn step-supporters
  "`[maps-of-a maps-of-b declarations]`, a set of handles each: every stored supporter a
  step from the slice `a` up to the slice `b` can rest on (`slice-step-supporters`)."
  [tax a b]
  (let [t    @tax
        maps (fn [k] (into #{} (mapcat #(keys (supporters-of t [:extent k %]))) (get (:slices t) k)))
        fs   (into #{} (map first) (get (:slices t) a))]
    [(maps a) (maps b)
     (into #{} (for [f fs, d (get (:slice-decls t) f), h (keys (supporters-of t [:slice-order f d]))] h))]))

(defn contained?
  "Does a declared order place the slice `a` in the slice `b` by the literal times of their
  expressions alone (`containments`), whether or not that is a step?  Every declaration the
  network believes counts, one an `except` hides too."
  [tax a b]
  (let [t @tax] (time-in? (assoc t :slice-orders (:slice-decls t)) a b)))

(defn steps-off?
  "Are the steps between the slices `a` and `b` off for a reason other than a stored edge:
  one loop holds both (`:slice-loops`), or the two are ordered both ways (`:slice-apart`)?"
  [tax a b]
  (not (step-on? (dissoc @tax :slice-held) a b)))

(defn slices
  "Every context a believed `natFormula` map names, the keys of the index of literal times'
  `:slices`."
  [tax]
  (keys (:slices @tax)))

(defn slices-around
  "The contexts whose literal time contains that of the context `k` under a declared order,
  the two naming expressions alike everywhere else.  Read from the index, no edge."
  [tax k]
  (slices-of @tax :fwd k))

(defn slices-within
  "`slices-around`, for the contexts whose time lies in `k`'s."
  [tax k]
  (slices-of @tax :rev k))

(defn add-inverse
  ([tax p q handle] (add-inverse tax p q handle nil))
  ([tax p q handle ctx] (add-supported tax (inverse-key p q) handle ctx)))
(defn del-inverse! [tax p q handle] (del-supported! tax (inverse-key p q) handle))
(defn add-negates
  ([tax p q handle] (add-negates tax p q handle nil))
  ([tax p q handle ctx] (add-supported tax (negates-key p q) handle ctx)))
(defn del-negates! [tax p q handle] (del-supported! tax (negates-key p q) handle))
(def exact-arity-classes
  "What each exact-arity class membership says the arity is: `sx/exact-arity-classes`,
  read here by the quality and integrity passes."
  sx/exact-arity-classes)

(defn add-functional-in-arg
  ([tax pred n handle] (add-functional-in-arg tax pred n handle nil))
  ([tax pred n handle ctx] (add-supported tax [:functional-in-arg pred n] handle ctx)))
(defn del-functional-in-arg! [tax pred n handle]
  (del-supported! tax [:functional-in-arg pred n] handle))

(defn functional-in-arg-supporters
  "`prop-supporters` for the declarations of `(functionalInArg pred n)`: those naming
  position `n`, not every `functionalInArg` declaration of `pred`."
  [tax pred n] (cache-supporters tax [:functional-in-arg pred n]))

(defn functional-in-arg-over
  "`[pred n]` pairs: `p` and every super-predicate of it carrying a
  `(functionalInArg pred n)` declaration, anywhere or (with `context`) declared from a
  context the reader can see; empty when none does.  See docs/taxonomy.md, \"Predicate
  metadata reads\"."
  ([tax p] (functional-in-arg-over tax p nil))
  ([tax p context]
   (let [table (get @tax :functional-in-arg {})]
     (if (empty? table)
       #{}
       (let [vis? (when (scoped-context? context) (delayed-entry-visibility tax context))]
         (into #{}
               (comp (filter table)
                     (mapcat (fn [q]
                               (for [n     (get table q)
                                     :when (or (not vis?) (vis? [:functional-in-arg q n]))]
                                 [q n]))))
               (if (some? context) (genls tax p context) (genls-global tax p))))))))

(defn functional-in-arg-predicates
  "Every predicate carrying any `functionalInArg` mark, at any position, as a set: one map
  read, no closure walk."
  [tax] (set (keys (get @tax :functional-in-arg {}))))

(defn add-commuting
  "Install a commutativity group on `pred`.  `group` is `[:rest f]` or `[:args [p1 p2 …]]`
  — the two written spellings reduced to the one descriptor `commuting-components` reads."
  ([tax pred group handle] (add-commuting tax pred group handle nil))
  ([tax pred group handle ctx] (add-supported tax [:commuting pred group] handle ctx)))

(defn del-commuting! [tax pred group handle] (del-supported! tax [:commuting pred group] handle))

(defn commuting-supporters
  "The handles of the sentexes installing commuting `group` on `pred`, as a set, defeated
  members included — `prop-supporters` for the `:commuting` table."
  [tax pred group] (cache-supporters tax [:commuting pred group]))

(defn commuting-groups
  "The commutativity group descriptors declared of `pred` itself, as a set, read off the
  exact functor and globally (docs/taxonomy.md, \"Predicate metadata reads\")."
  [tax pred] (get (:commuting @tax) pred #{}))

(defn add-meet
  "Install `(meetFunctionOf f order)`: `f` is the meet of `order`."
  ([tax f order handle] (add-meet tax f order handle nil))
  ([tax f order handle ctx] (add-supported tax [:meet f order] handle ctx)))

(defn del-meet! [tax f order handle] (del-supported! tax [:meet f order] handle))

(defn meet-orders
  "The orders `f` is declared the meet of, as a set, read off the exact functor and
  globally, as `commuting-groups` is."
  [tax f] (get (:meet @tax) f #{}))

(defn meet-functions
  "The functions some `(meetFunctionOf f order)` declares a meet, as a map of each to its
  orders; empty on a KB declaring none."
  [tax] (:meet @tax))

(defn meet-supporters
  "The handles of the sentexes stating `(meetFunctionOf f order)`, defeated members
  included."
  [tax f order] (cache-supporters tax [:meet f order]))

(defn add-distinct
  "Install `(distinctInArgAndRest f n)`: `f`'s arguments from position `n` on are distinct."
  ([tax f n handle] (add-distinct tax f n handle nil))
  ([tax f n handle ctx] (add-supported tax [:distinct f n] handle ctx)))

(defn del-distinct! [tax f n handle] (del-supported! tax [:distinct f n] handle))

(defn distinct-positions
  "The positions `f` is declared distinct from, as a set, read off the exact functor and
  globally, as `commuting-groups` is."
  [tax f] (get (:distinct @tax) f #{}))

(defn distinct-supporters
  "The handles of the sentexes stating `(distinctInArgAndRest f n)`, defeated members
  included."
  [tax f n] (cache-supporters tax [:distinct f n]))

(defn commuting-predicates-among
  "The members of `specs` carrying any commutativity group, as a set, or nil when none do."
  [tax specs]
  (let [table (get @tax :commuting {})]
    (when (seq table)
      (not-empty (into #{} (comp (map key) (filter #(contains? specs %))) table)))))

(defn commuting-declared?
  "Does any predicate carry a commutativity group?"
  [tax]
  (boolean (seq (get @tax :commuting))))

(defn functional-family-declared?
  "Does the taxonomy carry a functional-family mark of either spelling, anywhere?"
  [tax]
  (boolean (or (seq (props tax :functional))
               (seq (functional-in-arg-predicates tax)))))

(defn inverses-of
  "Every predicate declared inverse to `p`, as a set: anywhere, or (with `context`) the
  ones declared from a context the reader can see.  Empty when none is."
  ([tax p] (get-in @tax [:inverse p] #{}))
  ([tax p context]
   (let [qs (get-in @tax [:inverse p] #{})]
     ;; the empty case first: a transitive walk asks this per node
     (if (or (empty? qs) (not (or (scoped-context? context) (own-reading? context))))
       qs
       (let [vis? (entry-visibility tax context)]
         (into #{} (filter #(vis? (inverse-key p %))) qs))))))

(defn inverse-of
  "The declared inverse of `p`, or nil: anywhere, or (with `context`) declared from a
  context the reader can see.  The lexicographically smallest of several, so the answer
  does not depend on arrival order.  `inverses-of` answers all of them."
  ([tax p] (first (sort (inverses-of tax p))))
  ([tax p context] (first (sort (inverses-of tax p context)))))

(defn inverses-under
  "Every predicate declared inverse to `p` or to a sub-predicate of `p`, as a set:
  anywhere, or (with `context`) declared from a context the reader can see, walking only
  the `genl` edges visible from it.  One map read when the `:inverse` map is empty."
  ([tax p] (inverses-under tax p nil))
  ([tax p context]
   (if (empty? (get @tax :inverse))
     #{}
     (let [ps  (if (some? context) (specs tax p context) (specs-global tax p))
           inv (if (some? context) #(inverses-of tax % context) #(inverses-of tax %))]
       (into #{} (mapcat inv) ps)))))

;; ---- negates: two relations that never hold of the same arguments --------

(defn negates?
  "Does the taxonomy hold a `negates` declaration?  One map read."
  [tax]
  (boolean (seq (:negates @tax))))

(defn negating-predicates
  "Every predicate a `negates` declaration names."
  [tax]
  (set (keys (:negates @tax))))

(defn negates-of
  "Every predicate declared to negate `p`, as a set: anywhere, or (with `context`)
  declared from a context the reader can see."
  ([tax p] (get-in @tax [:negates p] #{}))
  ([tax p context]
   (let [qs (get-in @tax [:negates p] #{})]
     (if (or (empty? qs) (not (scoped-context? context)))
       qs
       (let [vis? (entry-visibility tax context)]
         (into #{} (filter #(vis? (negates-key p %))) qs))))))

(defn negates-over
  "`[P R]` for each predicate `P` at or above `q` and each `R` declared to negate `P`:
  over the unscoped closure, or (with `context`) the edges and declarations the reader
  sees."
  ([tax q] (negates-over tax q nil))
  ([tax q context]
   (let [table (:negates @tax)]
     (if (empty? table)
       #{}
       (into #{}
             (comp (filter table)
                   (mapcat (fn [p] (map #(vector p %) (if (some? context)
                                                        (negates-of tax p context)
                                                        (negates-of tax p))))))
             (if (some? context) (genls tax q context) (genls-global tax q)))))))

;; ---- genlInverse: binary genl with the arguments swapped ----------------
;; See docs/inference.md, "`genlInverse`: the fan with the arguments swapped".

(defn genl-inverse-key
  "The flat-cache key a `(genlInverse p q)` declaration installs."
  [p q]
  [:genl-inverse p q])

(defn add-genl-inverse
  ([tax p q handle] (add-genl-inverse tax p q handle nil))
  ([tax p q handle ctx] (add-supported tax (genl-inverse-key p q) handle ctx)))
(defn del-genl-inverse! [tax p q handle] (del-supported! tax (genl-inverse-key p q) handle))

(defn swap-free?
  "True when no swap edge is installed, neither a `genlInverse` edge nor an `inverse`
  declaration: two map reads.  The signed closure is the plain `genl` closure then."
  [tax]
  (let [t @tax]
    (and (empty? (get t :genl-inverse-up)) (empty? (get t :inverse)))))

(defn- genl-inverse-neighbours
  "The predicates one `genlInverse` edge away from `p`, through the edges visible from
  `context` (every edge, for an unscoped one): `dir` `:down` the specs `x` of a
  `(genlInverse x p)`, `:up` the generals `y` of a `(genlInverse p y)`."
  [tax dir p context]
  (let [xs (get-in @tax [(if (= dir :down) :genl-inverse-down :genl-inverse-up) p] #{})]
    (if (or (empty? xs) (not (scoped-context? context)))
      xs
      (into #{} (filter #(cache-entry-visible?
                          tax (if (= dir :down) (genl-inverse-key % p) (genl-inverse-key p %))
                          context))
            xs))))

(defn direct-genl-inverses
  "The generals `y` of each `(genlInverse p y)` visible from `context`, as a set: the
  predicates one `genlInverse` edge above `p`, an `inverse` declaration not among them."
  [tax p context]
  (genl-inverse-neighbours tax :up p context))

(defn- swap-hop
  "The predicates one swap edge away from `p`, through the edges visible from `context`
  (every edge, for an unscoped one).  `dir` `:down` reads the specs `x` of a `(genlInverse
  x p)` and `:up` the generals `y` of a `(genlInverse p y)`.  Either reads every `inverse`
  partner of `p` (`inverses-of`)."
  [tax dir p context]
  (let [xs (get-in @tax [(if (= dir :down) :genl-inverse-down :genl-inverse-up) p] #{})
        xs (if (or (empty? xs) (not (scoped-context? context)))
             xs
             (let [vis? (entry-visibility tax context)]
               (into #{} (filter #(vis? (if (= dir :down)
                                          (genl-inverse-key % p)
                                          (genl-inverse-key p %))))
                     xs)))
        qs (inverses-of tax p context)]
    (if (empty? qs) xs (into xs qs))))

(defn- visible-flat-supporters
  "The supporters of flat-cache key `k` a reader at `context` can use, as `[handle ctx]`
  pairs — every stored one for an unscoped read, else those `cache-entry-visible?` would
  admit."
  [tax t k context]
  (let [sup (supporters-of t k)]
    (cond
      (not (scoped-context? context)) (vec sup)
      (supporter-filter-active? t)
      (let [scope (supporter-scope tax t context)]
        (filterv (fn [[h c]] (scope-admits-supporter? scope h c)) sup))
      :else
      (let [up (closure-of tax :genlCx :fwd context)]
        (filterv (fn [[_ c]] (or (nil? c) (contains? up c))) sup)))))

(defn- swap-edge-supporters
  "The `[handle ctx]` supporters of the swap edge `p → q` a reader at `context` uses: the
  `(genlInverse p q)` declaration's and the `inverse` declaration's between `p` and `q`
  (`visible-flat-supporters`), without the ones the reading in force reads OUT
  (`drop-out-supporters`).  A flat-cache key records no believed context set, so outside
  an exception filter no other read drops an OUT supporter."
  [tax p q context]
  (let [t @tax]
    (drop-out-supporters t nil
                         (into (visible-flat-supporters tax t (genl-inverse-key p q) context)
                               (visible-flat-supporters tax t (inverse-key p q) context))
                         (constantly true))))

(defn- signed-walk
  "`[straight swapped]` from `p` over `[predicate parity]` states: `close` takes a
  predicate's `genl` closure, and `hop` the predicates one swap edge from a member of it,
  reached with the parity flipped."
  [p close hop]
  (loop [todo [[p false]] seen #{[p false]} straight #{} swapped #{}]
    (if-let [[n odd] (peek todo)]
      (let [cl  (close n)
            nxt (into [] (comp (mapcat hop)
                               (distinct)
                               (map (fn [x] [x (not odd)]))
                               (remove seen))
                      cl)]
        (recur (into (pop todo) nxt)
               (into seen nxt)
               (if odd straight (into straight cl))
               (if odd (into swapped cl) swapped)))
      [straight swapped])))

(defn clock-held
  "`(read)`, held in the closure memo's `slot` under `k` for one stretch of the change
  clock: a new clock value drops the slot's entries of the old one.  Read afresh when the
  taxonomy holds no memo.  The key carries the reading (`*network-belief*`, `*search*`),
  and a value that read a route question still open is not held (`caches/held-if-settled`).
  A reader above this namespace holds a value under a slot of its own (`res/arg-constraints`)."
  [tax slot k read]
  (if-let [memo (:closure-memo @tax)]
    (let [clock (observe/change-clock (:clock @tax))
          k     [k *network-belief* *search*]
          held  (get @memo slot)]
      (if-let [e (when (= clock (:read-under held)) (find (:closures held) k))]
        (val e)
        (caches/held-if-settled
         read
         (fn [v]
           (swap! memo update slot
                  (fn [h] (if (= clock (:read-under h))
                            (assoc-in h [:closures k] v)
                            {:read-under clock :closures {k v}})))
           v))))
    (read)))

(defn signed-closure
  "`[straight swapped]`: the predicates `p`'s matching fan reaches through the `genl` and
  swap edges visible from `context`, `dir` `:down` the specs or `:up` the generals.
  `straight` holds those reached over an even number of swap edges, read with arguments as
  written; `swapped` those over an odd number, read with arguments 1 and 2 exchanged.
  With no swap edge installed (`swap-free?`) this is `[(specs tax p context) #{}]` (or
  `genls`).  Otherwise a walk over `[predicate parity]` states, memoized in the closure
  memo for one stretch of the change clock and one reading (`clock-held`)."
  [tax dir p context]
  (let [close (if (= dir :down) #(specs tax % context) #(genls tax % context))]
    (if (swap-free? tax)
      [(close p) #{}]
      (clock-held tax ::signed [dir p context]
                  #(signed-walk p close (fn [s] (swap-hop tax dir s context)))))))

(defn- monotonic-genls
  "The supertypes of `p`, incl `p`, through the `genl` edges visible from `context` whose
  strongest visible supporter `supporter-class` reads `:monotonic` (`edge-class`)."
  [tax p context supporter-class]
  (let [t     @tax
        scope (relation-scope tax :genl context)
        adj   (if (nil? scope) #(get-in t [:genl :fwd %]) #(visible-neighbours t :genl :fwd scope %))]
    (loop [todo [p] seen #{p}]
      (if-let [n (peek todo)]
        (let [nxt (into [] (comp (remove seen)
                                 (distinct)
                                 (filter #(= :monotonic (edge-class t :genl [n %] scope supporter-class))))
                        (adj n))]
          (recur (into (pop todo) nxt) (into seen nxt)))
        seen))))

(defn genls-global-reaching-fn
  "`(fn [t])` → the types of `genls-global` of `t` that are `q` or reach it up `genl` edges
  whose strongest supporter `supporter-class` reads `:monotonic` (`edge-class`, unscoped).
  A caller asks it of many types over one still taxonomy and belief.  The fn holds each
  type's answer and the answers by component (`genls-global-union`), so it builds no
  type's closure and walks an ancestor two types share once.  A type whose parents are
  answered reads the class of its edges to those that are `q` or reach it, and no other."
  [tax q supporter-class]
  (let [reach    (volatile! {q true})
        memo     (volatile! {})
        mono?    (fn [t n p] (= :monotonic (edge-class t :genl [n p] nil supporter-class)))
        walk     (fn [t x]
                   (loop [seen #{x} todo [x]]
                     (if-let [n (peek todo)]
                       (let [known @reach
                             ups   (filterv #(and (not (false? (known %))) (mono? t n %))
                                            (get-in t [:genl :fwd n]))]
                         (when-not (some #(true? (known %)) ups)
                           (let [nxt (remove seen ups)]
                             (recur (into seen nxt) (into (pop todo) nxt)))))
                       seen)))
        reaches? (fn [x]
                   (let [known @reach
                         r     (get known x)]
                     (if (some? r)
                       r
                       (let [t      @tax
                             ps     (get-in t [:genl :fwd x])
                             missed (if (every? #(contains? known %) ps)
                                      (when-not (some #(and (known %) (mono? t x %)) ps) #{x})
                                      (walk t x))]
                         (vswap! reach into (if missed (map #(vector % false) missed) [[x true]]))
                         (nil? missed)))))]
    (fn [t] (genls-global-union tax t (filter reaches?) memo))))

(defn contrapositive-closure
  "`[straight swapped]`: `signed-closure` `:up` of `p` from `context`, over only the
  `genl` and swap edges a reader holds at `:monotonic`: the predicates a negated
  pattern on `p` fans over.  A `genl` edge's class is its strongest visible supporter's
  (`edge-class`); a swap hop needs one visible supporter that `supporter-class`
  reads `:monotonic` (`handle -> class`, nil for OUT; `res/holding-class`).  A `p` with no
  supertype answers `signed-closure`'s set.  See docs/inference.md, \"Under a negation the fan
  reverses\"."
  [tax p context supporter-class]
  (let [full (signed-closure tax :up p context)]
    (if (and (nil? (next (first full))) (empty? (second full)))
      full
      (clock-held tax ::contrapositive [p context]
                  #(signed-walk p
                                (fn [n] (monotonic-genls tax n context supporter-class))
                                (fn [s]
                                  (filter (fn [y]
                                            (some (fn [[h]] (= :monotonic (supporter-class h)))
                                                  (swap-edge-supporters tax s y context)))
                                          (swap-hop tax :up s context))))))))

(defn inverses-over
  "The partners a denial of `p` reads: each `Q` an `(inverse P' Q)` declares for a `P'`
  at or above `p`.  With `context` and `supporter-class` (`contrapositive-closure`'s),
  `P'` ranges over the straight half of `contrapositive-closure` and the declaration needs
  a visible supporter `supporter-class` reads `:monotonic`.  Without them, the unscoped
  superset over every `genl` edge and declaration, for a trigger."
  ([tax p]
   (if (empty? (get @tax :inverse))
     #{}
     (into #{} (mapcat #(inverses-of tax %)) (genls-global tax p))))
  ([tax p context supporter-class]
   (if (empty? (get @tax :inverse))
     #{}
     (into #{}
           (mapcat (fn [t]
                     (filter (fn [q] (some #(= :monotonic (supporter-class %))
                                           (visible-supporters tax (inverse-key t q) context)))
                             (inverses-of tax t))))
           (first (contrapositive-closure tax p context supporter-class))))))

(defn- swap-witness
  "A `[handle ctx]` supporter for the swap edge `p → q` a reader at `context` sees: the
  strongest class's most general, as `strongest-edge-supporter` picks for a `genl` edge;
  nil when none is visible."
  [tax p q context supporter-class]
  (let [cands (swap-edge-supporters tax p q context)]
    (when (seq cands)
      (most-general-of tax (if supporter-class (at-top-class cands supporter-class) cands)))))

(defn signed-reach-support
  "A witness for `sub` reaching `super` through the signed closure with parity `swapped?`
  — the `[handle ctx]` supporters of one path's `genl` and swap edges, as
  `reach-support` names a `genl` path's — or nil when `context` sees no such path.

  A pair the `genl` closure relates with `swapped?` false is `reach-support`'s answer
  unchanged.  Otherwise the path is the one with the fewest swap edges, found
  breadth-first over `[predicate parity]` states in name order, each `genl` stretch of it
  witnessed by `reach-support` (widest-bottleneck under `supporter-class`, as there)."
  [tax sub super swapped? context supporter-class]
  (if (and (not swapped?) (contains? (genls tax sub context) super))
    (reach-support tax :genl sub super context supporter-class)
    (when-not (swap-free? tax)
      (let [sorted #(nm/sort-by-content-key nm/print-key compare %)
            start  [sub false]
            goal?  (fn [[n odd]] (and (= odd (boolean swapped?))
                                      (contains? (genls tax n context) super)))
            {:keys [found tree]}
            (graph/bfs-tree [[start nil]]
                            (fn [[n odd :as st] _]
                              (for [x (sorted (genls tax n context))
                                    y (sorted (swap-hop tax :up x context))]
                                [[y (not odd)] [st x y]]))
                            goal?)
            ;; walk the parents back: each hop is [from-node x y], the `genl`
            ;; stretch from-node →* x then the swap edge x → y
            path   (when found
                     (loop [s found acc ()]
                       (if-let [[prev x y] (get tree s)]
                         (recur prev (cons [(first prev) x y] acc))
                         [acc (first found)])))]
        (when-let [[hops last-node] path]
          (reduce (fn [acc seg]
                    (if (nil? seg) (reduced nil) (into acc seg)))
                  []
                  (concat
                   (mapcat (fn [[from x y]]
                             [(reach-support tax :genl from x context supporter-class)
                              (when-let [w (swap-witness tax x y context supporter-class)] [w])])
                           hops)
                   [(reach-support tax :genl last-node super context supporter-class)])))))))

;; ---- what the taxonomy holds, declared ----------------------------------

(caches/register-cache
 {:cache    :taxonomy-closures
  :label    "Taxonomy closures"
  :scope    :kb
  :unit     "closure terms"
  :limit    (caches/limit-thunk :taxonomy-closures closure-memo-limit)
  :counters :kb
  :note     (str "The reflexive-transitive reach sets the taxonomy has walked, up and "
                 "down, global and scoped to what one context sees, weighed by the terms "
                 "each holds. Retired by a genl or genlCx edge changing, which moves the "
                 "generation they are keyed on; past the bound, which follows the "
                 "taxonomy's node count, and under memory pressure, the least recently "
                 "used go first.")
  :read     (fn [kb] (let [lru (some-> (reasoning/taxonomy kb) deref :closure-lru)
                           ^java.util.concurrent.atomic.AtomicLongArray w (:walks lru)]
                       (cond-> {:entries (some-> lru caches/lru-weight)}
                         lru (assoc :limit ((:limit lru)))
                         w (assoc :builds (.get w 0) :fallbacks (.get w 1)))))
  :clear    (fn [kb] (or (some-> (reasoning/taxonomy kb) deref :closure-lru caches/lru-clear!)
                         0))
  :trim     (fn [kb target]
              (or (when-let [lru (some-> (reasoning/taxonomy kb) deref :closure-lru)]
                    (caches/lru-trim! lru (min (long target) (long ((:limit lru))))))
                  0))})

;; ---- derived state (docs/caches.md, "The derived-state register") ----------------

(defn- relation-value
  "Relation `r`'s map in `kb`'s taxonomy less its moves (J5)."
  [kb r]
  (-> (caches/value-at kb [:taxonomy r]) (dissoc :moves :move-gen :shrinks :shrink-gen :grows :grow-gen)))

(def ^:private flat-keys
  [:disjoint :disjoint-index :diachronic-index
   :disjoint-metatypes :metatype-members :sibling-disjoint
   :sib-exception-index :covers :cover-parts :partitions :props :compound-targets :rewrite-view-consumers :inverse :negates :genl-inverse-down :genl-inverse-up
   :functional-in-arg :commuting :meet :distinct :extents :slices :slice-decls :slice-orders :slice-loops :slice-loops-owed? :slice-held :slice-apart :cache-dirty :cache-ctxs])

(caches/register-derived
 {:id :T1 :label "genl and genlCx relations" :kind :index :keyed-by :node
  :holds-content? false
  :reads [:records :M1]
  :retired-by {:edge :K :edge-belief :K :settle-exit :K :recover :R :image-install :R}
  :computed :write :imaged? :taxonomy
  :at [[:taxonomy :genl] [:taxonomy :genlCx] [:taxonomy :epoch]]
  :value (fn [kb] [(relation-value kb :genl) (relation-value kb :genlCx)
                   (caches/value-at kb [:taxonomy :epoch])])
  :note "the active edges with their believed contexts, closure adjacency, depths and components; `:gen` moves at every edge change, and `clear-relations!` sets it to 0 and moves `:epoch`"})

(caches/register-derived
 {:id :T2 :label "Flat declaration caches" :kind :index :keyed-by :value
  :holds-content? false
  :reads [:records :M1]
  :retired-by {:declared :K :rule-indexed :K :removed :K :edge-belief :K :recover :R :image-install :R}
  :computed :write :imaged? :taxonomy :at (mapv #(vector :taxonomy %) flat-keys)
  :value (fn [kb] (select-keys (caches/value-at kb [:taxonomy]) flat-keys))
  :note "disjointness, covers, partitions, predicate properties, compound-binding presence, inverses, functional arguments and commuting pairs, with their contexts; plus the syntax-only positive rewrite-query consumer census, mirrored from rule antecedent/watch postings and rebuilt from those sparse postings at recovery"})

(caches/register-cache
 {:cache    :taxonomy-supporters
  :label    "Taxonomy supporters"
  :scope    :kb
  :unit     "taxonomy keys and handles"
  :limit    (caches/limit-thunk :taxonomy-supporters supporter-cache-limit)
  :counters nil
  :note     (str "The stored supporters of the taxonomy keys and the keys of the handles the "
                 "belief reconcile has read, from the index's supporter families. A writer "
                 "drops the entries its post moves; past the bound the cache is cleared "
                 "wholesale, and recover's reconcile fills it as it reads.")
  :read     (fn [kb] {:entries (some-> (reasoning/taxonomy kb) deref :supporters
                                       (as-> c (+ (count (:by-key c)) (count (:by-handle c)))))})
  :clear    (fn [kb] (if-let [tax (reasoning/taxonomy kb)]
                       (let [c (:supporters @tax)]
                         (swap! tax assoc :supporters empty-supporters)
                         (+ (count (:by-key c)) (count (:by-handle c))))
                       0))})

(caches/register-derived
 {:id :T11 :label "Taxonomy supporters" :cache :taxonomy-supporters :kind :cache :keyed-by :value
  :holds-content? false
  :reads [:index]
  :retired-by {:edge :K :declared :K :edge-belief :K :recover :W :caches-cleared :W}
  :computed :read :imaged? false :at [[:taxonomy :supporters]]
  :note "`{:by-key {k {handle ctx}} :by-handle {handle #{k}}}` over the supporter families; a writer drops the entries its post moves, the settle's reconcile fills what it reads, and past the bound it is cleared"})

(caches/register-derived
 {:id :T13 :label "Statement kinds" :kind :cache :keyed-by :functor :reads [:T1]
  :holds-content? false
  :retired-by {:edge :K :edge-belief :K :recover :R :image-install :R}
  :computed :read :imaged? false :at [[:taxonomy :genl-kind]]
  :value (fn [kb] @(caches/value-at kb [:taxonomy :genl-kind]))
  :note "per functor, the kind its `genl` ancestors give its statements for the existence checks (`statement-kind`): a `genl` edge entering or leaving the active set with a non-nil parent kind retires the child and its active subtypes (`drop-statement-kinds`), and the entry fills at the first read"})

(caches/register-derived
 {:id :T3 :label "Equality partition" :kind :index :keyed-by :term :reads [:records :M1]
  :holds-content? false
  :retired-by {:equality :K :edge-belief :K :recover :R :image-install :R}
  :computed :write :imaged? :taxonomy :at [[:taxonomy :equality]]
  :value (fn [kb] (dissoc (caches/value-at kb [:taxonomy :equality]) :moved :believed-again))
  :note "the classes of `rewriteOf`, `sameAs` and `equals`: a union at an add, the class rebuilt at a delete"})

(caches/register-derived
 {:id :T4 :label "Rewrite rules" :kind :index :keyed-by :handle :reads [:records :M1]
  :holds-content? false
  :retired-by {:integrated :K :removed :K :edge-belief :K :recover :R :image-install :R}
  :computed :write :imaged? :taxonomy
  :at [[:taxonomy :rewrite-support] [:taxonomy :rewrite-active] [:taxonomy :rewrite-order]]
  :value (fn [kb] (let [t (caches/value-at kb [:taxonomy])]
                    {:support (:rewrite-support t) :active (:rewrite-active t)
                     :order   (some-> (:rewrite-order t) deref)}))
  :note "the equations by handle and the active ones; `:rewrite-order` is one slot compared by identity against `:rewrite-active`"})

(caches/register-derived
 {:id :T5 :label "Taxonomy closures" :cache :taxonomy-closures :kind :cache :keyed-by :node
  :holds-content? false
  :reads [:T1 :M1]
  :retired-by (merge (caches/on-every :G*) {:edge :G :edge-belief :G :recover :W :caches-cleared :W})
  :computed :read :imaged? false :at [[:taxonomy :closure-lru]]
  :value (fn [kb] (when-let [^java.util.LinkedHashMap m (:map (caches/value-at kb [:taxonomy :closure-lru]))]
                    (locking m (into {} m))))
  :live (fn [kb] (let [t @(reasoning/taxonomy kb)
                       ^java.util.LinkedHashMap m (:map (:closure-lru t))]
                   (count (filter (fn [k] (and (vector? k)
                                               (= (nth k 1 nil) (:gen (get t (nth k 0 nil))))))
                                  (locking m (vec (.keySet m)))))))
  :note "reach sets, needs-sets, `:asserted-in`, `:reaches`, `:path` and separable entries keyed `[rel gen …]`: a generation bump orphans the keys, and the LRU ages them out; a scope that reads supporter belief carries the change clock, so any write orphans its entries"})

(caches/register-derived
 {:id :T7 :label "Closure filter memo" :kind :cache :keyed-by :context :reads [:T1 :M1 :X5 :index :records]
  :holds-content? false
  :retired-by (assoc (caches/on-every :G*) :recover :W)
  :computed :read :imaged? false :at [[:taxonomy :closure-memo]]
  :value (fn [kb] (some-> (caches/value-at kb [:taxonomy :closure-memo]) deref))
  :note "per relation, whether the supporter filter is active and the down-closure by context and reading, under the relation generation and keyed by the change clock; the signed closure (`::signed`) and the `:monotonic` one a negated pattern fans over (`::contrapositive`, `contrapositive-chain`), whether a defeat a context sees reaches a permuting mark (`except/mark-hazard?`) and the argument constraints binding a predicate's tuples (`res/arg-constraints`), each held for one stretch of the change clock; and whether a denial of a forced-monotonic literal is stored beside it (`except/yielding-reads?`), held across writes while no forced-monotonic fact leaves the index and the index and the forced-monotonic sets stand"})

(caches/register-derived
 {:id :T10 :label "Taxonomy pass caches" :kind :pass :keyed-by :node :reads [:T1 :M1 :index :records]
  :holds-content? false
  :retired-by {} :computed :pass :imaged? false
  :note "`*move-ancestors*`, the ancestor sets of readers over one genlCx forward map in a settle; `move-batch`, masked ancestor sets under one exclusion set and the labeled walks out of a moved edge's lower end by scope, each for one graph and clock with no opposed genlCx bodies; `*visible-neighbours-cache*`, bound for one reading pass (`with-neighbours`): the filtered and sorted neighbours and edge supporters the walks read, a reader's scope, the maximal common descendants of a context set, a flat-cache key's believed supporters and whether an except reaches a handle (`pass-held`); `chain/*witnesses*`, the witnesses, supporter classes, sorted neighbours and `genl` route lengths (`reach-support`'s router) one `place-nogoods!` reads, answered while the change clock holds"})

(caches/register-derived
 {:id :J4 :label "Flat context moves" :kind :journal :keyed-by :value :reads [:T2]
  :holds-content? false
  :retired-by {:declared :K :edge-belief :K :recover :R}
  :computed :write :imaged? false :at [[:taxonomy :cache-moves]]
  :note "the flat keys whose contexts moved, by position; the discovery memo keeps its position"})

(caches/register-derived
 {:id :J5 :label "Relation moves" :kind :journal :keyed-by :node :reads [:T1]
  :holds-content? false
  :retired-by {:edge :K :edge-belief :K :recover :R :image-install :R}
  :computed :write :imaged? :taxonomy
  :at [[:taxonomy :genl :moves] [:taxonomy :genl :move-gen]
       [:taxonomy :genlCx :moves] [:taxonomy :genlCx :move-gen]
       [:taxonomy :genl :shrinks] [:taxonomy :genl :shrink-gen]
       [:taxonomy :genlCx :shrinks] [:taxonomy :genlCx :shrink-gen]
       [:taxonomy :genl :grows] [:taxonomy :genl :grow-gen]
       [:taxonomy :genlCx :grows] [:taxonomy :genlCx :grow-gen]
       [:taxonomy :slice-moved] [:taxonomy :slice-was]]
  :note "`{gen #{node}}` and `{node gen}` per relation, which `moves-since` reads (the `genlCx` lower ends for the settle's context-move drain); a reader whose generation is older than the first kept reads whole.  `:shrinks` logs the ends that lost an edge or moved its supporting contexts, which `shrinks-since` reads, and `:grows` the edges that entered the active set, which `grows-since` reads (the argument holds read an end that only gained edges by what its readers gain through them).  `:slice-moved` logs the slices whose steps moved, and `:slice-was` the state the steps were read from before the first, which the settle's drain compares and clears (`take-slice-moves!`)"})

(caches/register-derived
 {:id :Q5 :label "Equality moves" :kind :queue :keyed-by :term :reads [:T3]
  :holds-content? false
  :retired-by {:equality :K :edge-belief :K :settle-exit :Q :settle-pass :Q :recover :R
               :image-install :R}
  :computed :write :imaged? :taxonomy
  :at [[:taxonomy :equality :moved] [:taxonomy :equality :believed-again]]
  :note "the class members moved per reader and the handles believed again; `take-equality-moves!` and `take-believed-again!` drain them"})
