;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.point
  "The point algebra over time instants as a `vaelii.impl.qcn` relation algebra and a
  `qcn-kb` calculus: three base relations, three derived predicates, nodes including a
  thing's point terms and calendar moments (`vaelii.impl.timepoint`), and
  `IncludesInstantProver`, which reads a thing against a moment off the network.  See
  docs/time.md and docs/qcn.md."
  (:require [clojure.set :as set]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.qcn :as qcn]
            [vaelii.impl.qcn-kb :as qkb]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.stp :as stp]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.timepoint :as tp]
            [vaelii.impl.types.prover :as prover-types]))

;; ---- the algebra --------------------------------------------------------

(def all-relations
  "The three instant relations: the universe of the algebra."
  #{:before :equal :after})

(def point-converse
  "Each base relation's converse."
  {:before :after, :equal :equal, :after :before})

(defn converse-set
  "The converse of a relation set."
  [rels]
  (into #{} (map point-converse) rels))

(def point-composition
  "`(get-in point-composition [r1 r2])` is the set of base relations possible between a and
  c given `r1`(a,b) and `r2`(b,c)."
  {:before {:before #{:before} :equal #{:before} :after all-relations}
   :equal  {:before #{:before} :equal #{:equal}  :after #{:after}}
   :after  {:before all-relations :equal #{:after} :after #{:after}}})

(def compose
  "The composition of two relation sets: the union of the `point-composition` entries over every
  member pair (`qcn/compose-by`)."
  (qcn/compose-by point-composition))

(def point-algebra
  "The point algebra as a `vaelii.impl.qcn` relation algebra."
  {:universe all-relations
   :identity #{:equal}
   :compose  compose
   :converse converse-set})

;; ---- the vocabulary -----------------------------------------------------

(def base-relation-predicate
  "Base relation keyword → the binary predicate a fact about it is stored under."
  '{:before instantBefore
    :equal  instantEqual
    :after  instantAfter})

(def instant-denotation
  "Every instant predicate — the three base ones and the three derived ones — mapped to the
  set of base relations it denotes.  A goal `(P a b)` is entailed exactly when the relations
  still possible between a and b are a subset of P's denotation."
  (merge
   (into {} (map (fn [[rel pred]] [pred #{rel}])) base-relation-predicate)
   '{instantNotAfter  #{:before :equal}
     instantNotBefore #{:after :equal}
     instantNotEqual  #{:before :after}}))

;; ---- the calculus, and the glue it shares with every other algebra -------

(defn- allen-fact-constraints
  "The constraints the believed Allen facts visible from `context` put on their two
  things' points, as `{:net … :support …}`, or nil when none narrows a pair.  `(P a b)`
  narrows each of the four endpoint comparisons (`stp/endpoint-gaps`) to the union, over
  `P`'s denotation, of `stp/endpoint-signature`'s ordering, both directions, each resting
  on the fact.  It reads the stored facts and not the interval network, which reads this
  one (docs/time.md, \"The points of a temporal thing\")."
  [kb context]
  (let [ends   #(vector (tp/point :start %) (tp/point :end %))
        named? #(and (symbol? %) (not (sx/variable? %)))
        r (reduce
           (fn [acc [hs a b den]]
             (reduce-kv
              (fn [acc k [p q]]
                (let [rels (into #{} (map #(get-in stp/endpoint-signature [% k])) den)]
                  (if (= all-relations rels)
                    acc
                    (-> acc
                        (update-in [:net [p q]] (fnil set/intersection all-relations) rels)
                        (update-in [:net [q p]] (fnil set/intersection all-relations)
                                   (converse-set rels))
                        (update-in [:support [p q]] (fnil into #{}) hs)
                        (update-in [:support [q p]] (fnil into #{}) hs)))))
              acc (stp/endpoint-gaps (ends a) (ends b))))
           {:net {} :support {}}
           (for [[pred den] stp/interval-denotation
                 [hs a b]   (qkb/asserted-pairs kb named? pred context)]
             [hs a b den]))]
    (when (seq (:net r)) r)))

(defn- point-narrowing
  "What the point network reads from the KB, merged.  One reader is the Allen facts'
  endpoint constraints (`allen-fact-constraints`).  Another is the point equalities a
  believed `time_point` membership states (`tp/moment-constraints`).  The third is the
  extent of each symbol thing among `nodes` or the endpoints those two name that no
  membership covers (`tp/extent-constraints`)."
  [kb context nodes]
  (let [covered (tp/moment-memberships kb context)
        allen   (allen-fact-constraints kb context)
        moments (tp/moment-constraints covered)
        nodes   (into (set nodes) (concat (qkb/nodes (:net allen)) (qkb/nodes (:net moments))))]
    (stp/merge-narrowings [allen moments
                           (tp/extent-constraints kb context nodes covered)])))

(def instants
  "The point algebra as a `vaelii.impl.qcn-kb` calculus, with `timepoint/constraints-over`
  as its node-set narrowing and `point-narrowing` as its KB-reading one.  A `time_point`
  membership moves the network, so its predicate is a source, a reader context and a
  replacing source: its arrival turns a symbol thing's assumed extent into its point
  equalities.  A `temporal` membership moves the support of a symbol thing's extent, so it
  is a source."
  (qkb/calculus :point point-algebra instant-denotation
                {:fn                point-narrowing
                 :over-nodes        tp/constraints-over
                 :node?             tp/node-term?
                 :sources           (into #{'time_point 'temporal} (keys stp/interval-denotation))
                 :contexts          (into #{'time_point} (keys stp/interval-denotation))
                 :replacing-sources #{'time_point}}))

(defn unsatisfiable-regions
  "The conflicted regions of the point network visible from `context`.  The graph has an
  edge `a → b` for every pair that rules out `:after`.  A region is a strongly connected
  component of it (`graph/scc`) holding a node of `touched` (any node when nil) and a pair
  that rules out `:equal`.  Every node of such a component is at or before every other,
  so they are equal, and the pair contradicts that.  As `qkb/unsatisfiable-regions`
  answers: `{:nodes :pairs :members}`, `:members` the support of the component's pairs."
  [kb context touched]
  (let [net     (qkb/network kb instants context)
        support (qkb/network-support kb instants context)
        adj     (reduce-kv (fn [m [a b] rels]
                             (if (contains? rels :after) m (update m a (fnil conj []) b)))
                           {} net)
        found   (volatile! [])]
    (graph/scc (if touched (filter #(contains? adj %) touched) (keys adj))
               #(get adj % [])
               #(when (< 1 (count %)) (vswap! found conj (set %))))
    (into []
          (keep (fn [ns]
                  (when (or (nil? touched) (some #(contains? ns %) touched))
                    (let [sub (qcn/select-nodes net ns)]
                      (when (some #(not (contains? (val %) :equal)) sub)
                        {:nodes   ns
                         :pairs   (qcn/unsatisfiable-pairs sub point-algebra)
                         :members (into #{} (mapcat #(get support %)) (keys sub))})))))
          @found)))

;; ---- the defeat verdict ---------------------------------------------------

(defn- fact-constraints
  "The constraints the stored fact `sentence` puts on the point network, as `[[a b]
  relations]` pairs: an instant predicate's denotation on its two arguments, or an
  interval fact's four endpoint comparisons (`stp/endpoint-signature`, as
  `allen-fact-constraints` reads them).  Empty for a fact the point network reads another
  way, a calendar moment or a fact of no calculus."
  [sentence]
  (let [body (sx/underlying-body sentence)]
    (when (and (sequential? body) (= 3 (count body)) (symbol? (first body)))
      (let [[f a b] body
            neg?    (sx/negative? sentence)]
        (cond
          (contains? instant-denotation f)
          (let [den (instant-denotation f)]
            [[[a b] (if neg? (set/difference all-relations den) den)]])

          (and (contains? stp/interval-denotation f) (not neg?))
          (let [den  (stp/interval-denotation f)
                ends #(vector (tp/point :start %) (tp/point :end %))]
            (for [[k [p q]] (stp/endpoint-gaps (ends a) (ends b))
                  :let [rels (into #{} (map #(get-in stp/endpoint-signature [% k])) den)]]
              [[p q] rels])))))))

(defn- region-narrowing
  "The narrowing's constraints on the region's `nodes` beyond the stored facts: the Allen
  facts' endpoint constraints (`allen`), the six equalities of each covered symbol a
  membership in `handles` names, and `extents` (`timepoint/moment-constraints`,
  `timepoint/extent-constraints`).  `covered` and `allen` are read at the network label.
  A pair is kept when one of its support handles is in `handles`."
  [nodes covered allen extents handles]
  (let [in-region? (fn [[a b]] (and (contains? nodes a) (contains? nodes b)))
        moments     (tp/moment-constraints
                     (into {}
                           (keep (fn [[x hs]]
                                   (let [ks (set/intersection hs handles)]
                                     (when (seq ks) [x ks]))))
                           covered))
        merged      (stp/merge-narrowings [allen moments extents])
        kept?       (fn [[a b :as pair]]
                      (and (in-region? [a b])
                           (seq (set/intersection (get (:support merged) pair #{}) handles))))]
    (some-> merged
            (update :net #(select-keys (or % {}) (filter kept? (keys %))))
            (update :support #(select-keys (or % {}) (filter kept? (keys %)))))))

(defn- pair-constraints
  "`{[a b] {:rels #{relation} :handles #{handle}}}` over the facts `handles` and the
  narrowing `narrowed`: each fact's constraint intersected into its pair and its converse
  into the reverse pair, each of the narrowing's pairs intersected in beside them, and the
  support of both unioned.  A narrowing support handle counts only when `handles` names
  it."
  [handles sentence-of narrowed]
  (let [base (reduce
              (fn [m h]
                (reduce
                 (fn [m [[a b] rels]]
                   (let [conv (converse-set rels)]
                     (-> m
                         (update [a b] (fn [c] {:rels    (set/intersection (:rels c all-relations) rels)
                                                :handles (conj (:handles c #{}) h)}))
                         (update [b a] (fn [c] {:rels    (set/intersection (:rels c all-relations) conv)
                                                :handles (conj (:handles c #{}) h)})))))
                 m (fact-constraints (sentence-of h))))
              {} handles)]
    (reduce-kv
     (fn [m pair rels]
       (update m pair
               (fn [c] {:rels    (set/intersection (:rels c all-relations) rels)
                        :handles (into (:handles c #{})
                                       (set/intersection (get (:support narrowed) pair #{})
                                                         handles))})))
     base
     (:net (or narrowed {})))))

(defn- order-edges
  "The directed order edges the constraint on the pair `pair` makes: `a → b` when the pair
  rules out `:after`, `b → a` when it rules out `:before`.  An edge is strict when the
  pair rules out `:equal` too."
  [[a b :as pair] {:keys [rels handles]}]
  (cond-> []
    (not (contains? rels :after))
    (conj {:from a, :to b, :pair pair, :strict? (not (contains? rels :equal)), :handles handles})
    (not (contains? rels :before))
    (conj {:from b, :to a, :pair pair, :strict? (not (contains? rels :equal)), :handles handles})))

(defn- edge-key
  "The content key of the edge `e`, a string, which orders the edges of one node
  deterministically."
  [sentence-of e]
  (nm/print-key (nm/sort-by-content-key identity (map sentence-of (:handles e)))))

(defn- shortest-strict-cycle
  "The fewest-edge cycle through the edge `e` in `adj`, holding at least one strict edge,
  as `{:handles :pairs :edges :walk}`, `:walk` the cycle's `[from to pair]` edges in
  order, or nil.  Breadth-first over `[node strict?]`, the edges of a node in content
  order, so the cycle a tie between equal lengths answers is the one whose sentences sort
  first."
  [adj e]
  (let [start (:to e)
        goal  (:from e)]
    (loop [queue (conj clojure.lang.PersistentQueue/EMPTY
                       [start (boolean (:strict? e)) (:handles e) #{(:pair e)} 0
                        [[(:from e) (:to e) (:pair e)]]])
           seen  #{[start (boolean (:strict? e))]}]
      (when-let [[node strict? handles pairs depth walk] (peek queue)]
        (if (and (= node goal) strict?)
          {:handles handles :pairs pairs :edges (inc depth) :walk walk}
          (let [nexts (for [x (get adj node [])
                            :let [s (boolean (or strict? (:strict? x)))]
                            :when (not (contains? seen [(:to x) s]))]
                        [(:to x) s (into handles (:handles x)) (conj pairs (:pair x)) (inc depth)
                         (conj walk [(:from x) (:to x) (:pair x)])])]
            (recur (into (pop queue) nexts) (into seen (map (fn [[n s _ _ _ _]] [n s]) nexts)))))))))

(defn- strict-without?
  "Does the cycle `c`'s walk remain a strict cycle over `adj`, the stronger facts' edges?
  Every edge of the walk must exist there and one must be strict.  When it does, the
  stronger facts alone are already unsatisfiable and the member the cycle was searched for
  does not decide the conflict."
  [adj c]
  (let [edges (map (fn [[from to pair]]
                     (some #(when (and (= (:to %) to) (= (:pair %) pair)) %)
                           (get adj from [])))
                   (:walk c))]
    (and (every? some? edges) (boolean (some :strict? edges)))))

(defn- member-cycles
  "The shortest conflict through the member `m` over the stronger members `stronger`: a
  pair the facts make unsatisfiable as written, else the shortest strict cycle through an
  edge `m` supports.  `narrowing-of` answers the point network's narrowing constraints
  over a handle set.  A conflict is skipped when the stronger facts give it without `m`,
  since `m` then does not decide it: an empty pair that is empty without `m`, or a cycle
  whose walk stays strict over the stronger facts alone."
  [m stronger sentence-of narrowing-of]
  (let [subset  (conj stronger m)
        pairs   (pair-constraints subset sentence-of (narrowing-of subset))
        without (pair-constraints stronger sentence-of (narrowing-of stronger))
        rels-of (fn [m pair] (if-let [c (get m pair)] (:rels c) all-relations))
        m?      #(contains? (:handles %) m)
        narrows? (fn [pair] (not= (rels-of pairs pair) (rels-of without pair)))
        empty-pairs (for [[pair c] pairs
                          :when (and (empty? (:rels c)) (m? c) (narrows? pair)
                                     (seq (rels-of without pair)))]
                      {:handles (:handles c) :pairs #{pair} :edges 1})
        edges   (->> (mapcat (fn [[pair c]] (order-edges pair c)) pairs)
                     (sort-by (juxt (comp nm/print-key :from) (comp nm/print-key :to)
                                    (comp boolean :strict?) #(edge-key sentence-of %))))
        adj     (reduce (fn [m e] (update m (:from e) (fnil conj []) e)) {} edges)
        without-adj (reduce (fn [m e] (update m (:from e) (fnil conj []) e)) {}
                            (mapcat (fn [[pair c]] (order-edges pair c)) without))
        cycles  (when (empty? empty-pairs)
                  (for [e edges
                        :when (m? e)
                        :let [c (shortest-strict-cycle adj e)]
                        :when c
                        :when (not (strict-without? without-adj c))]
                    c))
        all     (concat empty-pairs cycles)]
    (when (seq all)
      (first (sort-by (fn [{:keys [handles edges]}]
                        [edges
                         (nm/print-key (nm/sort-by-content-key identity (map sentence-of handles)))])
                      all)))))

(defn defeat-cycles
  "The defeat verdict of a point region over its members `members` and grounds `grounds`:
  for each `:default` member not forced-monotonic, the shortest conflict through it over
  the region's strictly stronger facts (`member-cycles`), as `[{:loser handle :members
  #{handle}}]`.  `region` is the region `unsatisfiable-regions` read, its `:nodes` cutting
  the constraints searched.  The search reads the stored facts and the point network's
  narrowing at the network label.  `class-of` reads a handle's defeat-class, `forced?`
  whether it is forced-monotonic, and `sentence-of` its stored sentence.  A member whose
  conflicts all need another `:default` member stays believed."
  [kb context region members grounds class-of forced? sentence-of]
  (let [all     (into (set members) grounds)
        strong  (into #{} (filter (fn [h] (or (= :monotonic (class-of h)) (forced? h)))) all)
        weak    (into [] (comp (remove strong)
                               (remove forced?)
                               (filter #(= :default (class-of %))))
                      members)
        nodes   (or (:nodes region) #{})
        covered (binding [tax/*network-belief* true] (tp/moment-memberships kb context))
        allen   (binding [tax/*network-belief* true] (allen-fact-constraints kb context))
        extents (binding [tax/*network-belief* true]
                  (tp/extent-constraints kb context nodes covered))
        narrowing-of (memoize (fn [hs] (region-narrowing nodes covered allen extents hs)))
        strong-net (into {}
                         (map (fn [[pair c]] [pair (:rels c)]))
                         (pair-constraints strong sentence-of (narrowing-of strong)))
        strong-alone? (and (seq strong-net)
                           (= :inconsistent
                              (qcn/path-consistent strong-net (qkb/nodes strong-net) point-algebra)))]
    (if strong-alone?
      []
      (into []
            (keep (fn [m]
                    (when-let [c (member-cycles m (disj strong m) sentence-of narrowing-of)]
                      {:loser    m
                       :members  (set/intersection (set members) (:handles c))})))
            (nm/sort-by-content-key sentence-of weak)))))

(defn possible-point-relations
  "The base relations still possible between instants `i1` and `i2` given everything
  believed in `context` — `#{}` when either lies in an unsatisfiable component."
  [kb context i1 i2]
  (qkb/possible instants kb context i1 i2))

(defn point-prover
  "The point-algebra entailment prover, to register with `vaelii.core/add-prover`.  It
  estimates an open goal at `provers/deferred-est`, so a conjunction runs the goal after
  the conjunct binding its variable: `tp/constraints-over` orders a calendar moment no node
  is, which the open enumeration of the nodes leaves out (docs/time.md, \"The points of a
  temporal thing\")."
  []
  (qkb/prover instants provers/deferred-est))

;; ---- a thing against a moment -------------------------------------------

(defn- readings
  "A fn of a moment `t` answering `[st te]`, each side a vector of `[rels pairs handles]`
  readings: the relations possible between `thing`'s start and `t` (`st`) and between `t`
  and its end (`te`), the network pairs each rests on, and the stated facts it reads.  The
  network's reading of the two point terms comes first.  A stated `startOf` `m` reads `st`
  as `m` against `t`, and `te` as what an end after `m` leaves, since an interval holds its
  start; a stated `endOf` `n` reads `te` as `t` against `n`.  The bounds are read once."
  [kb context thing]
  (let [rel    #(possible-point-relations kb context %1 %2)
        s      (tp/point :start thing)
        e      (tp/point :end thing)
        [m mh] (stp/stated-endpoint kb thing context 'startOf tp/node-term?)
        [n nh] (stp/stated-endpoint kb thing context 'endOf tp/node-term?)]
    (fn [t]
      (let [mt (when m (rel m t))]
        [(cond-> [[(rel s t) [[s t]] #{}]] m (conj [mt [[m t]] mh]))
         (cond-> [[(rel t e) [[t e]] #{}]]
           n (conj [(rel t n) [[t n]] nh])
           m (conj [(compose (converse-set mt) #{:before}) [[m t]] mh]))]))))

(defn- side-relations [side] (apply set/intersection (map first side)))

(defn- inclusion-verdict
  "Does a thing include the moment `t`, given `readings`' `[st te]` — at or after its start
  and before its end, the calendar terms' half-open convention?  `:true`, `:false` when `t`
  falls before the start or at or after the end, `:unknown` when the readings leave either
  side open, `:inconsistent` when they contradict each other or the network itself."
  [[st te]]
  (let [st (side-relations st)
        te (side-relations te)]
    (cond
      (or (empty? st) (empty? te))                                  :inconsistent
      (and (set/subset? st #{:before :equal}) (= te #{:before}))    :true
      (or (= st #{:after}) (set/subset? te #{:after :equal}))       :false
      :else                                                         :unknown)))

(defn- inclusion-literal
  "`[neg? thing t]` for a goal `(includesInstant thing t)` or its negation, each argument a
  variable or, for `t`, a node term; else nil."
  [goal]
  (let [neg? (and (sequential? goal) (= 2 (count goal)) (= sx/not-functor (first goal)))
        lit  (if neg? (second goal) goal)]
    (when (and (sequential? lit) (= 3 (count lit)) (= 'includesInstant (first lit)))
      (let [[_ x t] lit]
        (when (or (sx/variable? t) (tp/node-term? t)) [neg? x t])))))

(defn- inclusion-contexts [kb context]
  (if (sx/variable? context) (qkb/reader-contexts kb instants) [context]))

(defn- side-support
  "`[pairs handles]` of the first reading in `side` whose relations satisfy `ok?` alone,
  else of every reading in it."
  [side ok?]
  (if-let [[_ ps hs] (first (filter (comp ok? first) side))]
    [ps hs]
    [(mapcat second side) (into #{} (mapcat #(nth % 2)) side)]))

(defn- deciding-support
  "`[pairs handles]` a verdict of `v` rests on: both sides of `readings` for `:true`, and
  for `:false` the one or two that put `t` outside."
  [[st te] v]
  (let [at-or-after? #(set/subset? % #{:after :equal})
        sides (if (= v :true)
                [[st #(set/subset? % #{:before :equal})] [te #(= % #{:before})]]
                (cond-> []
                  (= (side-relations st) #{:after})  (conj [st #(= % #{:after})])
                  (at-or-after? (side-relations te)) (conj [te at-or-after?])))
        sups  (map #(apply side-support %) sides)]
    [(mapcat first sups) (into #{} (mapcat second) sups)]))

(defn- bounded-things
  "The things a believed `startOf` or `endOf` visible in `context` bounds."
  [kb context]
  (into #{} (comp (mapcat #(res/matches-visible kb (list % '?i '?p) context))
                  (map (comp #(get % '?i) second)))
        stp/endpoint-predicates))

(defn- entailed-inclusions
  "The answers `readings` give `goal` as `[bindings support]`, one per reader context that
  answers.  An open thing ranges over the things with a point in that context's network or
  a stated bound visible there (`bounded-things`), and an open moment over its nodes."
  [kb goal context support?]
  (let [[neg? x t] (inclusion-literal goal)
        want  (if neg? :false :true)
        open? sx/variable?]
    (for [c    (inclusion-contexts kb context)
          :let [ns (when (or (open? x) (open? t)) (qkb/nodes (qkb/network kb instants c)))]
          xv   (if (open? x) (into (into #{} (keep tp/thing-of) ns) (bounded-things kb c)) [x])
          :let [read (readings kb c xv)]
          tv   (if (open? t) ns [t])
          :when (or (not= x t) (= xv tv))
          :let [rels (read tv)]
          :when (= want (inclusion-verdict rels))]
      [(cond-> {} (open? x) (assoc x xv) (open? t) (assoc t tv))
       (when support?
         (let [[pairs hs] (deciding-support rels want)]
           (into hs (mapcat (fn [[a b]] (qkb/support instants kb c a b))) pairs)))])))

(defn- solve-inclusion
  "`goal`'s solutions as `[bindings support]` pairs, the one reader behind both prover
  methods.  `support?` false leaves the support nil and reads no support pass.  The
  network's answers come first, their support empty when the terms alone decide; a stored
  `includesInstant` fact the network does not entail follows, supported by its own handles.
  An answer both give carries the network's support alone, since the forward join matches
  the stored fact on its own."
  [kb goal context support?]
  (let [found    (entailed-inclusions kb goal context support?)
        sups     (reduce (fn [m [b s]] (update m b (fnil into #{}) s)) {} found)
        entailed (map (fn [b] [b (when support? (sups b))]) (distinct (map first found)))
        stored   (reduce (fn [m [h b]] (if (sups b) m (update m b (fnil conj #{}) h)))
                         {} (res/matches-visible kb goal context))]
    (concat entailed (map (fn [[b hs]] [b (when support? hs)]) stored))))

(defrecord IncludesInstantProver []
  prover-types/Prover
  ;; both polarities; completeness 100 holds because `solve-inclusion` reads the stored
  ;; literal as well
  (applicable? [_ _ goal _] (some? (inclusion-literal goal)))
  (est-bindings [_ _ goal _]
    (let [[_ x t] (inclusion-literal goal)]
      (if (or (sx/variable? x) (sx/variable? t)) provers/deferred-est 1)))
  (cost [_ _ _ _] :compute)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context] (map first (solve-inclusion kb goal context false)))
  prover-types/SupportingProver
  (support-functors [_] #{'includesInstant})
  (support-sources [_] (into stp/endpoint-predicates (keys instant-denotation)))
  (solve-with-support [_ kb goal context] (solve-inclusion kb goal context true)))

(defn includes-instant-prover
  "The prover answering `includesInstant` off the point network, to register with
  `vaelii.core/add-prover`."
  []
  (->IncludesInstantProver))
