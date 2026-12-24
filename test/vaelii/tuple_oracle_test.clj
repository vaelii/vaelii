;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.tuple-oracle-test
  "The tuple-mark readers against one from-scratch definition of each tuple mark's clash
  over a stored world.  Self tuples under `irreflexive`, converse pairs under `asymmetric`
  or `anti_symmetric` unless both symbols are monotonic, tuples sharing a determinant under
  `functional` or `functionalInArg`, `anti_transitive` chains, and `negates` pairs or lone
  tuples below both sides clash.  The oracle compares `tuple/found-for`, the candidate rows,
  `tuple/routes`, `tuple/kind-of`, `tuple/exempt-at?`, the four assert-time checks,
  `provers/NegatesProver` and the equality merges.  Swap edges join the converse predicates
  only; an `asymmetric` monotonic pair is a conflict, tested below."
  (:require [clojure.test :refer [deftest is]]
            [vaelii.core :as v]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.tuple :as tuple]
            [vaelii.impl.except :as exc]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.prover :as pv]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

;; ---- from-scratch reads ----------------------------------------------------

(defn- plain-symbol? [x] (and (symbol? x) (not (sx/variable? x))))

(defn- ground-fact
  "`[f args]` for a stored sentex `sx` that is a ground positive fact with a symbol
  functor, else nil."
  [sx]
  (let [s (:sentence sx)]
    (when (and (nil? (:antecedent sx)) (seq? s) (not= 'not (first s)))
      (let [f (first s)]
        (when (and (plain-symbol? f) (sx/ground-term? s))
          [f (vec (rest s))])))))

(defn- closure-fn
  "`t -> #{u}`: the reflexive transitive closure of `edges` (`{u #{v}}`)."
  [edges]
  (let [memo (volatile! {})]
    (fn [t]
      (if (contains? @memo t)
        (get @memo t)
        (let [seen (loop [seen #{t} todo [t]]
                     (if-let [n (peek todo)]
                       (let [vs (remove seen (get edges n))]
                         (recur (into seen vs) (into (pop todo) vs)))
                       seen))]
          (vswap! memo assoc t seen)
          seen)))))

(defn- invert-edges
  "`{u #{v}}` with every edge reversed."
  [edges]
  (reduce-kv (fn [m u vs]
               (reduce (fn [m v] (update m v (fnil conj #{}) u)) m vs))
             {} edges))

(defn- signed-up-fn
  "`(fn [x]) -> [straight swapped]`: predicates reached from `x` over `genl` edges
  (parity kept) and `swap` edges (parity flipped), the two sets by parity."
  [genl swap]
  (let [memo (volatile! {})]
    (fn [x]
      (if-let [r (@memo x)]
        r
        (let [r (loop [seen #{[x false]} todo [[x false]] straight #{} swapped #{}]
                  (if-let [[n odd] (peek todo)]
                    (let [nxt   (concat (for [y (get genl n)] [y odd])
                                        (for [y (get swap n)] [y (not odd)]))
                          fresh (remove seen nxt)]
                      (recur (into seen fresh) (into (pop todo) fresh)
                             (if odd straight (conj straight n))
                             (if odd (conj swapped n) swapped)))
                    [straight swapped]))]
          (vswap! memo assoc x r)
          r)))))

(defn- symmetric-edges [m]
  (reduce-kv (fn [m u vs]
               (reduce (fn [m v] (update m v (fnil conj #{}) u)) m vs))
             m m))

(defn- edge-map [facts f]
  (reduce (fn [m sx]
            (let [[_ u v] (:sentence sx)]
              (if (and (plain-symbol? u) (plain-symbol? v))
                (update m u (fnil conj #{}) v) m)))
          {} (filter #(= f (::f %)) facts)))

(defn- closures-of
  "The genl, signed-up, signed-down and spec closures over the `genl` edges `genl` and
  the swap edges `swap` (`genlInverse` one-way, `inverse` both ways)."
  [genl swap]
  (let [sup  (signed-up-fn genl swap)
        sdown (signed-up-fn (invert-edges genl) (invert-edges swap))
        up   (closure-fn genl)]
    {:genl genl :swap swap :up up :sup sup :sdown sdown}))

(defn- stored-world
  "The stored facts and active declarations of `kb`, read off the records, the JTMS
  label and `v/believed?` alone, with the global closures and the per-context closures
  the definition reads."
  [kb functors contexts]
  (let [tms    (reasoning/tms kb)
        sxs    (vec (mapcat #(v/sentexes-with-functor kb %) functors))
        facts  (vec (keep (fn [sx]
                            (when-let [[f args] (ground-fact sx)]
                              (assoc sx ::f f ::args args)))
                          sxs))
        by-f   (group-by ::f facts)
        active (fn [f] (filter #(jtms/in? tms (:id %)) (get by-f f)))
        in-at  (fn [c f] (if (nil? c)
                           (active f)
                           (filter #(v/believed? kb (:id %) c) (get by-f f))))
        scoped (let [memo (volatile! {})]
                 (fn [c]
                   (if-let [r (@memo c)]
                     r
                     (let [r (if (nil? c)
                               (closures-of (edge-map (active 'genl) 'genl)
                                            (merge (edge-map (active 'genlInverse) 'genlInverse)
                                                   (symmetric-edges (edge-map (active 'inverse) 'inverse))))
                               (closures-of (edge-map (in-at c 'genl) 'genl)
                                            (merge (edge-map (in-at c 'genlInverse) 'genlInverse)
                                                   (symmetric-edges (edge-map (in-at c 'inverse) 'inverse)))))]
                       (vswap! memo assoc c r)
                       r))))
        glob   (scoped nil)
        cx-up  (closure-fn (edge-map (active 'genlCx) 'genlCx))
        props  (reduce (fn [m [kind f]]
                         (reduce (fn [m sx]
                                   (let [[_ p] (:sentence sx)]
                                     (if (plain-symbol? p)
                                       (update-in m [kind p] (fnil conj #{}) (:id sx))
                                       m)))
                                 m (active f)))
                       {}
                       [[:irreflexive 'irreflexive]
                        [:anti-symmetric 'anti_symmetric]
                        [:asymmetric 'asymmetric]
                        [:functional 'functional]
                        [:anti-transitive 'anti_transitive]])
        fia    (reduce (fn [m sx]
                         (let [[_ p n] (:sentence sx)]
                           (if (and (plain-symbol? p) (pos-int? n))
                             (update-in m [p n] (fnil conj #{}) (:id sx))
                             m)))
                       {} (active 'functionalInArg))
        hidden  (let [memo (volatile! {})]
                  (fn [c]
                    (if-let [f (@memo c)]
                      f
                      (let [f (or (exc/hidden-fn kb c) (constantly false))]
                        (vswap! memo assoc c f)
                        f))))
        negates (reduce (fn [m sx]
                          (let [[_ p q] (:sentence sx)]
                            (if (and (plain-symbol? p) (plain-symbol? q))
                              (update m (if (neg? (compare (str p) (str q))) #{p q} #{q p})
                                      (fnil conj #{}) (:id sx))
                              m)))
                        {} (active 'negates))]
    {:kb kb :tms tms :facts facts :by-f by-f
     :active active :in-at in-at :scoped scoped
     :in? #(jtms/in? tms %) :class #(jtms/defeat-class tms %)
     :premise #(jtms/premise-strength tms %)
     :mono? (fn [h] (or (= :monotonic (jtms/defeat-class tms h))
                        (= :monotonic (jtms/premise-strength tms h))))
     :genl (:genl glob) :genlinv (:genl (scoped nil)) :swap (:swap glob)
     :up (:up glob) :sup (:sup glob) :sdown (:sdown glob) :cx-up cx-up
     :props props :fia fia :negates negates
     :hidden-at (fn [c h] (boolean ((hidden c) h)))
     :all-contexts (vec (cons 'CxUniverse contexts))
     :up-at (fn [c x] ((:up (scoped c)) x))
     :sup-at (fn [c x] ((:sup (scoped c)) x))
     :sdown-at (fn [c p] ((:sdown (scoped c)) p))
     :seen? (fn [c d] (contains? (cx-up c) d))}))

(defn- vis? [w c d]
  (or (nil? c) (contains? ((:cx-up w) c) d)))

(defn- marked?
  "Is `P` carrying `kind`, the declaration believed at `c` when `c` is given?"
  [w kind P c]
  (let [ds (get-in w [:props kind P])]
    (boolean (and (seq ds) (or (nil? c) (some #(v/believed? (:kb w) % c) ds))))))

(defn- mark-over
  "The predicates `P` carrying `kind` that `q` reaches through `genl` edges, at `c`."
  [w kind q c]
  (filter #(and (contains? ((:up-at w) c q) %) (marked? w kind % c))
          (keys (get (:props w) kind))))

(defn- fia-over
  "`[P n]` for each `functionalInArg` mark `P` at position `n` that `q` reaches through
  `genl` edges, at `c`."
  [w q c]
  (for [[P ns] (:fia w)
        :when (contains? ((:up-at w) c q) P)
        n (keys ns)
        :when (or (nil? c) (some #(v/believed? (:kb w) % c) (get ns n)))]
    [P n]))

(defn- signed-mark-over
  "`[P parity]` for each predicate `P` carrying `kind` that `q` reaches through `genl`
  and swap edges, at `c`: `parity` true when `q` reaches `P` over an odd number of swap
  edges.  A predicate reachable both ways gives both."
  [w kind q c]
  (let [[straight swapped] ((:sup-at w) c q)]
    (for [P (keys (get (:props w) kind))
          :when (marked? w kind P c)
          [parity seen?] [[false (contains? straight P)] [true (contains? swapped P)]]
          :when seen?]
      [P parity])))

(defn- match-claim?
  "Does the stored fact `o` match the ground binary goal `(P x y)` at `c` through the
  signed closure of `P`?"
  [w P x y o c]
  (let [r (::f o) [xs ys] (::args o)
        [straight swapped] ((:sdown-at w) c P)]
    (or (and (contains? straight r) (= [x y] [xs ys]))
        (and (contains? swapped r) (= [y x] [xs ys])))))

(defn- in-scope?
  "Is the stored fact `o` in scope at `c`: any stored fact when `c` is nil (the
  candidate index's unscoped, belief-blind read), else believed at `c` (`v/believed?`)
  and not hidden there by an `except` or a placed `defeat`."
  [w c o]
  (or (nil? c)
      (and (v/believed? (:kb w) (:id o) c)
           (not ((:hidden-at w) c (:id o))))))

(defn- matching-claims
  "The stored facts `os` matching the goal `(P x y)` at `c` that are believed and visible
  there, as `[handle sentence context]` maps."
  [w P x y c os]
  (for [o os :when (and (in-scope? w c o) (match-claim? w P x y o c))]
    {:handle (:id o) :sentence (:sentence o) :context (:context o)}))

;; ---- the definition over a stored world ------------------------------------

(defn- binary-tuple? [o]
  (let [f (::f o) args (::args o)]
    (and (plain-symbol? f) (= 2 (count args)))))

(defn- converse-readings
  "`[mark P parity]` for each converse mark `P` the binary fact `o` reaches at `c`."
  [w o c]
  (let [q (::f o)]
    (for [mark [:asymmetric :anti-symmetric]
          [P parity] (signed-mark-over w mark q c)]
      [mark P parity])))

(defn- converse-pairs
  "The set of `#{h o}` pairs of stored binary facts that are converses under a converse
  mark visible at `c` (any mark when `c` is nil)."
  [w c]
  (let [bin (filter binary-tuple? (:facts w))]
    (into #{}
          (for [h bin
                :let [[a b] (::args h)]
                :when (not= a b)
                [_ P parity] (converse-readings w h c)
                :let [[x y] (if parity [a b] [b a])]
                :when (not= x y)
                o bin
                :when (and (not= (:id o) (:id h))
                           (in-scope? w c o)
                           (match-claim? w P x y o c))]
            #{(:id h) (:id o)}))))

(defn- converse-handles [w c]
  (into #{} (mapcat identity) (converse-pairs w c)))

(defn- converse-merges?
  "Does the converse pair `ms` merge under its `anti_symmetric` mark: both arguments of
  each member are symbols and both members are monotonic?"
  [w ms]
  (let [facts (filter #(contains? ms (:id %)) (:facts w))]
    (and (every? (fn [o] (every? plain-symbol? (::args o))) facts)
         (every? #((:mono? w) %) ms))))

(defn- determinant-map
  "`{key {handle [filler context]}}` over the stored facts for `functional` and
  `functionalInArg` marks, genl specs, every determinant holding two fillers."
  [w]
  (let [facts (:facts w)]
    (reduce
     (fn [m o]
       (let [q (::f o) args (::args o)
             k (count args)]
         (reduce
          (fn [m [P n]]
            (let [d   (assoc (vec args) (dec n) nil)
                  key [P k n d]
                  v   (nth args (dec n))]
              (update-in m [key (:id o)] (fn [_] [v (:context o)]))))
          m
          (concat
           (when (= 2 k)
             (for [P (mark-over w :functional q nil)] [P 2]))
           (for [[P n] (fia-over w q nil)
                 :when (<= n k)]
             [P n])))))
     {}
     facts)))

(defn- det-kept
  "The determinants of `determinant-map` holding two distinct fillers."
  [det]
  (into {} (filter (fn [[_ g]] (< 1 (count (into #{} (map first) (vals g)))))) det))

(defn- stored-functor [o] (::f o))

(defn- specs-holding
  "The functors at or below `P` through `genl` edges at `c` that hold a stored fact."
  [w P c]
  (into (sorted-set-by compare)
        (comp (map stored-functor) (distinct) (filter #(contains? ((:up-at w) c %) P)))
        (:facts w)))

(defn- tuples-at
  "`{handle [args context]}` of stored facts of the functors `fs` in scope at `c` with
  arguments `args` (nil matching any term)."
  [w c fs args]
  (into {}
        (for [o (:facts w)
              :let [f (::f o) as (::args o)]
              :when (and (in-scope? w c o)
                         (contains? (set fs) f)
                         (= (count args) (count as))
                         (every? true? (map (fn [a b] (or (nil? a) (= a b))) args as)))]
          [(:id o) [as (:context o)]])))

(defn- chain-sets
  "The set of chain member sets over the stored facts under `anti_transitive` marks."
  [w]
  (let [facts (filter binary-tuple? (:facts w))]
    (into #{}
          (for [o facts
                :let [q (::f o) [a b] (::args o)]
                :when (= 2 (count (::args o)))
                P (mark-over w :anti-transitive q nil)
                :let [fs (specs-holding w P nil)
                      at (fn [x y] (keys (tuples-at w nil fs [x y])))]
                s (concat
                   (for [[s1 [[_ m]]] (tuples-at w nil fs [a nil])
                         s2 (at m b)]
                     (hash-set s1 s2 (:id o)))
                   (for [[s2 [[_ c]]] (tuples-at w nil fs [b nil])
                         cl (at a c)]
                     (hash-set (:id o) s2 cl))
                   (for [[s1 [[z _]]] (tuples-at w nil fs [nil a])
                         cl (at z b)]
                     (hash-set s1 (:id o) cl)))
                :when (< 1 (count s))]
            s))))

(defn- negates-sets
  "The `negates` nogood member sets over the stored facts, genl only."
  [w]
  (let [facts (:facts w)]
    (into #{}
          (for [o facts
                :let [q (::f o) args (::args o)]
                [_ R] (for [[pair _] (:negates w)
                            :let [[x y] (vec pair)]
                            [P R] [[x y] [y x]]
                            :when (contains? ((:up-at w) nil q) P)]
                        [P R])
                :let [partners (remove #{q} (specs-holding w R nil))
                      by-args (tuples-at w nil partners args)]
                h' (concat (keys by-args)
                           (when (contains? ((:up-at w) nil q) R) [nil]))]
            (if (nil? h') #{(:id o)} #{(:id o) h'})))))

(defn- live-members
  "`{key #{handle}}`: the members of each determinant a context sees together with a
  partner of another filler."
  [w]
  (let [det (det-kept (determinant-map w))
        seen? (fn [c1 c2]
                (or (nil? c1) (= c1 'CxUniverse)
                    (some #(contains? ((:cx-up w) %) c2) ((:cx-up w) c1))
                    (some #(contains? ((:cx-up w) %) c1) ((:cx-up w) c2))))]
    (into {}
          (keep (fn [[key g]]
                  (let [live (into #{}
                                   (keep (fn [[h [v cx]]]
                                           (when (some (fn [[h' [v' cx']]]
                                                         (and (not= h h') (not= v v') (seen? cx cx')))
                                                       g)
                                             h)))
                                   g)]
                    (when (seq live) [key live]))))
          det)))

;; ---- world generation and loading ------------------------------------------

(defn- pick [^java.util.Random rng coll] (nth (vec coll) (.nextInt rng (count coll))))
(defn- chance [^java.util.Random rng p] (< (.nextDouble rng) p))
(defn- strength
  "`:default` for every generated fact: a monotonic symbol collision merges and retires
  a spelling, which the merge tests cover apart from the generated worlds."
  [_rng]
  :default)

(defn- gen-world [^java.util.Random rng]
  (let [a-preds (vec (for [i (range 3)] (tu/fresh-term :predicate (str "relA" i))))
        b-preds (vec (for [i (range 3)] (tu/fresh-term :predicate (str "relB" i))))
        kind_t  (tu/fresh-term :type "kind_t")
        subA    (tu/fresh-term :predicate "subA")
        supA    (tu/fresh-term :predicate "supA")
        subB    (tu/fresh-term :predicate "subB")
        supB    (tu/fresh-term :predicate "supB")
        inds    (vec (for [i (range 4)] (tu/fresh-term :individual (str "Ind" i))))
        args    (into inds [1 2])
        ctxs    (vec (for [i (range 3)] (tu/fresh-term :context (str "CxO" i))))
        [c0 c1 c2] ctxs
        all-ctxs (conj ctxs 'CxUniverse)
        M       :monotonic
        wr      (fn [s c k] {:sentence s :context c :strength k})
        base
        (concat
         [(wr (list 'genlCx c0 'CxUniverse) 'CxUniverse M)
          (wr (list 'genlCx c1 c0) 'CxUniverse M)
          (wr (list 'genlCx c2 c0) 'CxUniverse M)]
         ;; group A: genl edges, functional / functionalInArg / anti_transitive / negates
         (for [i (range 2) :when (chance rng 0.75)]
           (wr (list 'genl (a-preds i) (a-preds (inc i))) (pick rng [c0 'CxUniverse]) M))
         [(wr (list 'functional (a-preds 0)) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'functionalInArg (a-preds 1) (inc (.nextInt rng 2))) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'functionalInArg kind_t 1) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'anti_transitive (a-preds 2)) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'negates (a-preds 0) (a-preds 1)) (pick rng [c0 'CxUniverse]) M)]
         ;; group B: genl and swap edges, asymmetric and anti_symmetric marks.  A swap
         ;; edge joins predicates no `genl` path relates, so no predicate is reachable at
         ;; both parities.
         (let [genl-b (for [i (range 2) :when (chance rng 0.7)]
                        [(b-preds i) (b-preds (inc i))])
               reach-b (closure-fn (reduce (fn [m [u v]] (update m u (fnil conj #{}) v)) {} genl-b))]
           (concat
            (for [[u v] genl-b]
              (wr (list 'genl u v) (pick rng [c0 'CxUniverse]) M))
            (for [i (range 3), j (range (inc i) 3)
                  :when (and (not (contains? (reach-b (b-preds i)) (b-preds j)))
                             (not (contains? (reach-b (b-preds j)) (b-preds i)))
                             (chance rng 0.4))]
              (wr (list (if (chance rng 0.5) 'genlInverse 'inverse) (b-preds i) (b-preds j))
                  (pick rng [c0 'CxUniverse]) M))))
         [(wr (list 'asymmetric (b-preds 0)) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'anti_symmetric (b-preds 1)) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'anti_symmetric (b-preds 2)) (pick rng [c0 'CxUniverse]) M)]
         ;; preservation on b-preds 0, with a general claim and a specific converse
         [(wr (list 'transitiveInArgInverse (b-preds 0) 1 'genl) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'transitiveInArgInverse (b-preds 0) 2 'genl) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'genl subA supA) (pick rng [c0 'CxUniverse]) M)
          (wr (list 'genl subB supB) (pick rng [c0 'CxUniverse]) M)
          (wr (list (b-preds 0) supA supB) (pick rng all-ctxs) :monotonic)
          (wr (list (b-preds 0) subB subA) (pick rng all-ctxs) :default)]
         ;; facts of group A (binary) and unary facts of kind_t
         (for [p a-preds, _ (range 4)]
           (wr (list p (pick rng args) (pick rng args)) (pick rng all-ctxs) (strength rng)))
         (for [_ (range 2)]
           (wr (list kind_t (pick rng inds)) (pick rng all-ctxs) (strength rng)))
         ;; facts of group B (binary), self tuples included
         (for [p b-preds, _ (range 5)]
           (wr (list p (pick rng args) (pick rng args)) (pick rng all-ctxs) (strength rng)))
         ;; facts of the preservation predicates, so the preservation reaches more claims
         (for [p [subA supA subB supB], _ (range 1)]
           (wr (list p (pick rng inds) (pick rng inds)) (pick rng all-ctxs) (strength rng))))
        writes (vec (tu/shuffled rng base))]
    {:a-preds a-preds :b-preds b-preds :kind-t kind_t
     :functors (into (vec (concat a-preds b-preds [kind_t subA supA subB supB]))
                     ['irreflexive 'anti_symmetric 'asymmetric 'functional 'functionalInArg
                      'anti_transitive 'negates 'genl 'genlInverse 'inverse 'genlCx
                      'transitiveInArg 'transitiveInArgInverse 'transitive
                      'equals 'sameAs 'rewriteOf])
     :contexts ctxs
     :all-contexts (vec (cons 'CxUniverse ctxs))
     :writes writes}))

(defonce ^:private space-counter (atom 0))

(defn- load-world!
  "Assert `order` into a fresh in-memory KB of its own, catching refusals, and answer
  `{:kb :space :refused}`."
  [_world order]
  (let [space [::tuple-oracle (swap! space-counter inc)]
        kb    (v/open-kb {:backend :memory :space space :recover? false})]
    (try
      {:kb kb :space space
       :refused (into []
                      (keep (fn [{:keys [sentence context strength]}]
                              (try (v/assert kb sentence context {:strength (or strength :default)})
                                   nil
                                   (catch clojure.lang.ExceptionInfo e
                                     {:sentence sentence :type (:type (ex-data e))}))))
                      order)}
      (catch Throwable t
        (try (v/close! kb) (finally (mem/drop-record-space! space) (mem/drop-index-space! space)))
        (throw t)))))

(defn- close-world! [{:keys [kb space]}]
  (try (some-> kb v/close!)
       (finally
         (when space
           (mem/drop-record-space! space)
           (mem/drop-index-space! space)))))

(defn- sample-orders [world rng]
  (let [ws (:writes world)]
    (if (<= (count ws) 1)
      [ws]
      [ws (tu/shuffled rng ws)])))

;; ---- comparisons -----------------------------------------------------------

(defn- compare-rows
  "The disagreements between the candidate index's rows and the definition over `w`."
  [kb w]
  (let [c @(reasoning/nogood-candidates kb)
        det (det-kept (determinant-map w))
        out (atom [])
        add (fn [reader expected actual]
              (when (not= expected actual)
                (swap! out conj {:reader reader :expected expected :actual actual})))]
    (add :converse (converse-handles w nil) (or (:converse c) #{}))
    (add :conv (converse-pairs w nil) (or (::tuple/conv c) #{}))
    (add :det det (or (::tuple/det c) {}))
    (add :chains (chain-sets w) (or (::tuple/chains c) #{}))
    (add :neg (negates-sets w) (or (::tuple/neg c) #{}))
    (add :live (live-members w) (or (::tuple/live c) {}))
    @out))

(defn- compare-found-for
  "The disagreements between `tuple/found-for` and the definition for every stored tuple."
  [kb w]
  (let [out  (atom [])
        uw   (decide/unscoped-closures (reasoning/taxonomy kb))
        det  (det-kept (determinant-map w))
        ch   (chain-sets w)
        ng   (negates-sets w)
        facts (:facts w)]
    (doseq [o facts
            :let [q (::f o) args (::args o)
                  h (:id o)
                  got (let [g (#'tuple/found-for kb uw {} h q args (:context o))]
                        (assoc g :neg (or (:neg g) #{})))
                  ;; the definition for this tuple
                  exp-det (into {}
                                (keep (fn [[key g]]
                                        (when (contains? g h)
                                          (let [mine (get g h)]
                                            [key (into {h mine}
                                                       (filter (fn [[h' _]] (not= h' h))) g)]))))
                                det)
                  exp-ch (into #{} (filter #(contains? % h)) ch)
                  exp-ng (into #{} (filter #(contains? % h)) ng)]
            :when (or (not= exp-det (:det got)) (not= exp-ch (:chains got))
                      (not= exp-ng (:neg got)))]
      (swap! out conj {:reader :found-for :input [h q args]
                       :expected {:det exp-det :chains exp-ch :neg exp-ng}
                       :actual got}))
    @out))

(defn- signed-route-def
  "The routes a mark `kind` gives over the functors `fs` under the signed closure: each
  marked `P` every functor reaches, with the key and the links (straight when a functor
  reaches `P` both ways)."
  [w kind fs]
  (for [P (keys (get (:props w) kind))
        :when (every? (fn [f] (some #(= P (first %)) (signed-mark-over w kind f nil))) fs)
        :let [links (into [] (keep (fn [f]
                                     (let [[straight swapped] ((:sup w) f)
                                           p (cond (contains? straight P) false
                                                   (contains? swapped P) true
                                                   :else nil)]
                                       (when (some? p)
                                         (when (or (not= f P) p)
                                           (if p [f P true] [f P]))))))
                          fs)]]
    {:keys #{[:prop kind P]} :links links}))

(defn- routes-def
  "The definition's routes for the nogood `ng` (`{:members ms :specs ss}`)."
  [w ng]
  (let [ms (:members ng)
        fs (into (sorted-set-by compare)
                 (keep (fn [h] (let [o (first (filter #(= h (:id %)) (:facts w)))]
                                 (when o (stored-functor o)))) ms))
        by   (fn [kind] (for [P (reduce (fn [acc f] (filter #(contains? ((:up w) f) %) acc))
                                        (mark-over w kind (first fs) nil) (rest fs))]
                          {:keys #{[:prop kind P]}
                           :links (into [] (comp (remove #(= P %)) (map #(vector % P))) fs)}))]
    (into []
          (mapcat
           (fn [spec]
             (case (first spec)
               :self (by :irreflexive)
               :chain (by :anti-transitive)
               :neg (let [[f1 f2] [(first fs) (last fs)]
                          up2 ((:up-at w) nil f2)]                (for [[pair _] (:negates w)
                                                                        :let [[x y] (vec pair)]
                                                                        [p r] [[x y] [y x]]
                                                                        :when (and (contains? ((:up-at w) nil f1) p) (contains? up2 r))]
                                                                    {:keys #{[:negates (hash-set p r)]}
                                                                     :links (into [] (comp (keep identity) (distinct))
                                                                                  [(when (not= f1 p) [f1 p])
                                                                                   (when (not= f2 r) [f2 r])])}))
               :conv (concat (signed-route-def w :asymmetric fs)
                             (when-not (converse-merges? w ms)
                               (signed-route-def w :anti-symmetric fs)))
               :det (let [[_ [P k n d]] spec
                          g (get (det-kept (determinant-map w)) [P k n d])
                          [h1 h2] (vec ms)
                          [v1 v2] (map #(first (get g %)) [h1 h2])
                          sym? (and (plain-symbol? v1) (plain-symbol? v2))
                          merge? (and sym? ((:mono? w) h1) ((:mono? w) h2))]
                      (when-not merge?
                        (for [mk (cond-> [[:functional-in-arg P n]] (= 2 k n)
                                         (conj [:prop :functional P]))]
                          {:keys #{mk}
                           :links (into [] (comp (remove #(= P %)) (map #(vector % P))) fs)}))))))
          (:specs ng))))

(defn- norm-route [{:keys [keys links]}]
  [(set keys) (set links)])

(defn- compare-routes
  "The disagreements between `tuple/routes` and the definition for every nogood the index
  holds."
  [kb w]
  (let [c   @(reasoning/nogood-candidates kb)
        tax (reasoning/taxonomy kb)
        uw  (decide/unscoped-closures tax)
        hs  (tuple/members kb uw c)
        ngs (->> hs
                 (mapcat #(tuple/nogoods-holding kb c [%]))
                 (reduce (fn [m ng] (assoc m [(:members ng) (:specs ng)] ng)) {})
                 vals)
        out (atom [])]
    (doseq [ng ngs]
      (let [got (into #{} (map norm-route)
                      (tuple/routes kb uw c ng (constantly false) (constantly true)
                                    (fn [a b h o]
                                      (checks/collision-merges?
                                       kb :converse {:a a :b b :h h :o o}))))
            exp (into #{} (map norm-route) (routes-def w ng))]
        (when (not= exp got)
          (swap! out conj {:reader :routes :input [(:members ng) (:specs ng)]
                           :expected exp :actual got}))))
    @out))

(defn- kind-def
  "The kind a nogood `ng` reports under: the first in keyword order among its specs'
  kinds."
  [w ng]
  (let [fs (into #{} (keep (fn [h] (let [o (first (filter #(= h (:id %)) (:facts w)))]
                                     (when o (stored-functor o))))) (:members ng))
        has? (fn [kind] (boolean (seq (reduce (fn [acc f] (filter #(contains? ((:up w) f) %) acc))
                                              (mark-over w kind (first fs) nil) (rest fs)))))
        has-signed? (fn [kind] (boolean (seq (reduce (fn [acc f]
                                                       (filter (fn [P]
                                                                 (some #(= P (first %))
                                                                       (signed-mark-over w kind f nil)))
                                                               acc))
                                                     (keys (get (:props w) kind)) fs))))]
    (first
     (sort
      (keep (fn [spec]
              (case (first spec)
                :self  (when (has? :irreflexive) :irreflexive)
                :chain (when (has? :anti-transitive) :anti-transitive)
                :det   :functional
                :neg   :negates
                :conv  (cond (has-signed? :anti-symmetric) :anti-symmetric
                             (has-signed? :asymmetric) :asymmetric)))
            (:specs ng))))))

(defn- compare-kind
  [kb w]
  (let [c   @(reasoning/nogood-candidates kb)
        uw  (decide/unscoped-closures (reasoning/taxonomy kb))
        hs  (tuple/members kb uw c)
        ngs (->> hs
                 (mapcat #(tuple/nogoods-holding kb c [%]))
                 (reduce (fn [m ng] (assoc m [(:members ng) (:specs ng)] ng)) {})
                 vals)
        out (atom [])]
    (doseq [ng ngs]
      (let [exp (kind-def w ng)
            got (tuple/kind-of kb c (:members ng))]
        (when (not= exp got)
          (swap! out conj {:reader :kind-of :input [(:members ng) (:specs ng)]
                           :expected exp :actual got}))))
    @out))

(defn- equality-adj
  "`{term #{term}}` from the stored equality facts believed and visible at `c`."
  [w c]
  (let [eqs (filter #(and (contains? #{'equals 'sameAs 'rewriteOf} (stored-functor %))
                          ((:in? w) (:id %))
                          (vis? w c (:context %)))
                    (:facts w))]
    (reduce (fn [m o]
              (let [f (::f o) [a b] (::args o)]
                (if (and (= 'rewriteOf f) (plain-symbol? a) (plain-symbol? b))
                  m
                  (if (and (plain-symbol? a) (plain-symbol? b))
                    (-> m (update a (fnil conj #{}) b) (update b (fnil conj #{}) a))
                    m))))
            {} eqs)))

(defn- same-class-def
  "Are `a` and `b` one class at `c` over the equality facts, or one symbol?"
  [w c a b]
  (or (= a b)
      (contains? ((closure-fn (equality-adj w c)) a) b)))

(defn- compare-exempt
  [kb w]
  (let [c   @(reasoning/nogood-candidates kb)
        tax (reasoning/taxonomy kb)
        uw  (decide/unscoped-closures tax)
        hs  (tuple/members kb uw c)
        ngs (->> hs
                 (mapcat #(tuple/nogoods-holding kb c [%]))
                 (reduce (fn [m ng] (assoc m [(:members ng) (:specs ng)] ng)) {})
                 vals)
        out (atom [])
        det (det-kept (determinant-map w))]
    (doseq [ng ngs
            :when (some #(= :det (first %)) (:specs ng))
            ctx (:all-contexts w)
            :let [up (tax/context-up tax ctx)
                  hid nil
                  got (tuple/exempt-at? kb c (:members ng) up hid)
                  [h1 h2] (vec (:members ng))
                  exp (boolean
                       (some (fn [spec]
                               (let [[_ key] spec
                                     g (get det key)
                                     v1 (first (get g h1))
                                     v2 (first (get g h2))]
                                 (and (not= v1 v2) (plain-symbol? v1) (plain-symbol? v2)
                                      (same-class-def w ctx v1 v2))))
                             (filter #(= :det (first %)) (:specs ng))))]]
      (when (not= exp got)
        (swap! out conj {:reader :exempt-at? :input [(:members ng) ctx]
                         :expected exp :actual got})))
    @out))

(defn- functional-clash-def
  "The definition's `[handle value via n]` rows for the sentence `sentence` at `c`."
  [w sentence c]
  (let [[q args] (ground-fact {:sentence sentence})
        k (count args)]
    (when (and (plain-symbol? q) (pos? k))
      (let [marks (concat
                   (when (= 2 k) (for [P (mark-over w :functional q c)] [P 2]))
                   (for [[P n] (fia-over w q c)
                         :when (<= n k)]
                     [P n]))
            rows (for [[P n] marks
                       :let [b (nth args (dec n))
                             straight (first ((:sdown-at w) c P))]
                       o (:facts w)
                       :let [r (::f o) os (::args o)]
                       :when (and (in-scope? w c o)
                                  (contains? straight r)
                                  (= (count os) k)
                                  (every? true? (map (fn [i x y] (or (= i (dec n)) (= x y)))
                                                     (range k) args os)))
                       :let [v (nth os (dec n))]
                       :when (not= v b)]
                   [(:id o) v P n])
            by-key (reduce (fn [m [h v P n :as row]]
                             (let [k [h v n]]
                               (if (contains? m k)
                                 (if (neg? (compare (str P) (str (nth (get m k) 2)))) (assoc m k row) m)
                                 (assoc m k row))))
                           {} rows)]
        (set (vals by-key))))))

(defn- compare-functional-clashes
  [kb w]
  (let [sents (distinct (map :sentence (:facts w)))
        out (atom [])]
    (doseq [s sents
            c (:all-contexts w)
            :let [got (set (checks/functional-clashes kb s c))
                  exp (functional-clash-def w s c)]]
      (when (not= exp got)
        (swap! out conj {:reader :functional-clashes :input [s c]
                         :expected exp :actual got})))
    @out))

(defn- antisymmetric-converses-def
  "The definition's `[handle via]` pairs for the sentence `sentence` at `c` under
  `anti_symmetric` marks."
  [w sentence c]
  (let [[q args] (ground-fact {:sentence sentence})]
    (when (and (plain-symbol? q) (= 2 (count args)))
      (let [[a b] args]
        (for [[P parity] (signed-mark-over w :anti-symmetric q c)
              :let [[x y] (if parity [a b] [b a])]
              :when (not= x y)
              o (:facts w)
              :when (and (in-scope? w c o)
                         (match-claim? w P x y o c))]
          [(:id o) P])))))

(defn- compare-antisymmetric
  [kb w]
  (let [sents (distinct (keep (fn [o]
                                (let [f (::f o) [a b] (::args o)]
                                  (when (and (plain-symbol? f) (not= a b)) (:sentence o))))
                              (:facts w)))
        out (atom [])]
    (doseq [s sents
            c (:all-contexts w)
            :let [got (set (checks/antisymmetric-converses kb s c))
                  exp (let [rows (antisymmetric-converses-def w s c)
                            by (reduce (fn [m [h P]]
                                         (if (contains? m h)
                                           (if (neg? (compare (str P) (str (get m h))))
                                             (assoc m h P) m)
                                           (assoc m h P)))
                                       {} rows)]
                        (into #{} (map (fn [[h P]] [h P])) by))]]
      (when (not= exp got)
        (swap! out conj {:reader :antisymmetric-converses :input [s c]
                         :expected exp :actual got})))
    @out))

(defn- preserved-claims-def
  "The known-true preserved claims reaching the converse `goal` `(P x y)` at `c`, as
  `{:handle :sentence :context :reading}`: a stored monotonic claim whose genl-up tuple
  covers `[x y]` at every position, matching the goal through `P`'s signed closure, and
  stated at another tuple.  The preservation declaration is `transitiveInArgInverse` on
  `(first goal)` for positions 1 and 2."
  [w goal c]
  (let [[P x y] goal
        decls (filter #(and (= 'transitiveInArgInverse (stored-functor %))
                            (= P (second (:sentence %)))
                            (contains? #{1 2} (nth (:sentence %) 2))
                            (in-scope? w c %))
                      (:facts w))
        decl-of (fn [n] (first (filter #(= n (nth (:sentence %) 2)) decls)))
        [straight swapped] ((:sdown-at w) c P)]
    (when (and (decl-of 1) (decl-of 2))
      (for [o (:facts w)
            :let [r (::f o) [s t] (::args o)]
            :when (and (in-scope? w c o)
                       ((:mono? w) (:id o))
                       (or (and (contains? straight r)
                                (not= [s t] [x y])
                                (contains? ((:up-at w) c x) s) (contains? ((:up-at w) c y) t))
                           (and (contains? swapped r)
                                (not= [t s] [x y])
                                (contains? ((:up-at w) c y) s) (contains? ((:up-at w) c x) t))))]
        (let [dh1 (:id (decl-of 1)) dh2 (:id (decl-of 2))
              edges (fn [lo hi]
                      (for [f (:facts w)
                            :when (and (= 'genl (stored-functor f)) (in-scope? w c f))
                            :let [[_ u v] (:sentence f)]
                            :when (and (contains? ((:up-at w) c lo) u)
                                       (contains? ((:up-at w) c v) hi)
                                       (contains? ((:up-at w) c u) hi))]
                        (:id f)))]
          {:handle (:id o) :sentence (:sentence o) :context (:context o)
           :tuple (if (contains? straight r) [s t] [t s])
           :reading (into #{} (concat [dh1 dh2] (edges x s) (edges y t)))})))))

(defn- asymmetry-violations-def
  "The definition's violations for the ground binary sentence `sentence` at `c`, as
  `[pred opposing-handle (set via) known-true?]` tuples: per marked predicate, the
  strongest opposing claim per stored tuple, deduped on the handle, as
  `inherit/surviving` and `checks/asymmetry-problems` keep them."
  [w sentence c]
  (let [[q args] (ground-fact {:sentence sentence})]
    (when (and (plain-symbol? q) (= 2 (count args)))
      (let [[a b] args
            self sentence
            all (for [[P parity] (signed-mark-over w :asymmetric q c)
                      :let [[x y] (if parity [a b] [b a])
                            goal (list P x y)
                            direct (for [cl (matching-claims w P x y c (:facts w))]
                                     (assoc cl :group [x y] :preserved? false
                                            :class (or ((:class w) (:handle cl)) :default)))
                            preserved (for [cl (preserved-claims-def w goal c)]
                                        (assoc cl :group (:tuple cl) :preserved? true
                                               :class :monotonic))
                            winners (->> (concat direct preserved)
                                         (group-by :group)
                                         (map (fn [[_ cs]]
                                                (first (sort-by
                                                        (juxt #(- (if (= :monotonic (:class %)) 2 1))
                                                              #(str (:context %))
                                                              #(pr-str (:sentence %)))
                                                        compare cs))))
                                         (remove #(and (= self (:sentence %)) (= c (:context %)))))]]
                  [P winners])
            picked (reduce (fn [acc [P cl]]
                             (if (some #(= (:handle (second %)) (:handle cl)) acc)
                               acc
                               (conj acc [P cl])))
                           []
                           (sort-by (fn [[P cl]]
                                      [(- (if (= :monotonic (:class cl)) 2 1))
                                       (str (:context cl))
                                       (pr-str (:sentence cl))
                                       (str P)])
                                    compare
                                    (for [[P winners] all, cl winners] [P cl])))]
        (set (for [[P cl] picked]
               [P (:handle cl) (if (:preserved? cl) (:reading cl) #{})
                (= :monotonic (:class cl))]))))))

(defn- compare-asymmetry
  [kb w]
  (let [sents (distinct (keep (fn [o] (when (binary-tuple? o) (:sentence o))) (:facts w)))
        out (atom [])]
    (doseq [s sents
            c (:all-contexts w)
            :let [got (into #{} (map (fn [v] [(:pred v) (:opposing-handle v)
                                              (set (:via v))
                                              (boolean (re-find #"is known true" (:message v)))]))
                            (#'checks/asymmetry-problems kb s c))
                  exp (asymmetry-violations-def w s c)]]
      (when (not= exp got)
        (swap! out conj {:reader :asymmetry-problems :input [s c]
                         :expected exp :actual got})))
    @out))

(defn- antitransitivity-def
  "The definition's violations for the ground binary sentence `sentence` at `c`, as
  `[pred (set opposing-handles) (set chain)]`."
  [w sentence c]
  (let [[q args] (ground-fact {:sentence sentence})]
    (when (and (plain-symbol? q) (= 2 (count args)))
      (let [[a b] args
            sent-of (fn [h] (:sentence (first (filter #(= h (:id %)) (:facts w)))))
            self? (fn [h]
                    (let [o (first (filter #(= h (:id %)) (:facts w)))]
                      (and o (= sentence (:sentence o)) (= c (:context o)))))]
        (set
         (for [P (mark-over w :anti-transitive q c)
               :let [fs (specs-holding w P c)
                     at (fn [x y] (keys (tuples-at w c fs [x y])))]
               [steps chain] (concat
                              (for [[s1 [[_ m]]] (tuples-at w c fs [a nil])
                                    s2 (at m b)]
                                [[s1 s2 nil] [(sent-of s1) (sent-of s2) sentence]])
                              (for [[s2 [[_ cc]]] (tuples-at w c fs [b nil])
                                    cl (at a cc)]
                                [[nil s2 cl] [sentence (sent-of s2) (sent-of cl)]])
                              (for [[s1 [[z _]]] (tuples-at w c fs [nil a])
                                    cl (at z b)]
                                [[s1 nil cl] [(sent-of s1) sentence (sent-of cl)]]))
               :let [hs (remove #(or (nil? %) (self? %)) steps)]
               :when (seq hs)]
           [P (set hs) (set chain)]))))))

(defn- compare-antitransitivity
  [kb w]
  (let [sents (distinct (keep (fn [o] (when (binary-tuple? o) (:sentence o))) (:facts w)))
        out (atom [])]
    (doseq [s sents
            c (:all-contexts w)
            :let [got (into #{} (map (fn [v] [(:pred v)
                                              (set (:opposing-handles v))
                                              (set (:chain v))]))
                            (#'checks/antitransitivity-problems kb s c))
                  exp (set (antitransitivity-def w s c))]]
      (when (not= exp got)
        (swap! out conj {:reader :antitransitivity-problems :input [s c]
                         :expected exp :actual got})))
    @out))

(defn- negates-prover-def
  "Does `(not (Q args))` hold at `c` by the stored definition: `Q` below both sides of a
  `negates` declaration visible at `c`, or a believed visible stored tuple of the other
  side on the same arguments."
  [w sentence c]
  (let [[Q args] (ground-fact {:sentence sentence})
        up ((:up-at w) c Q)]
    (boolean
     (when (plain-symbol? Q)
       (some (fn [[_ R]]
               (or (contains? up R)
                   (some (fn [o]
                           (let [r (::f o) os (::args o)]
                             (and (= os args)
                                  (contains? ((:up-at w) c r) R)
                                  (in-scope? w c o))))
                         (:facts w))))
             (for [[pair hs] (:negates w)
                   :when (some #(v/believed? (:kb w) % c) hs)
                   :let [[x y] (vec pair)]
                   [P R] [[x y] [y x]]
                   :when (contains? up P)]
               [P R]))))))

(defn- compare-negates-prover
  [kb w]
  (let [sents (distinct (keep (fn [o] (let [f (::f o) args (::args o)]
                                        (when (and (plain-symbol? f) (pos? (count args)))
                                          (:sentence o))))
                              (:facts w)))
        out (atom [])]
    (doseq [s sents
            c (:all-contexts w)
            :let [goal (list 'not s)
                  pv (provers/->NegatesProver)
                  got (boolean (and (pv/applicable? pv kb goal c)
                                    (seq (pv/solve pv kb goal c))))
                  exp (negates-prover-def w s c)]]
      (when (not= exp got)
        (swap! out conj {:reader :negates-prover :input [s c]
                         :expected exp :actual got})))
    @out))

(defn- merge-def
  "The definition's merged symbol pairs: a functional or functionalInArg collision of two
  monotonic symbol fillers, or an `anti_symmetric` converse pair of two monotonic symbol
  arguments, both members believed at `c`."
  [w c]
  (let [facts (filter #(in-scope? w c %) (:facts w))
        fm (for [o facts
                 :let [q (::f o) args (::args o) k (count args)]
                 :when (pos? k)
                 [P n] (concat
                        (when (= 2 k) (for [P (mark-over w :functional q c)] [P 2]))
                        (for [[P n] (fia-over w q c)
                              :when (<= n k)]
                          [P n]))
                 :let [b (nth args (dec n))
                       straight (first ((:sdown-at w) c P))]
                 o2 facts
                 :let [r (::f o2) os (::args o2)]
                 :when (and (contains? straight r)
                            (= (count os) k)
                            (every? true? (map (fn [i x y] (or (= i (dec n)) (= x y)))
                                               (range k) args os)))
                 :let [v1 (nth os (dec n))]
                 :when (and (not= v1 b)
                            (plain-symbol? v1) (plain-symbol? b)
                            ((:mono? w) (:id o)) ((:mono? w) (:id o2)))]
             #{v1 b})
        cm (for [pair (converse-pairs w c)
                 :let [os (filter #(contains? pair (:id %)) facts)
                       h (first os)]
                 :when (and (converse-merges? w pair)
                            h
                            (some #(= :anti-symmetric (first %)) (converse-readings w h c))
                            (let [args (::args h)]
                              (and (= 2 (count args)) (every? plain-symbol? args))))]
             (set (::args h)))]
    (reduce (fn [uf [a b]]
              (if (and (some? a) (some? b) (not= a b))
                (let [ra (first (filter #(contains? % a) uf))
                      rb (first (filter #(contains? % b) uf))]
                  (cond
                    (and ra rb) (conj (disj uf ra rb) (into ra rb))
                    ra (conj (disj uf ra) (conj ra b))
                    rb (conj (disj uf rb) (conj rb a))
                    :else (conj uf #{a b})))
                uf))
            #{}
            (map vec (concat fm cm)))))

(defn- compare-merges
  [kb w]
  (let [syms (into #{} (comp (filter #(every? plain-symbol? (::args %)))
                             (mapcat ::args))
                   (:facts w))
        out (atom [])]
    (doseq [c (:all-contexts w)
            :let [uf (merge-def w c)
                  rep (fn [x] (or (first (filter #(contains? % x) uf)) #{x}))
                  got (fn [a b] (boolean (v/same-class? kb a b c)))]]
      (doseq [a syms, b syms :when (neg? (compare (str a) (str b)))]
        (let [exp (boolean (= (rep a) (rep b)))
              g (got a b)]
          (when (not= exp g)
            (swap! out conj {:reader :merges :input [a b c]
                             :expected exp :actual g})))))
    @out))

(defn- compare-collision-merges
  "The disagreements between `checks/collision-merges? :converse` and the definition for
  every stored converse pair, in each member's argument order."
  [kb w]
  (let [out (atom [])
        by  (into {} (map (fn [o] [(:id o) o])) (:facts w))]
    (doseq [ms (converse-pairs w nil)
            h ms
            :let [o (first (remove #(= h %) ms))
                  oh (::args (get by h))]
            :when (and o (= 2 (count oh)))]
      (let [[a b] oh
            exp (and (plain-symbol? a) (plain-symbol? b)
                     ((:mono? w) h) ((:mono? w) o))
            got (boolean (checks/collision-merges?
                          kb :converse {:a a :b b :h h :o o}))]
        (when (not= exp got)
          (swap! out conj {:reader :collision-merges :input [:converse h o]
                           :expected exp :actual got}))))
    @out))

(defn- compare-world
  [kb world]
  (let [w (stored-world kb (:functors world) (:contexts world))]
    (vec (concat (compare-rows kb w)
                 (compare-found-for kb w)
                 (compare-routes kb w)
                 (compare-kind kb w)
                 (compare-exempt kb w)
                 (compare-collision-merges kb w)
                 (compare-functional-clashes kb w)
                 (compare-antisymmetric kb w)
                 (compare-asymmetry kb w)
                 (compare-antitransitivity kb w)
                 (compare-negates-prover kb w)
                 (compare-merges kb w)))))

(defn- world-stats
  "What the definition finds in the world `kb`, so a test can assert the worlds reach
  each reader."
  [kb world]
  (let [w (stored-world kb (:functors world) (:contexts world))
        sents (distinct (keep #(:sentence %) (:facts w)))
        cs (:all-contexts w)]
    {:conv (count (converse-pairs w nil))
     :det (count (det-kept (determinant-map w)))
     :chains (count (chain-sets w))
     :neg (count (negates-sets w))
     :fclash (reduce + (for [s sents, c cs] (count (functional-clash-def w s c))))
     :asymconv (reduce + (for [s sents, c cs] (count (antisymmetric-converses-def w s c))))
     :asym (reduce + (for [s sents, c cs] (count (asymmetry-violations-def w s c))))
     :antitr (reduce + (for [s sents, c cs] (count (antitransitivity-def w s c))))}))

(defn- sweep
  [seed n]
  (let [rng  (java.util.Random. (long seed))
        ds   (atom [])
        seen (atom {})]
    (dotimes [_ n]
      (let [world (gen-world rng)]
        (doseq [order (sample-orders world rng)]
          (let [loaded (load-world! world order)]
            (try
              (swap! ds into (compare-world (:kb loaded) world))
              (swap! seen #(merge-with + % (world-stats (:kb loaded) world)))
              (finally (close-world! loaded)))))))
    {:disagreements (vec (take 40 @ds))
     :seen @seen}))

(deftest ^:slow the-tuple-readers-agree-with-the-definition-over-generated-worlds
  (let [{:keys [disagreements seen]} (sweep 20261223 30)]
    (is (empty? disagreements) (pr-str (take 4 disagreements)))
    (is (every? pos? (vals seen)) (pr-str seen))))

(deftest the-tuple-readers-agree-with-the-definition-sampled
  (let [{:keys [disagreements seen]} (sweep 20261223 3)]
    (is (empty? disagreements) (pr-str (take 4 disagreements)))
    (is (every? pos? (vals seen)) (pr-str seen))))

;; ---- directed witnesses ----------------------------------------------------

(deftest a-default-preserved-converse-is-no-asymmetry-violation
  ;; A default general claim preserved to the converse of a default specific claim is
  ;; undercut, so `checks/asymmetry-problems` reports nothing and `try-assert` stores the
  ;; second.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p sub_a sup_a sub_b sup_b]
      (doseq [s [(list 'asymmetric p)
                 (list 'transitiveInArgInverse p 1 'genl)
                 (list 'transitiveInArgInverse p 2 'genl)
                 (list 'genl sub_a sup_a)
                 (list 'genl sub_b sup_b)
                 (list p sup_a sup_b)]]
        (v/assert kb s 'CxUniverse))
      (is (nil? (#'checks/asymmetry-problems kb (list p sub_b sub_a) 'CxUniverse)))
      (is (integer? (v/try-assert kb (list p sub_b sub_a) 'CxUniverse)))
      (is (v/ask? kb (list p sub_b sub_a) 'CxUniverse)))))

(deftest a-preserved-converse-under-a-super-predicates-mark-is-a-violation
  ;; The preservation declaration is on the sentence's predicate and the asymmetric mark
  ;; on its super-predicate: the known-true preserved claim reaches the converse.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [touches nudges dogx chix Fido]
      (doseq [s [(list 'asymmetric touches)
                 (list 'genl nudges touches)
                 (list 'transitiveInArgInverse nudges 1 'genl)
                 (list 'genl chix dogx)
                 (list nudges dogx Fido)]]
        (v/assert kb s 'CxUniverse {:strength :monotonic}))
      (let [p (first (#'checks/asymmetry-problems kb (list nudges Fido chix) 'CxUniverse))
            via (set (:via p))]
        (is (= :asymmetric (:type p)))
        (is (= touches (:pred p)))
        (is (= (list nudges dogx Fido) (:opposing p)))
        (is (= #{(v/handle-of kb (list 'transitiveInArgInverse nudges 1 'genl) 'CxUniverse)
                 (v/handle-of kb (list 'genl chix dogx) 'CxUniverse)}
               via))
        (is (= (into [(:opposing-handle p)] (:via p)) (:opposing-handles p)))
        (is (= :monotonic (:class (inherit/converse-claim kb (list nudges Fido chix) 'CxUniverse)))))
      (is (= :definitional-clash
             (try (v/try-assert kb (list nudges Fido chix) 'CxUniverse)
                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))))

(deftest a-converse-under-a-swap-edge-is-a-paired-conflict
  ;; `(genlInverse r p)` makes `(r a b)` a claim of `(p b a)`, the converse of `(p a b)`;
  ;; `(inverse p q)` makes `(q a b)` the same.  Both are paired by the index and placed.
  (doseq [edge-form ['genlInverse 'inverse]]
    (tu/with-neutral-kb [kb tu/fresh]
      (tu/with-terms [p r Ann Bob]
        (v/assert kb (list 'asymmetric p) 'CxUniverse)
        (v/assert kb (list edge-form r p) 'CxUniverse)
        (v/assert kb (list r Ann Bob) 'CxUniverse)
        (v/assert kb (list p Ann Bob) 'CxUniverse)
        (let [hs #{(v/handle-of kb (list r Ann Bob) 'CxUniverse)
                   (v/handle-of kb (list p Ann Bob) 'CxUniverse)}]
          (is (= hs (set (:converse @(reasoning/nogood-candidates kb)))))
          (is (= [:asymmetric] (mapv :kind (v/contradictions kb))))
          (is (= [hs] (mapv :nogood (v/contradictions kb)))))))))

(deftest negates-prover-answers-from-a-derived-tuple-the-index-pairs-no-nogood
  ;; Known divergence: `provers/NegatesProver` answers from a negating tuple a
  ;; `(transitive R)` chain derives, while `tuple/negates-sets` reads stored tuples and
  ;; the settle places no `:neg` nogood.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p r Ann Mid Cam]
      (doseq [s [(list 'negates p r) (list 'transitive r) (list r Ann Mid)
                 (list r Mid Cam) (list p Ann Cam)]]
        (v/assert kb s 'CxUniverse))
      (is (v/ask? kb (list 'not (list p Ann Cam)) 'CxUniverse))
      (is (empty? (v/contradictions kb)))
      (let [h (v/handle-of kb (list p Ann Cam) 'CxUniverse)]
        (is (not (contains? (::tuple/neg @(reasoning/nogood-candidates kb))
                            #{h (v/handle-of kb (list r Ann Cam) 'CxUniverse)})))))))

(deftest asymmetric-converse-pair-of-monotonic-symbols-is-a-conflict-not-a-merge
  ;; Known divergence from the definition's wording: an `asymmetric` pair never merges
  ;; (`special/derive-antisymmetric-equalities` requires `anti_symmetric`), and the
  ;; `:asymmetric` route convicts it; an `anti_symmetric` pair of the same shape merges.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p Ann Bob]
      (v/assert kb (list 'asymmetric p) 'CxUniverse)
      (v/assert kb (list p Ann Bob) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list p Bob Ann) 'CxUniverse {:strength :monotonic})
      (is (not (v/same-class? kb Ann Bob 'CxUniverse)))
      (is (= [:asymmetric] (mapv :kind (v/conflicts kb))))))
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p Ann Bob]
      (v/assert kb (list 'anti_symmetric p) 'CxUniverse)
      (v/assert kb (list p Ann Bob) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list p Bob Ann) 'CxUniverse {:strength :monotonic})
      (is (v/same-class? kb Ann Bob 'CxUniverse))
      (is (empty? (v/conflicts kb))))))

(deftest a-swapped-filler-is-a-functional-clash-the-index-does-not-pair
  ;; Known divergence: `checks/functional-clashes` reads a filler through the signed fan
  ;; and finds `(r c a)` under `(genlInverse r p)` as a filler of `(p a c)`, while
  ;; `tuple/found-for` reads `genl` specs only and the index pairs no determinant.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p r Ann Bob Cam]
      (v/assert kb (list 'functional p) 'CxUniverse)
      (v/assert kb (list 'genlInverse r p) 'CxUniverse)
      (v/assert kb (list r Cam Ann) 'CxUniverse)
      (is (= [[(v/handle-of kb (list r Cam Ann) 'CxUniverse) Cam p 2]]
             (vec (checks/functional-clashes kb (list p Ann Bob) 'CxUniverse))))
      (v/assert kb (list p Ann Bob) 'CxUniverse)
      (is (empty? (v/contradictions kb)))
      (is (empty? (:det (#'tuple/found-for kb (decide/unscoped-closures (reasoning/taxonomy kb))
                                           {} (v/handle-of kb (list p Ann Bob) 'CxUniverse)
                                           p [Ann Bob] 'CxUniverse)))))))

(deftest an-antisymmetric-swap-edge-pair-merges-in-every-arrival-order
  ;; `(genlInverse r sub)` makes `(r a b)` a claim of `(sub b a)`.  With `(genl sub
  ;; super)` and `(anti_symmetric super)`, the monotonic pair `(r A B)` / `(r B A)`
  ;; merges in every arrival order, including the edge last over stored swapped facts.
  (tu/with-terms [super sub r Ann Bob]
    (let [writes [(list 'anti_symmetric super)
                  (list 'genlInverse r sub)
                  (list r Ann Bob)
                  (list r Bob Ann)
                  (list 'genl sub super)]]
      (doseq [order (tu/permutations writes)]
        (let [kb (tu/engine-space-kb)]
          (try
            (doseq [s order]
              (v/assert kb s 'CxUniverse {:strength :monotonic}))
            (is (v/same-class? kb Ann Bob 'CxUniverse) (pr-str order))
            (finally (v/close! kb))))))))

(deftest monotonic-symbol-collisions-derive-the-equality
  ;; The merge decision: a functional collision and an `anti_symmetric` converse pair of
  ;; two monotonic symbols merge the symbols.
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [p Tom Ann Bob]
      (v/assert kb (list 'functional p) 'CxUniverse)
      (v/assert kb (list p Tom Ann) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list p Tom Bob) 'CxUniverse {:strength :monotonic})
      (is (v/same-class? kb Ann Bob 'CxUniverse))
      (is (empty? (v/conflicts kb))))))
