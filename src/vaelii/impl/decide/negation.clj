;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.decide.negation
  "The negation family: a stored `(not B)` and a stored `B` whose contexts have a common
  descendant, placed there as a nogood (`chain/place-negations!`).  The bodies stored in
  both polarities and their members are an index family (`reads/as-stored-opposed-…`).
  See docs/nmtms.md, \"A nogood placed as a conclusion\"."
  (:require [vaelii.impl.caches :as caches]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

(defn- body-of
  "The body a fact sentence keys its polarity under: `s` with one leading `not` removed."
  [s]
  (if (sx/negation? s) (second s) s))

(defn- polarity-handles
  "`[neg pos]`, the handles of body `b`'s stored denials and of its stored positive facts,
  each a set, while `b` is stored in both polarities; two empty sets when it is not.  The
  members are the index family's, split by the `[:false b]` leaves."
  [kb b]
  (let [idx (:index kb)
        ms  (reads/as-stored-opposed-members-global idx b)]
    (if (empty? ms)
      [#{} #{}]
      (let [neg (into #{} (filter #(contains? ms %))
                      (reads/as-stored-at-path idx [:false (sx/canon b) '?c]))]
        [neg (into #{} (remove neg) ms)]))))

(defn bodies-of
  "The bodies stored in both polarities among the bodies of the facts of the handles
  `hs`: a record read per handle and a membership read per body."
  [kb hs]
  (let [recs (:records kb)
        idx  (:index kb)]
    (into #{} (filter #(reads/stored-opposed? idx %))
          (into #{} (comp (keep #(p/get-sentex recs %))
                          (filter #(nil? (:antecedent %)))
                          (map (comp body-of :sentence))
                          (filter seq?))
                hs))))

(defn pairs
  "Each `[n p]` pair of a stored `(not B)` and a stored `B` over the bodies `bs`, read off
  the index."
  [kb bs]
  (for [b bs
        :let [[neg pos] (polarity-handles kb b)]
        n neg
        q pos]
    [n q]))

(defn disjoint-denial
  "`[a b]` for the fact `sx` when it is the denial `(not (disjoint a b))` of a separation
  over two distinct plain symbols, in content order, else nil."
  [sx]
  (when (nil? (:antecedent sx))
    (let [s (:sentence sx)]
      (when (and (seq? s) (sx/negation? s) (= 2 (count s)))
        (let [b (second s)]
          (when (and (seq? b) (= 3 (count b)) (= 'disjoint (first b)))
            (let [[_ a c] b]
              (when (and (sx/plain-symbol? a) (sx/plain-symbol? c) (not= a c))
                (if (neg? (compare a c)) [a c] [c a])))))))))

(defn- declared-ends
  "The types at or below which a move of the fact `sx` can change a separation: the
  arguments of a stated `disjoint`, and the lower ends of the `genl` edges it installs."
  [sx]
  (when (nil? (:antecedent sx))
    (let [s (:sentence sx)]
      (when (seq? s)
        (if (and (= 'disjoint (first s)) (= 3 (count s)))
          (let [[_ a b] s]
            (when (and (sx/plain-symbol? a) (sx/plain-symbol? b)) #{a b}))
          (when-let [es (seq (tax/installed-edges s))]
            (into #{} (keep (fn [[sub _]] (when (sx/plain-symbol? sub) sub))) es)))))))

(defn- denial-pairs-of-handles
  "The separation-denial pairs of the facts among the handles `hs`."
  [kb hs]
  (let [recs (:records kb)]
    (into #{} (keep (fn [h] (some-> (p/get-sentex recs h) disjoint-denial))) hs)))

(defn derived-separation-members?
  "Is `ms` a member set the derived-separation check places: a stored denial of a
  `disjoint` beside stored `disjoint`, cover or `genl` facts, or handles no longer
  stored, and not an opposed stored pair `(not B)` beside `B`?"
  [kb ms]
  (let [recs   (:records kb)
        sxs    (mapv #(p/get-sentex recs %) ms)
        denied (filter #(and % (disjoint-denial %)) sxs)
        others (remove #(and % (disjoint-denial %)) sxs)]
    (boolean
     (and (seq denied)
          (every? (fn [sx] (or (nil? sx)
                               (contains? '#{disjoint genl covering separating partition}
                                          (first (:sentence sx)))))
                  others)
          (not (and (= 2 (count ms)) (every? some? sxs)
                    (let [[a b] (map :sentence sxs)]
                      (or (= a (sx/negate b)) (= b (sx/negate a))))))))))

(defn- index-pair
  "`c` with `pair` added to `::dden-types` under each of its types."
  [c pair]
  (reduce (fn [c t] (update-in c [::dden-types t] (fnil conj #{}) pair)) c pair))

(defn- unindex-pair
  "`c` with `pair` removed from `::dden-types` under each of its types, dropping an
  emptied type."
  [c pair]
  (reduce (fn [c t]
            (let [ps (disj (get-in c [::dden-types t] #{}) pair)]
              (if (seq ps)
                (assoc-in c [::dden-types t] ps)
                (update c ::dden-types dissoc t))))
          c pair))

(defn- pair-types
  "The `::dden-types` map for the denial pairs `dd`."
  [dd]
  (reduce (fn [m [pair _]]
            (reduce (fn [m t] (update m t (fnil conj #{}) pair)) m pair))
          {} dd))

(defn- pairs-under-ends
  "The separation-denial pairs in `c` with an argument at or below one of the types
  `ends`, over the unscoped closures `w`."
  [w c ends]
  (let [dd (::ddenials c)
        dt (::dden-types c)]
    (if (or (empty? dd) (empty? ends))
      #{}
      (if-not (map? dt)
        (let [genls (:genls-global w)
              ends  (set ends)]
          (into #{} (keep (fn [[[a b :as pair] _]]
                            (when (or (some #(contains? (genls a) %) ends)
                                      (some #(contains? (genls b) %) ends))
                              pair)))
                dd))
        (let [ends (set ends)]
          (if (< (count dt) (* 4 (count ends)))
            (let [meets? (:genls-global-meets? w)
                  missed (volatile! #{})]
              (into #{} (mapcat (fn [[t ps]]
                                  (when (meets? t ends missed) ps)))
                    dt))
            (into #{} (mapcat #(get dt %)) (distinct (mapcat (:specs-global w) ends)))))))))

(defn- note-denial!
  "Keep the candidate index `::ddenials`, `::dden-types` and the queue `::dden-moved` in
  step with the fact `sx` arriving (`stored?` true) or leaving."
  [kb sx stored?]
  (when-let [pair (disjoint-denial sx)]
    (let [h (:id sx)]
      (swap! (reasoning/nogood-candidates kb)
             (fn [c]
               (let [old (get-in c [::ddenials pair] #{})
                     c   (if (map? (::dden-types c))
                           c
                           (assoc c ::dden-types (pair-types (::ddenials c))))
                     hs  (if stored? (conj old h) (disj old h))
                     c   (if (seq hs)
                           (assoc-in c [::ddenials pair] hs)
                           (update c ::ddenials dissoc pair))
                     c   (cond-> c
                           (and stored? (empty? old)) (index-pair pair)
                           (and (not stored?) (empty? hs)) (unindex-pair pair))]
                 (cond-> (update c ::dden-moved (fnil conj #{}) pair)
                   (not stored?) (update ::dden-drop (fnil conj #{}) h))))))))

(defn- note-taxonomy!
  "Queue the separation-denial pairs whose separations the move of `sx` can change."
  [kb w sx]
  (when-let [ends (seq (declared-ends sx))]
    (let [cands (reasoning/nogood-candidates kb)
          pairs (pairs-under-ends w @cands ends)]
      (when (seq pairs)
        (swap! cands update ::dden-moved (fnil into #{}) pairs)))))

(defn- dden-synced?
  "Are the separation-denial pairs read under the taxonomy as it stands?"
  [tax c]
  (or (empty? (::ddenials c))
      (and (map? (::dden-types c))
           (let [seen (::dden-sep-inputs c)
                 st (tax/separation-inputs tax false)]
             (and (some? seen) (some? (::dden-genl-seen c))
                  (= (count st) (count seen))
                  (every? true? (map identical? st seen))
                  (= (tax/relation-gen tax :genl) (::dden-genl-seen c)))))))

(defn- sync-ddenials
  "Queue the separation-denial pairs whose separations can have moved since the taxonomy
  was last read, under `::dden-moved`, and record the taxonomy read."
  [w c]
  (let [c    (if (or (empty? (::ddenials c)) (map? (::dden-types c)))
               c
               (assoc c ::dden-types (pair-types (::ddenials c))))
        tax  (:tax w)
        st   (tax/separation-inputs tax false)
        g    (tax/relation-gen tax :genl)
        old  (::dden-sep-inputs c)
        seen (::dden-genl-seen c)
        dd   (::ddenials c)
        full (or (nil? old) (nil? seen) (< g seen) (empty? dd))
        ends (when-not full
               (into (if (not= st old) (set (tax/separation-moves old st)) #{})
                     (when (not= g seen) (tax/moves-since tax :genl seen))))
        affected (if full
                   (set (keys dd))
                   (when (seq ends)
                     (pairs-under-ends w c ends)))]
    (cond-> (assoc c ::dden-sep-inputs st ::dden-genl-seen g)
      (seq affected) (update ::dden-moved (fnil into #{}) affected))))

(defn- recovered-ddenials
  "Read the stored separation denials off the index into `::ddenials` and `::dden-types`,
  and queue every pair for placement."
  [kb w]
  (let [recs (:records kb)
        dd   (reduce (fn [m h]
                       (if-let [pair (some-> (p/get-sentex recs h) disjoint-denial)]
                         (update m pair (fnil conj #{}) h)
                         m))
                     {} (reads/as-stored-with-functor (:index kb) 'disjoint))]
    (when (seq dd)
      (let [t  (:tax w)
            dt (pair-types dd)]
        (swap! (reasoning/nogood-candidates kb)
               #(-> % (assoc ::ddenials dd ::dden-types dt)
                    (assoc ::dden-moved (set (keys dd)))
                    (assoc ::dden-sep-inputs (tax/separation-inputs t false)
                           ::dden-genl-seen (tax/relation-gen t :genl))))))))

(defn held?
  "Does the candidate index hold a stored denial of a `disjoint`?"
  [c]
  (boolean (seq (::ddenials c))))

(defn denial-pairs
  "The pairs `[a b]` with a stored denial `(not (disjoint a b))` in the candidate index `c`."
  [c]
  (keys (::ddenials c)))

(defn denial-handles
  "The handles of the stored denials `(not (disjoint a b))` of `pair` in `c`."
  [c pair]
  (get (::ddenials c) pair #{}))

(defn denial-handle?
  "Does the candidate index `c` hold the handle `h` as a stored denial of a `disjoint`?"
  [c h]
  (boolean (some #(contains? % h) (vals (::ddenials c)))))

(defn pairs-reached
  "The separation-denial pairs the facts among the handles `hs` can move: a denial's own
  pair, and the pairs a `disjoint` or `genl`-installing fact among them reaches over the
  unscoped `genls` of `w`."
  [kb w c hs]
  (let [recs (:records kb)
        dd   (::ddenials c)
        sxs  (into [] (keep #(p/get-sentex recs %)) hs)
        own  (into #{} (keep disjoint-denial) sxs)
        ends (into #{} (mapcat declared-ends) sxs)]
    (cond-> (into #{} (filter #(contains? dd %)) own)
      (seq ends) (into (pairs-under-ends w c ends)))))

(defn- note-placement-left!
  "Queue the body and the separation-denial pairs a `(contradicts …)` sentex `sx`
  leaving the store placed."
  [kb sx]
  (let [s (:sentence sx)]
    (when (and (seq? s) (= 'contradicts (first s)))
      (let [hs (into #{} (keep sx/handle-id) (rest s))
            bs (bodies-of kb hs)
            ps (denial-pairs-of-handles kb hs)
            cands (reasoning/nogood-candidates kb)]
        (when (seq bs) (swap! cands update ::moved (fnil into #{}) bs))
        (when (seq ps) (swap! cands update ::dden-moved (fnil into #{}) ps))))))

(defn note-respelled!
  "Queue the body of the fact `sx` when it is stored in both polarities: `sx` was just
  moved to its spelling in place (`kb/respell-sentex!`), which relabels nothing."
  [kb sx]
  (let [bs (bodies-of kb [(:id sx)])]
    (when (seq bs)
      (swap! (reasoning/nogood-candidates kb) update ::moved (fnil into #{}) bs))))

(defn take-moved!
  "The queues since the last call, emptied, as `{:bodies #{b …} :pairs #{pair …}
  :dropped #{h …}}`: the opposed bodies, the separation-denial pairs whose placement can
  have moved, and the denial handles that left."
  [kb]
  (let [[old _] (swap-vals! (reasoning/nogood-candidates kb)
                            dissoc ::moved ::dden-moved ::dden-drop)]
    {:bodies (::moved old #{}) :pairs (::dden-moved old #{}) :dropped (::dden-drop old #{})}))

(defn moved?
  "Has the index queued a body or a pair the settle places again (`take-moved!`)?"
  [c]
  (boolean (or (seq (::moved c)) (seq (::dden-moved c)) (seq (::dden-drop c)))))

(def family
  "The negation family's entry in `decide/registry`: its write hook queues a placement that
  left, the separation-denial pairs and the pairs a taxonomy move reaches; its sync reads
  the separation-denial pairs under the taxonomy as it stands.  A pair is placed as a
  conclusion (`chain/place-negations!`)."
  {:note!     (fn [kb w sx stored?]
                (when-not stored? (note-placement-left! kb sx))
                (note-denial! kb sx stored?)
                (note-taxonomy! kb w sx))
   :recovered (fn [kb w] (recovered-ddenials kb w))
   :synced?   (fn [tax c] (dden-synced? tax c))
   :sync      (fn [_ w c] (sync-ddenials w c))})

;; ---- derived state (docs/caches.md, "The derived-state register") ----------------

(caches/register-derived
 {:id :Q7 :label "Negation candidates and placement queue" :kind :cache :keyed-by :literal
  :holds-content? false
  :reads [:records :index :T1 :T2 :J5]
  :retired-by {:stored :K :removed :K :respelled :K :edge :K :edge-belief :K :declared :K
               :settle-pass :Q :recover :R :image-install :R :cleared :K}
  :computed :read :imaged? :state
  :at [[:nogood-candidates ::moved]
       [:nogood-candidates ::ddenials]
       [:nogood-candidates ::dden-types]
       [:nogood-candidates ::dden-moved]
       [:nogood-candidates ::dden-drop]
       [:nogood-candidates ::dden-sep-inputs]
       [:nogood-candidates ::dden-genl-seen]]
  :note "the bodies of the negation pairs whose `contradicts` placement left the store or whose row was respelled in place, the stored `(not (disjoint a b))` denials by pair, and the pairs a taxonomy move queues, which `take-moved!` drains once a pass"})
