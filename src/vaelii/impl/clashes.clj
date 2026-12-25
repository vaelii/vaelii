;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.clashes
  "The clashes a reader reads: the hard clashes and dilemmas of every placed nogood as
  reports, each with the declarations it convicts through, and the disjointness clashes
  no single writer could see.  Nothing here writes belief.  See docs/nmtms.md, \"The clash
  reports\"."
  (:require [clojure.set :as set]
            [clojure.walk :as walk]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.arity :as arity]
            [vaelii.impl.decide.inherited :as inherited]
            [vaelii.impl.decide.membership :as membership]
            [vaelii.impl.except :as exc]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.strength :as strength]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

;; ---- the reports -----------------------------------------------------------

(defn- clash-report
  "A clash as a report map, the shape docs/nmtms.md (\"The clash
  reports\") shows: the members as `:sides` in content order, each with its
  justifications.  `:kind` is the definitional violation's `:type`, `:inherited`, or nil
  for a rebuttal.  `:inherited` and `:vantages` appear only on the reports that carry
  them; the weighing contexts ride the metadata (`report-vantages`)."
  [kb {:keys [nogood priority sentence kind inherited vantages] ::keys [vantage-verdicts]}]
  (let [tms   (reasoning/tms kb)
        recs  (:records kb)
        ;; a side's justifications in `core/supporting-justifications`' content order
        jkey  (kb/justification-content-key kb)
        ;; Sides by sentence then context, which identify a sentex, so no handle enters
        ;; the key; `report_order_test` scans the `sort-by` line below for one.
        sides (->> nogood
                   (map (fn [h]
                          (let [s (p/get-sentex recs h)]
                            {:handle h :sentence (sx/sentence-of s) :context (:context s)
                             :defeat-class (jtms/defeat-class tms h)
                             :justifications (->> (jtms/supports tms h)
                                                  (keep #(p/get-justification recs %))
                                                  ;; keyed once per justification
                                                  (nm/sort-by-content-key jkey nm/compare-form))})))
                   (sort-by (juxt :sentence :context) nm/compare-form)
                   vec)]
    (-> (cond-> {:nogood nogood :priority priority :sentence sentence
                 :handles (mapv :handle sides)
                 :kind kind
                 :sides sides}
          inherited (assoc :inherited inherited)
          ;; `{vantage handle}`, on a vantage disagreement only
          vantage-verdicts (assoc :vantages vantage-verdicts))
        ;; metadata stays off the wire and out of `=`
        (vary-meta assoc ::vantages vantages))))

(defn report-vantages
  "The placement contexts report `r` was read at (`reports-over`, `contradictions-at`), or
  nil for a report built elsewhere.  `clash-grounds` reads the declarations each of them
  sees."
  [r]
  (::vantages (meta r)))

(defn- marks-over-all
  "The predicates carrying prop mark `kind` over every functor of `tuples` at `v`."
  [tax kind tuples v]
  (reduce set/intersection (map #(set (tax/props-over tax kind (nm/functor %) v)) tuples)))

(defn- chain?
  "Do the binary `tuples` fill the three roles of an `anti_transitive` chain, `(a b)`, `(b c)`
  and `(a c)`, with no tuple left over?"
  [tuples]
  (let [ts (set tuples)]
    (boolean (some (fn [[t1 t2 t3]]
                     (let [[a b] (nm/args t1) [b' c] (nm/args t2) [a' c'] (nm/args t3)]
                       (and (= b b') (= a a') (= c c') (= ts (hash-set t1 t2 t3)))))
                   (for [x ts y ts z ts] [x y z])))))

(defn monotonic-climb-test
  "`(fn [[sub super]])`: does `v` see a path of `genl` edges from `sub` to `super` whose
  supporters `cls` (`res/holding-class`) reads `:monotonic`?  The `climb-ok?` of
  `strict-separating-keys` that a separation belief holds is read under."
  [tax cls v]
  (fn [[sub super]] (some? (tax/reach-support tax :genl sub super v cls [:monotonic]))))

(defn strict-separating-keys
  "`tax/separating-keys` of `a` and `b` at `v`, off the routes (`tax/separation-routes`)
  whose climbs from `a` and `b` to the separated pair `climb-ok?` accepts (docs/nmtms.md,
  \"The clash reports\")."
  [tax a b v climb-ok?]
  (let [ks (tax/separating-keys tax a b v)]
    (into #{}
          (comp (filter (fn [{[x y] :pair links :links}]
                          (every? climb-ok? (filter #{[a x] [b y]} links))))
                (mapcat :keys)
                (filter ks))
          (tax/separation-routes tax a b))))

(defn strict-diachronic-keys
  "`strict-separating-keys` over `tax/diachronic-separation-routes`, kept to the keys a
  reader at `v` sees a supporter of."
  [tax a b v climb-ok?]
  (into #{}
        (comp (filter (fn [{[x y] :pair links :links}]
                        (every? climb-ok? (filter #{[a x] [b y]} links))))
              (mapcat :keys)
              (filter #(seq (tax/visible-supporters tax % v))))
        (tax/diachronic-separation-routes tax a b)))

(defn- ground-keys
  "The flat-cache keys a definitional conviction of the member sentences `sens` reads at
  vantage `v`, found from the members' shape: the separations of two memberships of one
  term; the `functional` and `functionalInArg` marks over two tuples differing at one
  position; the `asymmetric` and `anti_symmetric` marks over a converse pair, the
  `irreflexive` mark over a self tuple and the `anti_transitive` mark over a chain; the
  `negates` declarations over two tuples of one argument list, or over a lone tuple whose
  functor is below both sides; the covers whose every part a denial in `sens` rules out
  for the whole's member; and the separations of the two types the one `(orthogonal a b)`
  among them names, or the one fact whose functor is a `genl` of `orthogonal`.  A `genl`
  edge is no flat-cache entry, so an `orthogonal` convicted through one alone reads
  nothing, as a `disjoint` over related types does.  A shape no conviction has reads nothing.
  `climb-ok?` is as for `strict-separating-keys`."
  [tax sens v climb-ok?]
  (let [pos    (filterv #(not (sx/negation? %)) sens)
        denied (mapv second (filter sx/negation? sens))
        args   #(vec (nm/args %))
        binary (and (empty? denied) (every? #(= 2 (nm/arity %)) pos))
        marks  (fn [kinds] (for [k kinds, q (marks-over-all tax k pos v)] [:prop k q]))]
    (into #{}
          cat
          [(when (and (empty? denied) (= 2 (count pos)) (apply = (map nm/arity pos)))
             (let [[s t] pos
                   diff  (keep-indexed (fn [i [x y]] (when (not= x y) (inc i)))
                                       (map vector (args s) (args t)))
                   n     (first diff)]
               (cond
                 (and (= 1 (nm/arity s)) (= (args s) (args t)) (not= (nm/functor s) (nm/functor t)))
                 (into (strict-separating-keys tax (nm/functor s) (nm/functor t) v climb-ok?)
                       (strict-diachronic-keys tax (nm/functor s) (nm/functor t) v climb-ok?))

                 (= 1 (count diff))
                 (concat (when (= 2 n (nm/arity s)) (marks [:functional]))
                         (for [[q m :as qm] (tax/functional-in-arg-over tax (nm/functor s) v)
                               :when (and (= m n)
                                          (contains? (set (tax/functional-in-arg-over
                                                           tax (nm/functor t) v))
                                                     qm))]
                           [:functional-in-arg q n])))))
           (when (and binary (= 2 (count pos)))
             (let [[[a b] [c d]] (map args pos)]
               (when (and (not= a b) (= a d) (= b c))
                 (marks [:asymmetric :anti-symmetric]))))
           (when (and binary (= 1 (count pos)) (apply = (args (first pos))))
             (marks [:irreflexive]))
           (when (empty? denied)
             (let [os (filter #(and (= 2 (nm/arity %))
                                    (let [f (nm/functor %)]
                                      (or (= 'orthogonal f) (tax/genl? tax f 'orthogonal v))))
                              pos)]
               (when (= 1 (count os))
                 (let [[a b] (args (first os))]
                   (tax/separating-keys tax a b v)))))
           (when (and (empty? denied) (<= 1 (count pos) 2) (apply = (map args pos))
                      (every? #(symbol? (nm/functor %)) pos))
             (let [[f g] (map nm/functor (if (= 1 (count pos)) [(first pos) (first pos)] pos))]
               (when (or (= 1 (count pos)) (not= f g))
                 (for [[a b] (tax/negates-over tax f v)
                       :when (contains? (tax/genls tax g v) b)]
                   (tax/negates-key a b)))))
           (when (and binary (<= 2 (count pos) 3) (chain? pos))
             (marks [:anti-transitive]))
           (when (and (= 1 (count pos)) (seq denied) (= 1 (nm/arity (first pos)))
                      (every? #(and (= 1 (nm/arity %))
                                    (= (args (first pos)) (args %)))
                              denied))
             (let [w (nm/functor (first pos))
                   ds (map nm/functor denied)]
               (for [[whole parts] (tax/covers-over tax w v)
                     :when (every? (fn [p] (some #(contains? (tax/genls tax p v) %) ds)) parts)
                     [ps kind] (tax/covers-of tax whole)
                     :when (= ps parts)]
                 [:cover [whole parts] kind])))])))

(defn- mark-key?
  "Is the flat-cache key `k` a separation mark's?"
  [k]
  (contains? #{:metatype :member :sib-disjoint :cover} (first k)))

(defn- route-keys-at
  "The flat-cache keys of `membership/membership-routes` for `ng` that hold at `v`.  A
  route holds there when `v` reaches each link, holds each strict link and strict key at
  `:monotonic`, and no `siblingDisjointException` `v` sees exempts a mark route.  Each
  key of a held route is kept when `v` sees a supporter of it; a mark key inside a cover
  route is kept when `tax/separating-keys` at `v` holds it unexempted."
  [kb w recs ng v cls]
  (let [tax (reasoning/taxonomy kb)
        pos-types (into #{}
                        (keep (fn [h]
                                (when-let [sx (p/get-sentex recs h)]
                                  (let [s (:sentence sx)]
                                    (when (and (seq? s) (not (sx/negation? s))
                                               (= 1 (nm/arity s)))
                                      (nm/functor s))))))
                        (:members ng))]
    (into #{}
          (comp (filter (fn [{:keys [mark? pair links strict-links strict-keys] :as r}]
                          (and (not (and mark? pair (tax/route-exempted? tax r v)))
                               (every? #(some? (tax/reach-support tax :genl (first %) (second %) v cls))
                                       links)
                               (every? (fn [[sub super]]
                                         (some? (tax/reach-support tax :genl sub super v cls [:monotonic])))
                                       strict-links)
                               (every? (fn [k]
                                         (some #(= :monotonic (cls %))
                                               (tax/visible-supporters tax k v)))
                                       strict-keys))))
                (mapcat
                 (fn [{:keys [keys]}]
                   (let [cover-parts (into #{} (mapcat (fn [[_ [_ parts] _]] parts)
                                                       (filter #(= :cover (first %)) keys)))
                         types (into pos-types cover-parts)
                         pairs (for [a types
                                     b types
                                     :when (not= a b)]
                                 [a b])
                         allowed (into #{}
                                       (mapcat (fn [[a b]] (tax/separating-keys tax a b v)))
                                       pairs)]
                     (filter (fn [k]
                               (and (seq (tax/visible-supporters tax k v))
                                    (or (not (mark-key? k))
                                        (and (= :cover (first k)) (= :covering (nth k 2)))
                                        (contains? allowed k))))
                             keys)))))
          (membership/membership-routes kb w recs ng cls))))

(defn- membership-ground-keys
  "The flat-cache keys the placement reads for the membership report `r` at vantage `v`:
  `route-keys-at`'s keys for the report's nogood and for each two-member nogood its member
  pairs form (`membership/kind-of`).  A report over a member set another nogood over the
  same sentences holds names that nogood's routes too."
  [kb w recs r v cls]
  (let [ms  (:nogood r)
        ngs (cons {:members ms :kind (:kind r)}
                  (for [a ms b ms
                        :when (neg? (compare (str a) (str b)))
                        :let [k (membership/kind-of w recs #{a b})]
                        :when k]
                    {:members #{a b} :kind k}))]
    (into #{} (mapcat #(route-keys-at kb w recs % v cls)) ngs)))

(defn- minted-from
  "The handles of the sentences the `genl` edges among `hs` were minted from: the source
  of each justification of such an edge an argument declaration's entailment holds up
  (`kb/mint-informant?`), which `special/entail-arg-type` stores first among its
  antecedents.  `(disjoint gladdens saddens)` over `(genlArg disjoint 1 thing)` mints
  `(genl gladdens thing)`, so a tuple whose length that edge inherits names the
  `disjoint`."
  [kb hs]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)]
    (into #{}
          (comp (filter #(= 'genl (some-> (p/get-sentex recs %) :sentence nm/functor)))
                (mapcat #(jtms/supports tms %))
                (keep #(jtms/justification tms %))
                (filter #(kb/mint-informant? kb (:informant %)))
                (keep #(first (:antecedents %))))
          hs)))

(defn inert-binding
  "The binding the stored tuple `sx` in the `:out` forced set breaks
  (`arity/inert-binding`), its `:grounds` the bindings stating the length and the
  sentences the `genl` edges of its route were minted from (`minted-from`), in handle
  order, or nil when `sx` breaks none."
  [kb sx]
  (when-let [b (arity/inert-binding kb sx)]
    (-> b
        (update :grounds #(vec (sort (into (set %) (minted-from kb (:route b))))))
        (dissoc :route))))

(defn clash-grounds
  "The declarations report `r` convicts through, as `{:handle :sentence :context}` maps in
  content order: the believed supporters of the flat-cache entries its conviction reads
  (`ground-keys` for the tuple and related families; the placement's routes
  `membership/membership-routes` for a membership nogood) that one of its vantages sees,
  or the whole KB for a report weighed at none; for an inert tuple, its binding's grounds
  (`inert-binding`), and for a `negates` declaration's length clash, the bindings stating
  the lengths (`arity/negates-clash`).  No `genl` edge and no member is named.
  Empty for a rebuttal, an `:inherited` clash and an `:arity-descension` pair, whose
  reasons are members (docs/nmtms.md, \"The clash reports\")."
  [kb r]
  (if (contains? #{nil :inherited :arity-descension} (:kind r))
    []
    (let [tax  (reasoning/taxonomy kb)
          tms  (reasoning/tms kb)
          recs (:records kb)
          sens (mapv :sentence (:sides r))
          cls  (delay (res/holding-class kb))
          w    (delay (decide/unscoped-closures tax))
          mem? (contains? #{:disjoint :diachronic :supertype :cover} (:kind r))
          at   (fn [v]
                 (mapcat #(tax/visible-supporters tax % v)
                         (if mem?
                           (membership-ground-keys kb @w recs r v @cls)
                           (ground-keys tax sens v (monotonic-climb-test tax @cls v)))))]
      (->> (case (:kind r)
             :arity (mapcat #(:grounds (inert-binding kb (p/get-sentex recs %))) (:nogood r))
             (:negates-arity :negates-unary)
             (mapcat #(:grounds (arity/negates-clash kb (:sentence (p/get-sentex recs %)))) (:nogood r))
             (into #{} (mapcat at) (or (seq (report-vantages r)) [nil])))
           (into #{} (remove (set (:nogood r))))
           (into [] (comp (filter #(jtms/in? tms %))
                          (keep #(p/get-sentex recs %))
                          (map (fn [s] {:handle (:id s) :sentence (sx/sentence-of s)
                                        :context (:context s)}))))
           (sort-by (juxt :sentence :context) nm/compare-form)
           vec))))

(defn defeat-grounds
  "The grounds (`clash-grounds`) of the placed nogoods behind the `defeat` and
  `(contradicts …)` handles `ds` (`exc/defeats-of`), each read at the context it is
  placed in, in content order: what `why-not` names beside a placed defeat."
  [kb ds]
  (let [recs (:records kb)]
    (->> ds
         (mapcat (fn [d]
                   (let [s (p/get-sentex recs d)]
                     (mapcat (fn [ms]
                               (clash-grounds kb (with-meta {:kind   (decide/placed-kind kb ms)
                                                             :nogood ms
                                                             :sides  (mapv #(hash-map :sentence %)
                                                                           (sort nm/compare-form
                                                                                 (map #(sx/sentence-of (p/get-sentex recs %)) ms)))}
                                                   {::vantages #{(:context s)}})))
                             (if (= 'defeat (nm/functor (:sentence s)))
                               (exc/defeat-member-sets kb d)
                               [(into #{} (map sx/handle-id) (rest (:sentence s)))])))))
         distinct
         (sort-by (juxt :sentence :context) nm/compare-form)
         vec)))

(defn with-grounds
  "`reports` with each one's `clash-grounds` under `:grounds`, read now: a declaration
  can move under a report whose members did not, so the grounds ride no memo."
  [kb reports]
  (mapv #(assoc % :grounds (clash-grounds kb %)) reports))

(defn- report-order
  "One clash report's sort key: each side's sentence then its context, in side order.
  Compared by `nm/compare-form`; no handle enters it."
  [r]
  (mapv (juxt :sentence :context) (:sides r)))

(defn ranked
  "`reports` in content order (`report-order`).  Every reader of `conflicts-of` or
  `contradictions-of` owes this call, since those hold the order the candidate index
  answered in."
  [reports]
  (nm/sort-by-content-key report-order nm/compare-form reports))

(defn- placed-verdicts
  "`{[kind members] {context verdict}}` over the stored `(contradicts …)` handles `hs`: each
  one IN under the informant `nogood`, naming no superseded member (the restated
  spellings' nogood reports that clash), of a kind `decide/placed-kind` names, and kept by
  `seen?` (`(fn [handle context])`), with the verdict its own context reads
  (`exc/verdict-at-reader`): `:hard`, `:dilemma` or `{:defeat h}`.  An inherited clash's
  discovery entry goes into `found-by` (`inherited/inherited-clashes`)."
  [kb found-by seen? hs]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)
        live (filter #(and (jtms/in? tms %)
                           (some (fn [j] (= exc/nogood-informant (:informant (jtms/justification tms j))))
                                 (jtms/supports tms %)))
                     hs)]
    (reduce (fn [acc h]
              (let [sx (p/get-sentex recs h)
                    s  (:sentence sx)
                    v  (:context sx)
                    ms (when (and (seq? s) (= 'contradicts (first s)))
                         (into #{} (map sx/handle-id) (rest s)))
                    k  (when (and ms (not-any? #(jtms/superseded? tms %) ms))
                         (decide/placed-kind kb ms))]
                (if (and k (seen? h v))
                  (let [km [k ms]]
                    (when (= :inherited k)
                      (vswap! found-by assoc km (get (inherited/inherited-clashes kb) ms)))
                    (assoc-in acc [km v] (exc/verdict-at-reader kb ms v)))
                  acc)))
            {} (cap/hinting (cap/prefetcher recs) cap/recovery-hint-chunk live))))

(defn- general
  "The members of the contexts `vs` that see no other member of `vs`."
  [tax vs]
  (into #{} (remove (fn [v] (some #(and (not= v %) (tax/sees? tax v %)) vs))) vs))

(defn- split-of
  "`{context handle}` over the placement verdicts `vm` when they defeat two members or
  more, each defeat at the most general contexts reading it, or nil."
  [tax vm]
  (let [by (reduce (fn [m [v d]] (if (map? d) (update m (:defeat d) (fnil conj #{}) v) m)) {} vm)]
    (when (< 1 (count by))
      (into {} (for [[h vs] by, v (general tax vs)] [v h])))))

(defn- report-of
  "The report of the placed nogood `[kind members]` weighed at `vantages`, carrying the
  `{context handle}` map `split` when its placements disagree."
  [kb found-by [kind members :as km] vantages split]
  (let [recs      (:records kb)
        tms       (reasoning/tms kb)
        rebuttal? (contains? #{:negation :derived-separation :inherited} kind)
        sens      (sort nm/compare-form (map #(:sentence (p/get-sentex recs %)) members))
        rank      (reduce max (map #(strength/rank-of (jtms/defeat-class tms %)) members))
        inh       (get found-by km)]
    ;; a negation pair reports as a rebuttal with no `:kind` and the body first; a derived
    ;; separation so with its member sentences sorted; an inherited clash as discovered
    (clash-report kb (cond-> {:nogood   members
                              :kind     (when-not (contains? #{:negation :derived-separation} kind) kind)
                              :vantages vantages
                              :priority (if rebuttal? rank (+ 2 rank))
                              :sentence (cond
                                          inh (:sentence inh)
                                          (= :negation kind)
                                          (let [b (first (remove sx/negation? sens))]
                                            (list 'contradicts b (sx/negate b)))
                                          :else (apply list 'contradicts sens))}
                       inh   (assoc :inherited (:inherited inh))
                       split (assoc ::vantage-verdicts split)))))

(defn- defeat-report-of
  "The `:defeat` report of the placed nogood `km` whose placements at `vantages` defeat
  the member `loser`: `report-of`'s shape with `:verdict :defeat`, `:placed-in` (the
  vantages in content order), and `:loser` and `:winners` as `{:handle :sentence :context
  :defeat-class :rules}`, the winners in side order.  `:rules` names the rule sentences
  whose firings conclude the side, in the order of the side's justifications."
  [kb found-by km vantages loser]
  (let [recs    (:records kb)
        r       (report-of kb found-by km vantages nil)
        summary (fn [{:keys [justifications] :as side}]
                  (assoc (select-keys side [:handle :sentence :context :defeat-class])
                         :rules (into [] (comp (map :informant) (filter integer?) (distinct)
                                               (keep #(p/get-sentex recs %)) (map sx/sentence-of))
                                      justifications)))]
    (assoc r :verdict :defeat
           :placed-in (vec (sort nm/compare-form vantages))
           :loser (summary (first (filter #(= loser (:handle %)) (:sides r))))
           :winners (into [] (comp (remove #(= loser (:handle %))) (map summary)) (:sides r)))))

(defn- reports-over
  "`{:conflicts [report] :contradictions [report] :defeats [report]}` for the placed
  `(contradicts …)` handles `hs`, each read at the context it is placed in and kept where
  that context believes and sees it.  A nogood is a conflict at the most general of its
  placement contexts that read it hard, and a dilemma at those that read it as a tie.  A
  nogood whose placement contexts defeat different members is a dilemma carrying
  `{context handle}`, and that report stands for the dilemma a reader below the
  disagreeing contexts reads.  With `defeats?`, a nogood whose placement contexts defeat
  one member is a `:defeat` report at the most general of those (`defeat-report-of`);
  without it `:defeats` is empty."
  [kb hs defeats?]
  (let [tax      (reasoning/taxonomy kb)
        found-by (volatile! {})
        hid      (memoize #(exc/hidden-fn kb %))
        placed   (placed-verdicts kb found-by
                                  (fn [h v] (not (when-let [hidden? (hid v)] (hidden? h))))
                                  hs)
        at       (fn [vm verdict] (not-empty (into #{} (keep (fn [[v d]] (when (= verdict d) v))) vm)))]
    (reduce (fn [acc [km vm]]
              (let [split (split-of tax vm)
                    hard  (at vm :hard)
                    tie   (at vm :dilemma)
                    lost  (when (and defeats? (not split))
                            (not-empty (into #{} (keep (fn [[v d]] (when (map? d) v))) vm)))]
                (cond-> acc
                  hard  (update :conflicts conj (report-of kb @found-by km (general tax hard) nil))
                  split (update :contradictions conj (report-of kb @found-by km (set (keys split)) split))
                  (and tie (not split))
                  (update :contradictions conj (report-of kb @found-by km (general tax tie) nil))
                  lost  (update :defeats conj (defeat-report-of kb @found-by km (general tax lost)
                                                (:defeat (get vm (first lost))))))))
            {:conflicts [] :contradictions [] :defeats []}
            placed)))

(defn- inert-reports
  "One `:arity` conflict per stored tuple in the `:out` forced set that breaks its
  functor's length (`arity/inert-binding`), read at every context."
  [kb]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)]
    (into []
          (comp (keep #(p/get-sentex recs %))
                (filter #(arity/inert-binding kb %))
                (map (fn [s] (clash-report kb {:nogood   #{(:id s)}
                                               :kind     :arity
                                               :priority (+ 2 (strength/rank-of (jtms/defeat-class tms (:id s))))
                                               :sentence (list 'contradicts (sx/sentence-of s))}))))
          (sort (jtms/forced-members tms :out)))))

(defn read-clashes
  "The hard clashes and the dilemmas of every placed nogood, as `{:conflicts [report]
  :contradictions [report] :defeats [report]}` in `clash-report`'s shape, each report's
  vantages the most general placement contexts that read it so (`reports-over`), with the
  inert tuples' conflicts (`inert-reports`).  `:defeats` holds the decided nogoods'
  reports with `defeats?` and is empty without it."
  ([kb] (read-clashes kb false))
  ([kb defeats?]
   (-> (if (zero? (reads/stored-count-with-functor (:index kb) 'contradicts))
         {:conflicts [] :contradictions [] :defeats []}
         (reports-over kb (reads/as-stored-with-functor (:index kb) 'contradicts) defeats?))
       (update :conflicts into (inert-reports kb)))))

(defn conflicts-of
  "The conflict reports (`read-clashes`), unordered: `ranked` orders them."
  [kb] (:conflicts (read-clashes kb)))

(defn contradictions-of
  "The dilemma reports (`read-clashes`), unordered: `ranked` orders them."
  [kb] (:contradictions (read-clashes kb)))

(defn conflicts-and-defeats-of
  "The conflict reports and the `:defeat` reports (`read-clashes`), unordered: `ranked`
  orders them."
  [kb]
  (let [{:keys [conflicts defeats]} (read-clashes kb true)]
    (into conflicts defeats)))

(defn- placements-seen
  "The stored `(contradicts …)` handles stated in a context `ctx` sees (`tax/context-up`),
  read from the smaller of two sides, compared by index counts: the extents of those
  contexts, or the `contradicts` extent.  So the read costs the lesser of what `ctx` sees
  and the placed nogoods, and never a nogood placed outside both."
  [kb ctx]
  (let [idx   (:index kb)
        recs  (:records kb)
        cs    (set (tax/context-up (reasoning/taxonomy kb) ctx))
        by-f  (reads/stored-count-with-functor idx 'contradicts)
        by-c  (transduce (map #(reads/stored-count-in-context idx %)) + cs)
        placed? (fn [h] (let [s (:sentence (p/get-sentex recs h))]
                          (and (seq? s) (= 'contradicts (first s)))))]
    (if (< by-c by-f)
      (into [] (comp (mapcat #(reads/as-stored-in-context idx %)) (filter placed?)) cs)
      (into [] (filter #(contains? cs (:context (p/get-sentex recs %))))
            (reads/as-stored-with-functor idx 'contradicts)))))

(defn contradictions-at
  "The dilemma reports a reader at `ctx` reads, unordered: one per placed nogood whose
  `(contradicts …)` `ctx` believes and sees at some placement (`exc/hidden-fn`), whose
  verdict at `ctx` is a tie (`exc/verdict-at-reader`), and every member of which `ctx`
  believes and sees.  Each report's vantages are the most general of those placements,
  with `{context handle}` where they defeat different members (`reports-over`)."
  [kb ctx]
  (if (zero? (reads/stored-count-with-functor (:index kb) 'contradicts))
    []
    (let [tax      (reasoning/taxonomy kb)
          hidden?  (or (exc/hidden-fn kb ctx) (constantly false))
          found-by (volatile! {})
          placed   (placed-verdicts kb found-by (fn [h _] (not (hidden? h)))
                                    (placements-seen kb ctx))]
      (into [] (keep (fn [[[_ ms :as km] vm]]
                       (when (and (= :dilemma (exc/verdict-at-reader kb ms ctx))
                                  (not-any? hidden? ms))
                         (report-of kb @found-by km (general tax (keys vm)) (split-of tax vm)))))
            placed))))

(defn- placements-of
  "The stored `(contradicts …)` handles whose sentence is one of `sentences`: every
  placement of those nogoods, each sentence read at its own index path under every
  context, so a member shared by many nogoods is not re-read once per nogood."
  [kb sentences]
  (let [idx (:index kb)]
    (into #{} (mapcat #(reads/as-stored-at-path idx (sx/path (sx/sentex % '?c))))
          sentences)))

;; ---- the dilemmas a batch opens ------------------------------------------
;; `core/preview`'s `:contradictions` (docs/preview.md, "Cost").

(defn opened
  "The dilemma reports of the KB as a batch left it, for `standing-removed` to subtract
  the standing ones from after the rollback, read on the KB with the batch in force.
  `touched` is every handle the batch relabelled, stored or suspended.  The reports are
  those of the nogoods a placed `(contradicts …)` in `touched` belongs to, each over every
  placement of its sentence (`placements-of`), in content order with its `:grounds`."
  [kb touched]
  (let [sents (into #{} (keep #(let [s (:sentence (p/get-sentex (:records kb) %))]
                                 (when (and (seq? s) (= 'contradicts (first s)) (second s)) s)))
                    touched)
        rs    (ranked (:contradictions (reports-over kb (placements-of kb sents) false)))]
    {:sentences sents
     :reports   (mapv vector rs (with-grounds kb rs))}))

(defn standing-removed
  "The reports of `opened` that the KB as it stands now, after the rollback, does not
  hold, with their `:grounds`, in content order: the dilemmas the batch opens.  The
  standing reports are read over the placements of `opened`'s sentences that stand now."
  [kb {:keys [sentences reports]}]
  (let [standing (set (:contradictions (reports-over kb (placements-of kb sentences) false)))]
    (into [] (keep (fn [[r g]] (when-not (contains? standing r) g))) reports)))

(defn- contradicts-handles
  "The placed `(contradicts …)` handles behind the handles `hs`: each `(contradicts …)`
  among them, and the placements of each `defeat` among them (`exc/defeat-placements`)."
  [kb hs]
  (let [recs (:records kb)]
    (into #{} (mapcat (fn [h]
                        (case (some-> (p/get-sentex recs h) :sentence nm/functor)
                          contradicts [h]
                          defeat      (exc/defeat-placements kb h)
                          nil)))
          hs)))

;; ---- the defeats a settle places ------------------------------------------
;; the change feed's `:defeats` (docs/feed.md) and `argue`'s `:defeated-by`.

(defn defeats-placed
  "The `:defeat` reports, with their `:grounds`, in content order, of the placed nogoods a
  `(contradicts …)` or a `defeat` among the handles `hs` belongs to, each over every
  placement of its `(contradicts …)` (`placements-of`).  Every record in them is a plain
  map, as the daemon's wire projection leaves it, so a listener and a subscription read
  one value."
  [kb hs]
  (let [recs  (:records kb)
        sents (into #{} (map #(:sentence (p/get-sentex recs %))) (contradicts-handles kb hs))]
    (if (empty? sents)
      []
      (walk/postwalk #(if (record? %) (into {} %) %)
                     (with-grounds kb (ranked (:defeats (reports-over kb (placements-of kb sents) true))))))))

(defn defeats-against
  "The `:defeat` reports, with their `:grounds`, in content order, of the placed nogoods
  whose defeat in force at `ctx` (`exc/defeats-of`) names a stored `sentence` in a context
  `ctx` sees, each weighed at the most general contexts its `(contradicts …)` is placed in
  among those `ctx` reads it at.  Empty for a variable `ctx`, which names no reader."
  [kb sentence ctx]
  (if (sx/variable? ctx)
    []
    (let [tax  (reasoning/taxonomy kb)
          recs (:records kb)
          hs   (into [] (comp (keep #(p/get-sentex recs %))
                              (filter #(tax/sees? tax ctx (:context %)))
                              (map :id))
                     (reads/as-stored-at-path (:index kb) (sx/path (sx/sentex sentence '?c))))
          by   (reduce (fn [m h]
                         (reduce (fn [m c]
                                   (let [s  (p/get-sentex recs c)
                                         ms (into #{} (map sx/handle-id) (rest (:sentence s)))
                                         k  (decide/placed-kind kb ms)]
                                     (cond-> m k (update [[k ms] h] (fnil conj #{}) (:context s)))))
                                 m (contradicts-handles kb (exc/defeats-of kb h ctx))))
                       {} hs)]
      (->> by
           (map (fn [[[[k ms :as km] h] vs]]
                  (defeat-report-of kb (if (= :inherited k)
                                         {km (get (inherited/inherited-clashes kb) ms)}
                                         {})
                    km (general tax vs) h)))
           ranked
           (with-grounds kb)))))

;; ---- the clash no single writer could see ---------------------------------
;;
;; `exposed-clashes`' per-term clash reader and the believed-content reads it takes
;; (docs/contexts.md).

(defn- believed-xf
  "A transducer from handles to the IN, positive sentexes among them.  The test is
  `jtms/in?`, so a superseded spelling drops out and a defeated one stays."
  [kb]
  (comp (filter #(jtms/in? (reasoning/tms kb) %))
        (keep #(p/get-sentex (:records kb) %))
        (filter #(not (sx/negative? %)))))

(defn- believed-at-arg1
  "The believed, positive sentexes posted on `term`'s argument-1 root, or nil for a
  non-symbol `term`."
  [kb term]
  (when (symbol? term)
    (into [] (believed-xf kb) (reads/as-stored-with-arg-global (:index kb) 1 term))))

(defn believed-memberships
  "The positive unary memberships of `x` the network holds IN, a defeated one included
  (`believed-xf`), as `[type context handle]` triples, in content order."
  [kb x]
  ;; `compare` on the symbols: a keyfn runs per comparison and would allocate each time.
  ;; Symbols order by namespace then name.
  (sort (fn [[t1 c1] [t2 c2]]
          (let [r (compare t1 t2)] (if (zero? r) (compare c1 c2) r)))
        (into []
              (keep (fn [s]
                      (let [sen (:sentence s)]
                        (when (and (sequential? sen) (= 2 (count sen))
                                   (symbol? (first sen))
                                   (= x (second sen)))
                          [(first sen) (:context s) (:id s)]))))
              (believed-at-arg1 kb x))))

(defn- exposure-probes
  "`{:disjoint? (fn [t1 t2]) :visible-from (fn [t1 c1 t2 c2])}` over `kb`'s taxonomy
  `tax`, each memoized for one pass.  `:disjoint?` reads the declarations unscoped and no
  `siblingDisjointException` exemption, a superset that `:visible-from` narrows.
  `:visible-from` answers, for the first disjointness witness that has one, the maximal
  common descendants of `c1`, `c2` and the witness's contexts where the scoped `disjoint?`
  holds, or nil.  Where an exception exempts the pair at such a descendant, its readers
  over the exceptions on the pair (`res/spelling-readers`) are asked in its place.
  Witnesses are enumerated only after the scoped `disjoint?` at some common descendant of
  `c1` and `c2` says one exists, or when both are CxUniverse (docs/contexts.md)."
  [kb tax]
  (let [dj  (volatile! {})
        vis (volatile! {})
        memo caches/get-or!]
    {:disjoint?
     (fn [t1 t2] (memo dj [t1 t2] #((tax/disjointness-test tax t1 nil (constantly false)) t2)))
     :visible-from
     (fn [t1 c1 t2 c2]
       (memo vis [t1 c1 t2 c2]
             #(let [held (volatile! {})
                    dj?  (fn [k] (memo held k (fn [] (tax/disjoint? tax t1 t2 k))))
                    excs (delay (into #{} (for [{:keys [pair mark?]} (tax/separation-routes-held tax t1 t2)
                                                :when mark?
                                                e (tax/visible-supporters tax [:sib-exception (set pair)] nil)]
                                            e)))
                    at   (fn [m] (if (or (dj? m) (empty? @excs)) [m] (res/spelling-readers kb m @excs)))]
                (when (or (every? tax/root-context? [c1 c2])
                          (some dj? (tax/common-descendants tax [c1 c2])))
                  (some (fn [w]
                          (->> (tax/maximal-common-descendant-contexts tax (into [c1 c2] w))
                               (into #{} (comp (mapcat at) (filter dj?)))
                               (tax/max-cxs tax)
                               not-empty))
                        (distinct (tax/disjointness-witnesses tax t1 t2)))))))}))

(defn- pair-decision?
  "Is the placed `defeat` or `(contradicts …)` at `d` one between the memberships `h1` and
  `h2` alone: a defeat whose nogood's members are the two (`exc/defeat-member-sets`), or a
  conflict naming the two?"
  [kb d h1 h2]
  (let [pair #{h1 h2}
        s    (:sentence (p/get-sentex (:records kb) d))]
    (if (= 'contradicts (nm/functor s))
      (= pair (into #{} (keep sx/handle-id) (rest s)))
      (boolean (some #(= pair (set %)) (exc/defeat-member-sets kb d))))))

(defn- sees-both?
  "Does `context` believe and see the memberships `h1` and `h2`, a decision between the two
  aside (`pair-decision?`)?  A membership an except hides there, or one a defeat or a
  conflict of another nogood hides, answers false."
  [kb context h1 h2]
  (let [hidden? (exc/hidden-fn kb context)
        seen?   (fn [h] (or (not (and hidden? (hidden? h)))
                            (and (not (exc/excepted-in-network? kb h context))
                                 (let [ds (exc/defeats-hiding kb h context)]
                                   (and (seq ds) (every? #(pair-decision? kb % h1 h2) ds))))))]
    (and (seen? h1) (seen? h2))))

(defn- exposed-clashes-for-term
  "The `:disjoint` entries for the jointly-visible clashes among `x`'s IN memberships,
  each naming the contexts `visible-from` answers that believe and see both, decided or not
  (`sees-both?`).  `probes` is `exposure-probes`' answer."
  [kb x {:keys [disjoint? visible-from]}]
  (let [ms (believed-memberships kb x)]
    (for [i (range (count ms))
          j (range (inc i) (count ms))
          :let  [[t1 c1 h1] (nth ms i)
                 [t2 c2 h2] (nth ms j)]
          :when (and (not= t1 t2) (disjoint? t1 t2))
          :let  [mx (not-empty (into #{} (filter #(sees-both? kb % h1 h2))
                                     (visible-from t1 c1 t2 c2)))]
          :when mx]
      {:violation :disjoint
       :detail    {:term         x
                   :held         [[t1 c1] [t2 c2]]
                   :visible-from mx
                   :message      (str "disjointness clash exposed: " x " holds " t1
                                      " (in " c1 ") and " t2 " (in " c2
                                      "), jointly visible from "
                                      (pr-str (vec (sort nm/compare-form mx))))}})))

(defn separations?
  "Does the KB separate any two types, by a `disjoint` pair, a disjoint metatype, a
  `sibling_disjoint` parent or a `partition`/`separating` cover?  Four set-emptiness reads
  and no walk.  The covers are read because `separation-frame` reads them
  (docs/taxonomy.md)."
  [tax]
  (boolean (or (seq (tax/disjoint-pairs tax))
               (seq (tax/disjoint-metatypes tax))
               (seq (tax/sibling-disjoints tax))
               (seq (tax/separating-covers tax)))))

(defn exposed-clashes
  "`core/exposed-clashes`' body: every jointly-visible disjointness clash the KB holds,
  in `violations`' entry shape, filed nowhere.  A term is a candidate iff it holds two
  believed memberships, so the walk over every stored sentex finds each candidate and
  takes no instance budget.  The `separations?` presence check answers `[]` with no record fetched
  for a KB that separates nothing."
  [kb]
  (let [tax (reasoning/taxonomy kb)]
    (if-not (separations? tax)
      []                                             ; nothing separates anything
      (let [probes (exposure-probes kb tax)
            terms  (into #{}
                         (comp (believed-xf kb)
                               (keep (fn [s]
                                       (let [sen (:sentence s)]
                                         (when (and (sequential? sen) (= 2 (count sen))
                                                    (symbol? (first sen))
                                                    (symbol? (second sen)))
                                           (second sen))))))
                         (p/sentex-ids (:records kb)))]
        (into [] (comp (mapcat #(exposed-clashes-for-term kb % probes))
                       (distinct))
              ;; terms are symbols — a bare sort is the same content order
              (sort terms))))))
