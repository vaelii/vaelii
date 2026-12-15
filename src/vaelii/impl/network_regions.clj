;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.network-regions
  "The conflicted regions of the calculus, metric and sign networks, each placed at the
  write as one `(contradicts …)` over its facts with no `defeat` (`chain/place-nogood!`).
  The ledger entry, the feed's entry and `try-assert`'s refusal read that stored sentence.
  See docs/qcn.md, \"An impossible network is a stored contradiction\"."
  (:require [taoensso.trove :as trove]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.region :as region]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.point :as pt]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.qcn-kb :as qkb]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.sign :as sign]
            [vaelii.impl.stp :as stp]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.violations :as violations]))

;; ---- the networks ---------------------------------------------------------

(def ^:private ground-functors
  "The functors of the support a region rests on without naming it as a member.  They are
  the edges a network read passes through, the unit table a measure converts through, and
  the `arg` declarations and `temporal` membership a symbol thing's extent rests on."
  (into '#{genl genlCx arg temporal} provers/unit-table-predicates))

(defn- with-pairs
  "`detail` with the pairs unsatisfiable as written, when there are any."
  [detail pairs]
  (cond-> detail (seq pairs) (assoc :pairs (nm/by-print-key pairs))))

(defn- point-own-region?
  "Does the point region name a fact of the point calculus — an instant predicate or a
  `time_point` membership — rather than only the Allen facts' endpoint narrowing?  A
  region over only the narrowing belongs to the Allen network."
  [kb r]
  (boolean
   (some (fn [h]
           (let [s (p/get-sentex (:records kb) h)]
             (when-let [f (some-> s :sentence sx/underlying-body nm/functor)]
               (or (contains? pt/instant-denotation f)
                   (= 'time_point f)))))
         (:members r))))

(defn- calculus-network
  "The network of the calculus `calc`: the point algebra's regions are strongly connected
  components (`pt/unsatisfiable-regions`), every other calculus's are connected
  components (`qkb/unsatisfiable-regions`).  The point network's defeat verdict searches
  the shortest strict cycle through a weaker member (`pt/defeat-cycles`); every other
  network places its region's verdict whole unless the region's strictly stronger facts
  are unsatisfiable alone (`qkb/stronger-unsat?`).  A point region that names no fact of
  the point calculus is the Allen facts' endpoint narrowing, and the Allen network owns it."
  [calc]
  (let [nm (:name calc)]
    {:name      nm
     :files     :qualitative-inconsistency
     :triggers  (:trigger-predicates calc)
     :own       (:predicates calc)
     :node?     (:node? calc)
     :defeat-cycles (when (= :point nm) pt/defeat-cycles)
     :stronger-unsat? (when (not= :point nm)
                        (fn [kb f class-of forced? _sentence-of]
                          (qkb/stronger-unsat? calc kb (:context f) (:region f)
                                               class-of forced?)))
     :regions   (if (= :point nm)
                  (fn [kb ctx touched]
                    (filterv #(point-own-region? kb %)
                             (pt/unsatisfiable-regions kb ctx touched)))
                  #(qkb/unsatisfiable-regions calc %1 %2 %3))
     :entry     (fn [r ctx]
                  {:calculus nm
                   :detail   (cond-> (with-pairs
                                       {:message (str "the " (name nm) " network visible from "
                                                      ctx " is unsatisfiable, so no goal naming"
                                                      " a node of an unsatisfiable component"
                                                      " is answered there")
                                        ;; a node may be a NAT and a pair always is a
                                        ;; vector, so both are keyed through the guarded
                                        ;; printer
                                        :nodes   (nm/by-print-key (:nodes r))}
                                       (:pairs r))
                               (seq (:sources r)) (assoc :sources (:sources r)))})}))

(def ^:private metric-network
  {:name      :metric
   :files     :metric-temporal-inconsistency
   :triggers  (into stp/network-predicates provers/unit-table-predicates)
   :seeds     stp/region-seeds
   :regions   stp/unsatisfiable-regions
   :stronger-unsat? (fn [_kb f class-of forced? sentence-of]
                      (stp/stronger-unsat? (:region f) class-of forced? sentence-of))
   :entry     (fn [r ctx]
                {:detail (cond-> (with-pairs
                                   {:message (str "the temporalDistance constraints visible from "
                                                  ctx " cannot all be satisfied")
                                    :nodes   (nm/by-print-key (:nodes r))}
                                   (:pairs r))
                           (:unit r) (assoc :unit (:unit r))
                           (seq (:cycle r)) (assoc :cycle (nm/by-print-key (:cycle r)))
                           (seq (:dimensions r)) (assoc :dimensions (:dimensions r)))})})

(def ^:private sign-network
  {:name      :sign
   :files     :sign-inconsistency
   :triggers  sign/sign-sources
   :own       #{}
   :regions   (fn [kb ctx _] (sign/unsatisfiable-regions kb ctx))
   :stronger-unsat? (fn [_kb f class-of forced? sentence-of]
                      (sign/stronger-unsat? (:region f) class-of forced? sentence-of))
   :entry     (fn [r ctx]
                {:detail {:message    (str "the sign facts visible from " ctx " cannot all be"
                                           " satisfied, so no sign goal is answered there")
                          :quantities (nm/by-print-key (:quantities r))}})})

(defn- checked-networks
  "The networks a prover registered on `kb` reads, in name order.  The predicates read are
  the registered calculi's trigger predicates and the supporting provers' sources.  A
  calculus is read when its prover is registered or a read predicate is its own; the
  metric network when `temporalDistance` is read, and the sign network when a sign
  predicate is.  Empty with no such prover."
  [kb]
  (let [cs    (qkb/registered-calculi kb)
        reads (into (into #{} (mapcat :trigger-predicates) cs) (provers/support-source-preds kb))]
    (if (empty? reads)
      []
      (let [named (into #{} (map :name) cs)]
        (sort-by :name
                 (concat (for [c (qkb/built-calculi-values)
                               :when (or (contains? named (:name c)) (some reads (:predicates c)))]
                           (calculus-network c))
                         (when (some reads stp/network-predicates) [metric-network])
                         (when (some reads sign/sign-predicates) [sign-network])))))))

(defn- triggers?
  "Does a fact on `f` move the network `net`: `f` or a predicate it specializes is one of
  its triggers?"
  [tx net f]
  (boolean (and (symbol? f) (some #(contains? (:triggers net) %) (tax/genls-global tx f)))))

(defn- governing
  "The contexts storing a fact on a trigger of `net` or on a predicate specializing one,
  closed under `tax/meet-closure`: every context whose network differs from the
  networks of the contexts it sees through `genlCx`.  Read off the predicate extent's
  children, so the cost is the contexts, not the facts."
  [kb net]
  (let [tx  (reasoning/taxonomy kb)
        idx (:index kb)
        fs  (into #{} (mapcat #(tax/specs-global tx %)) (:triggers net))]
    (tax/meet-closure tx (into #{} (mapcat #(first (reads/as-stored-contexts-with-functor-global idx %))) fs))))

;; ---- what a settle moved --------------------------------------------------

(defn- fact-nodes
  "The nodes the fact `body` names that `net`'s regions are read from: `(:seeds net)`'s
  answer, else the first two arguments of a fact of `net`'s own predicates, or `::all`
  for a fact the network reads some other way."
  [net body]
  (let [[f a b] body]
    (cond
      (:seeds net) (or ((:seeds net) body) ::all)
      (and (contains? (:own net) f) (< 2 (count body)) ((:node? net) a) ((:node? net) b))
      (hash-set a b)
      :else ::all)))

(defn- tasks
  "`{[network context] nodes}`: the networks and governing contexts the handles `hs` move,
  each with the nodes the moving facts name, or `::all`.  A fact moves a network it
  triggers at each governing context that sees its context.  A `genlCx` edge, a `genl` edge
  into a trigger and an `except` hiding a fact move every governing context of the
  networks.  `again` receives the members of each placed `(contradicts …)` among `hs`,
  which the settle reads as moved."
  [kb nets gov hs again]
  (let [tx   (reasoning/taxonomy kb)
        recs (:records kb)
        all  (fn [acc] (reduce (fn [acc net] (reduce #(assoc %1 [net %2] ::all) acc (gov net))) acc nets))
        add  (fn [acc k nodes] (update acc k #(cond (= ::all %) ::all (= ::all nodes) ::all
                                                    :else (into (or % #{}) nodes))))]
    (reduce
     (fn [acc h]
       (let [s (p/get-sentex recs h)
             b (when (and s (nil? (:antecedent s))) (sx/underlying-body (:sentence s)))
             f (when (sequential? b) (first b))]
         (cond
           (not (symbol? f)) acc
           (= 'contradicts f) (do (vswap! again into (keep sx/handle-id) (rest b)) acc)
           (= 'genlCx f)      (reduced (all {}))
           (= 'genl f)        (if (some #(triggers? tx % (nth b 2 nil)) nets) (reduced (all {})) acc)
           (kb/except-target (:sentence s)) (reduced (all {}))
           :else
           (let [c (:context s)]
             (reduce (fn [acc net]
                       (if (triggers? tx net f)
                         (reduce (fn [acc g]
                                   (if (contains? (tax/context-up tx g) c)
                                     (add acc [net g] (fact-nodes net b))
                                     acc))
                                 acc (gov net))
                         acc))
                     acc nets)))))
     {} hs)))

(defn- split-support
  "`[members grounds]` of the handles `hs`: a ground is a `genl` or `genlCx` edge or a
  unit-table row."
  [kb hs]
  (let [recs (:records kb)
        g?   #(contains? ground-functors (some-> (p/get-sentex recs %) :sentence nm/functor))]
    [(into #{} (remove g?) hs) (into #{} (filter g?) hs)]))

(defn- regions-at
  "Every region `(:regions net)` reads at `ctx` over `nodes` (nil for every component), as
  `[members {:net :context :region :grounds}]`.  The read takes the network reading
  (`tax/*network-belief*`): a member a placed defeat hides from belief stays in the
  network, so a region does not dissolve under its own verdict."
  [kb net ctx nodes]
  (binding [tax/*network-belief* true]
    (for [r ((:regions net) kb ctx (when-not (= ::all nodes) nodes))
          :let [[ms gs] (split-support kb (:members r))]
          :when (seq ms)]
      [ms {:net net :context ctx :region r :grounds gs}])))

(defn- members-key
  "The content key of the handle set `hs`: the sentences of its members in content order."
  [kb hs]
  (nm/sort-by-content-key identity (map #(:sentence (p/get-sentex (:records kb) %)) hs)))

(defn- foreign?
  "Is the nogood over `members` one another family places (`decide/placed-kind`)?"
  [kb members]
  (some? (decide/placed-kind kb members)))

(defn- file-entry!
  "File the ledger entry of the placed `(contradicts …)` at `h`, which the region `found`
  holds, and log it at :warn."
  [kb {:keys [net region]} h]
  (let [sx (p/get-sentex (:records kb) h)
        e  (merge {:violation (:files net) :context (:context sx) :sentence (:sentence sx)}
                  ((:entry net) region (:context sx)))]
    (trove/log! {:level :warn :id ::unsatisfiable-region :data e})
    (violations/report-without-run kb e)))

(defn- covering-tasks
  "The `[network context nodes]` triples where the members `ms` can make one region: a
  network a member's functor triggers, at a governing context that sees every member,
  over the nodes the members name (`fact-nodes`)."
  [kb nets gov ms]
  (let [tx   (reasoning/taxonomy kb)
        recs (:records kb)
        sxs  (keep #(p/get-sentex recs %) ms)
        bs   (map #(sx/underlying-body (:sentence %)) sxs)]
    (when (= (count sxs) (count ms))
      (for [net  nets
            :when (some #(triggers? tx net (nm/functor %)) bs)
            g    (gov net)
            :when (let [up (tax/context-up tx g)] (every? #(contains? up (:context %)) sxs))]
        [net g (reduce (fn [acc b] (let [n (fact-nodes net b)]
                                     (if (or (= ::all acc) (= ::all n)) ::all (into acc n))))
                       #{} bs)]))))

(defn- defeat-readers
  "`[class-of forced? sentence-of]` over `kb`'s TMS labels and forced-monotonic reading."
  [kb]
  (let [tms    (reasoning/tms kb)
        recs   (:records kb)
        tax    (reasoning/taxonomy kb)
        global (decide/global-reading tax)]
    [(fn [h] (or (jtms/defeat-class tms h) :default))
     (fn [h] (boolean (when-let [s (some-> (p/get-sentex recs h) :sentence)]
                        (decide/forced-literal? kb s global))))
     (fn [h] (some-> (p/get-sentex recs h) :sentence))]))

(defn- defeat-nogoods
  "The member sets of the conflicts the region `f` of `net` gives a defeat verdict over
  (`(:defeat-cycles net)`), each through a weaker member over the region's strictly
  stronger facts, the region's grounds read beside its members.  Empty for a network with
  no cycle search."
  [kb net f members]
  (if-let [cycles (:defeat-cycles net)]
    (let [[class-of forced? sentence-of] (defeat-readers kb)]
      (into [] (map :members)
            (cycles kb (:context f) (:region f) members (:grounds f)
                    class-of forced? sentence-of)))
    []))

(defn- mixed-source?
  "Does the region's unsatisfiability come from a metric problem refused for spanning more
  than one dimension?  The mixed pair family decides that conflict (`stp/unsatisfiable-regions`),
  so the region places no verdict of its own."
  [region]
  (boolean (some #(and (= :metric (:source %)) (seq (:dimensions %))) (:sources region))))

(defn place-moved!
  "Place the conflicted regions the settle moved, and drop each placement no longer read.
  `region` is a delay of the relabelled handles, forced only when a network is registered;
  `extra` the members no relabel recorded.  A region places its verdict
  (`chain/place-nogood!`), except one with a cycle search, one of a single member, and one
  whose unsatisfiability comes from a metric problem refused for spanning more than one
  dimension.  A region whose strictly stronger facts are unsatisfiable alone places no
  verdict (`:stronger-unsat?`).  A placement no region reads is dropped
  (`chain/unplace-nogood!`).  Returns `{:placed :dropped}`; see docs/qcn.md."
  [kb region extra]
  (let [left (region/take-left! kb)
        nets (checked-networks kb)]
    (when (seq nets)
      (let [[class-of forced? sentence-of] (defeat-readers kb)
            strong-alone? (fn [net f]
                            (when-let [f? (:stronger-unsat? net)]
                              (f? kb f class-of forced? sentence-of)))
            gov    (memoize #(governing kb %))
            again  (volatile! #{})
            moved  (-> (set @region) (into extra) (into left))
            ts     (tasks kb nets gov moved again)
            ts     (if (seq @again) (merge-with (fn [a b] (if (or (= ::all a) (= ::all b)) ::all (into a b)))
                                                ts (tasks kb nets gov @again (volatile! #{})))
                       ts)
            order  (fn [[net g]] [(:name net) (nm/print-key g)])
            ;; One conflict can be read through more than one network: the Allen network
            ;; names the point clash as its source, and the point network places the
            ;; defeat.  Keep each network's region, so the cycles of a region another
            ;; network's region covers are still searched.
            regions (for [[k nodes] (sort-by (comp order key) ts)
                          hit (regions-at kb (first k) (second k) nodes)]
                      hit)
            found   (reduce (fn [m [ms f]]
                              (let [k [ms (:name (:net f))]]
                                (if (contains? m k) m (assoc m k [ms f]))))
                            {} regions)
            ordered (sort-by (fn [[_ f]] [(:name (:net f)) (nm/print-key (:context f))])
                             (vals found))
            mine    (reduce (fn [m [ms f]]
                              (if (or (contains? m ms) (foreign? kb ms)) m (assoc m ms f)))
                            {} ordered)
            cycles  (into {}
                          (for [[ms f] (nm/sort-by-content-key #(members-key kb (first %)) ordered)
                                cs    (defeat-nogoods kb (:net f) f ms)
                                :when (not (foreign? kb cs))]
                            [cs (assoc f :cycle? true)]))
            kept   (into (set (keys mine)) (keys cycles))
            entries (concat (for [[ms f] mine]
                              [ms (assoc f :region? true :cycle? (contains? cycles ms))])
                            (for [[cs f] cycles :when (not (contains? mine cs))]
                              [cs (assoc f :region? false :cycle? true)]))
            made   (into []
                         (mapcat (fn [[ms {:keys [grounds net region? cycle?] :as f}]]
                                   (let [opts (when (and (not cycle?)
                                                         (or (:defeat-cycles net)
                                                             (= 1 (count ms))
                                                             (mixed-source? (:region f))
                                                             (strong-alone? net f)))
                                                {:verdict? false})
                                         hs   (chain/place-nogood! kb ms grounds nil opts)]
                                     (when region?
                                       (doseq [h hs
                                               :when (= 'contradicts
                                                        (nm/functor (:sentence (p/get-sentex (:records kb) h))))]
                                         (file-entry! kb f h)))
                                     hs)))
                         (nm/sort-by-content-key #(members-key kb (first %)) entries))
            scope  (-> #{} (into (filter #(p/get-sentex (:records kb) %)) moved)
                       (into @again) (into (mapcat (comp first key)) found))
            stale  (into #{} (comp (mapcat #(chain/placed-member-sets kb %))
                                   (remove #(contains? kept %))
                                   (remove #(foreign? kb %)))
                         scope)
            seen   (set (keys ts))
            gone   (into [] (remove (fn [ms]
                                      (some (fn [[net g nodes]] (some #(= ms (first %)) (regions-at kb net g nodes)))
                                            (remove (fn [[net g]] (seen [net g]))
                                                    (covering-tasks kb nets gov ms)))))
                         (nm/sort-by-content-key #(members-key kb %) stale))]
        (doseq [ms gone] (chain/unplace-nogood! kb ms))
        {:placed made :dropped gone}))))

;; ---- reading the stored placements -----------------------------------------

(defn- placement
  "`{:handle :sentence :context :members}` of the believed `(contradicts …)` at `c` when
  it is a region placement of a network `nets` holds: placed under the nogood informant,
  over members no other family places, each on a predicate one of `nets` reads.  nil
  otherwise."
  [kb nets c]
  (let [recs (:records kb)
        tms  (reasoning/tms kb)
        tx   (reasoning/taxonomy kb)
        s    (p/get-sentex recs c)
        ms   (when (and s (= 'contradicts (nm/functor (:sentence s))) (jtms/in? tms c))
               (into #{} (keep sx/handle-id) (rest (:sentence s))))]
    (when (and (seq ms)
               (some #(= chain/nogood-informant (:informant (jtms/justification tms %)))
                     (jtms/supports tms c))
               (every? (fn [m] (let [ms' (p/get-sentex recs m)
                                     f   (some-> ms' :sentence sx/underlying-body nm/functor)]
                                 (some #(triggers? tx % f) nets)))
                       ms)
               (not (foreign? kb ms)))
      {:handle c :sentence (:sentence s) :context (:context s) :members ms})))

(defn- entry-of
  "The ledger entry filed for the placement `pl`, or one naming its sentence and context
  alone when the ledger no longer holds it."
  [kb {:keys [sentence context]}]
  (or (violations/newest-filed kb #(and (= sentence (:sentence %)) (= context (:context %))))
      {:context context :sentence sentence :detail {}}))

(defn write-region
  "The region placement naming a handle of `new` that the write made, the first by its
  members' content key (`members-key`): `{:handle :sentence :context :members :entry}`,
  `:entry` the ledger entry filed for it.  nil when no believed region placement names one."
  [kb new]
  (let [nets (checked-networks kb)
        idx  (:index kb)]
    (when (seq nets)
      (some->> (into #{} (comp (mapcat #(reads/as-stored-with-terms idx [(sx/sentex-handle %)]))
                               (keep #(placement kb nets %)))
                     new)
               (nm/sort-by-content-key #(members-key kb (:members %)))
               first
               (#(assoc % :entry (entry-of kb %)))))))

(defn fed-entries
  "The ledger entries of the region placements among the believed `handles`, by their
  members' content key: what a feed event carries under `:unsatisfiable`."
  [kb handles]
  (let [nets (checked-networks kb)]
    (if (empty? nets)
      []
      (->> (keep #(placement kb nets %) handles)
           (nm/sort-by-content-key #(members-key kb (:members %)))
           (mapv #(entry-of kb %))))))
