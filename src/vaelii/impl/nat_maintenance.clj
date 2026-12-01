;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.nat-maintenance
  "The reified-NAT maintenance the write paths run once their own work is done:
  `reconcile-assert` after a sentence is stored, `reconcile-revivals!`,
  `collect-orphans!` and `reconcile-formula-positions` after a teardown.  Requires `nat`, `context-nat`, `chain`, `settle` and `special`; the
  teardown entry point `retract!` is an argument, since the engine never requires
  `vaelii.core`.  See docs/nat.md and docs/context-nat.md."
  (:require [taoensso.trove :as trove]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.context-nat :as context-nat]
            [vaelii.impl.integrate :as integrate]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.point-order :as po]
            [vaelii.impl.settle :as settle]
            [vaelii.impl.special :as special]
            [vaelii.impl.timepoint :as tp]
            [vaelii.impl.wiring :as wiring]))

;; ---- computed genlCx edges: the merges they license -----------------------

(def ^:private max-producer-rounds
  "How many settles' belief moves `settle-computed-edges` reconciles before it logs
  `::producer-rounds` and leaves the last settle's moves unread."
  8)

(defn- settle-computed-edges
  "Settle once when a computed `genlCx` edge was built (`built?`), seeding no chaining
  when the write that entails the edge does not chain: `opts`' `:chain?`, or inside a mint
  the enclosing write's (`nat-read/*mint-chains?*`).  The producer runs after that write
  has settled.  The restatements a merge the producer derived stored are re-chained
  first (`special/take-producer-seeds!`).  The belief moves that settle makes are
  reconciled and settled in turn (`context-nat/reconcile-moves`), for at most
  `max-producer-rounds` settles."
  [kb built? opts]
  (loop [built? built? n 0]
    (when built?
      (settle/rechain-seeds kb (special/take-producer-seeds!))
      (settle/settle-write kb (if nat-read/*minting?* nat-read/*mint-chains?* (:chain? opts true)))
      (if (< n max-producer-rounds)
        (recur (context-nat/reconcile-moves kb (special/take-producer-moves!)) (inc n))
        (trove/log! {:level :warn :id ::producer-rounds
                     :msg  (str "structural genlCx reconciliation built an edge in each of "
                                max-producer-rounds " rounds; the last settle's moves are not read")
                     :data {:rounds n}}))))
  nil)

;; ---- the assert path ------------------------------------------------------

(defn- reconcile-values!
  "Queue the constants whose correspondence derivations the stored or removed
  `sentences` move (`nat-read/note-values`, with the constants a sentence names when
  `uses?`), and settle, which drains them (`chain/sync-values!`, docs/nat.md, The
  corresponding predicate).  `seed?` is the write's `:chain?`."
  [kb sentences uses? seed?]
  (when (nat-read/note-values kb sentences uses?)
    (settle/settle-write kb seed?)))

(defn reconcile-formula-positions
  "Re-decide the hold of the rules a `formula` position moved by the stored or removed
  `sentences` decides (`nat/formula-declared-predicates`,
  `chain/reconcile-formula-positions!`, docs/nat.md, The corresponding predicate), then
  re-chain what that made, settle, and build the structural `genlCx` edges the settle's
  belief moves call for (`settle-computed-edges`).  Under `wiring/*defer-settle?*` it
  re-chains only, and the batch's closing settle settles and builds the edges
  (`reconcile-moves!`)."
  [kb sentences]
  (when-let [preds (seq (nat/formula-declared-predicates kb sentences))]
    (when-let [new (chain/reconcile-formula-positions! kb preds)]
      (when (seq new) (settle/rechain-seeds kb new))
      (when-not wiring/*defer-settle?*
        (settle/settle kb)
        (when (nat/any-reified-constants? kb)
          (settle-computed-edges kb (context-nat/reconcile-moves kb (special/take-producer-moves!)) nil))))))

(defn- derive-collision-merges
  "Derive each merge `nat/collision-merges` finds for `sentence`
  (`special/place-collision-merges!`), then re-chain what that stored and settle.  Returns
  the merge sentences stored new."
  [kb sentence seed?]
  (let [{:keys [merges new eqs]} (special/place-collision-merges! kb sentence)]
    (when (pos? merges)
      (settle/rechain-seeds kb new)
      (settle/settle-write kb seed?))
    (distinct eqs)))

;; ---- re-placing result memberships at a moved existence interval ---------

(defn- re-place-value!
  "Re-place the result memberships of the reified value constant `k` and apply the network
  removals of the copies left at the old placement.  A no-op for a symbol that is not a
  reified object constant."
  [kb k]
  (when (nat-read/reified-object-symbol? k)
    (when-let [r (nat/re-place-result-types! kb k)]
      (integrate/apply-removals! kb r))))

(defn- re-place-applications!
  "Re-place the result memberships of every constant minted for each function of `fs`."
  [kb fs]
  (doseq [f fs, [_ k] (nat/minted-applications kb f)]
    (re-place-value! kb k)))

(defn- re-place-context!
  "Re-place the result memberships of the constants whose `result` declaration holds in
  `context`."
  [kb context]
  (re-place-applications! kb (distinct (map #(second (:sentence %))
                                            (kb/sentexes-matching kb (list 'result '?f '?t) context)))))

(defn- re-place-time!
  "Re-place the result memberships of the constants whose existence names the time `t`
  (`nat/bounded-values`), or whose declaring context's time is `t`.  Then do the same for
  each time `t` is a part of, and for each time whose start or end is `t`."
  [kb t]
  (loop [open [t], seen #{}]
    (when-let [t (peek open)]
      (if (contains? seen t)
        (recur (pop open) seen)
        (let [seen (conj seen t)
              up   #(map (fn [sx] (nth (:sentence sx) %2)) (kb/sentexes-matching kb %1 '?ctx))]
          (run! #(re-place-value! kb %) (nat/bounded-values kb t))
          (run! #(re-place-context! kb %) (up (list 'cxTimeOf '?c t) 1))
          (recur (into (pop open) (concat (up (list 'partOf t '?w) 2)
                                          (up (list 'startOf '?x t) 1)
                                          (up (list 'endOf '?x t) 1)))
                 seen))))))

(defn- re-place-for!
  "Re-place the result memberships a `sentence` stored in `context` (`stored?`) or removed
  from it moves.  A bound (`nat/existence-predicate?`), or a `natFormula` stated outside a
  mint, moves its value.  A `cxTimeOf` or a `genlCx` edge moves the constants declared in
  or below its context, and a declaration its minted applications.  A `partOf`, an
  `intermittent_time` or a point-order link (`po/link-heads`) moves the constants whose
  existence or context time names a time it names.  A `genlCx` edge or a link re-places
  nothing on a KB storing no declaration (`nat/any-result-declarations?`)."
  [kb sentence context stored?]
  (when (sequential? sentence)
    (let [[head x y] sentence]
      (case head
        (startDate endDate timeOf) (re-place-value! kb x)
        natFormula (when (and stored? (not nat-read/*minting?*)) (re-place-value! kb x))
        cxTimeOf (re-place-context! kb x)
        genlCx (when (nat/any-result-declarations? kb)
                 (re-place-applications! kb (nat/result-functions-below kb x)))
        partOf (re-place-time! kb y)
        intermittent_time (re-place-time! kb x)
        (result genlResult) (when (symbol? x) (re-place-applications! kb [x]))
        (cond
          (contains? po/link-heads head)
          (when (nat/any-result-declarations? kb)
            (doseq [a (rest sentence)
                    :let [t (or (tp/thing-of a) a)]
                    :when (symbol? t)]
              (re-place-time! kb t)))

          (and (nat-read/reified-object-symbol? x) (nat/existence-predicate? kb head context))
          (re-place-value! kb x))))))

(defn- reconcile-reified
  "The reified-constant maintenance of `reconcile-assert` for `sentence` stored in
  `context`, and in turn for each merge its collision repair stored."
  [kb sentence context opts]
  (doseq [eq (derive-collision-merges kb sentence (:chain? opts true))]
    (reconcile-reified kb eq context opts))
  (re-place-for! kb sentence context true)
  (reconcile-values! kb [sentence] true (:chain? opts true))
  (settle-computed-edges kb (context-nat/reconcile-genlCx kb sentence (special/take-producer-moves!))
                         opts))

(defn reconcile-assert
  "The reified-NAT maintenance a just-stored `sentence` calls for, run after its own
  chaining has settled: the collision repair (`derive-collision-merges`), the re-placement
  of the result types a declaration, a stated map, a bound or a time moves
  (`re-place-for!`), the correspondence derivations it moves (`reconcile-values!`), then
  the structural `genlCx` edges `context-nat/reconcile-genlCx` builds, settled, when
  constants or rewrite rows are stored; and on every KB the rules a `formula` position it
  moves holds or releases (`reconcile-formula-positions`).  `opts` is the assert's;
  `context` is where `sentence` is stored."
  [kb sentence context opts]
  (when (sequential? sentence)
    (when (or (nat/any-reified-constants? kb) (nat-read/named-values-reachable? kb))
      (reconcile-reified kb sentence context opts))
    (reconcile-formula-positions kb [sentence])))

;; ---- the teardown path ----------------------------------------------------

(defn reconcile-revivals!
  "Re-place the result memberships the removed sentexes moved (`re-place-for!`), rebuild
  the structural `genlCx` edges the belief moves of a teardown and its removed sentexes
  (`sink`) call for, and settle what it built
  (`context-nat/reconcile-revivals`, docs/context-nat.md)."
  [kb sink]
  (when (nat/any-reified-constants? kb)
    (doseq [sx @sink] (re-place-for! kb (:sentence sx) (:context sx) false)))
  (settle-computed-edges
   kb (context-nat/reconcile-revivals kb (special/take-producer-moves!) (map :sentence @sink)) nil))

(defn reconcile-moves!
  "Rebuild the structural `genlCx` edges the belief moves a settle recorded call for
  (`context-nat/reconcile-moves`), and settle what it built: the close of a deferred
  batch, whose writes settled nothing."
  [kb]
  (settle-computed-edges kb (context-nat/reconcile-moves kb (special/take-producer-moves!)) nil))

(def ^:dynamic ^:private *in-orphan-removal?*
  "Bound true while `remove-orphaned-nats!` retracts orphaned reified NAT bookkeeping, so
  the nested retractions do not re-enter the sweep."
  false)

(defn- remove-orphaned-nats!
  "Retract the bookkeeping of every reified constant that is an orphan, to a fixpoint
  (docs/nat.md, Rename and remove).  `sink` is the teardown's removal record
  (`integrate/*removed-sink*`): each round's candidates are the constants the sentexes
  removed since the last round named, and this round's retractions append to it.  The
  first round adds the constants whose map supports a believed `kept` handle
  (`nat/support-maps`).  A nil `sink` asks the whole KB each round.  `retract!`
  takes each handle out.  At most 64 rounds."
  [kb sink kept retract!]
  (binding [*in-orphan-removal?* true]
    (loop [mark 0 guard 0]
      (let [removed (when sink @sink)
            extra   (when (zero? guard) (nat/support-maps kb kept))
            orphans (if sink
                      (nat/orphans-named-by kb (subvec removed mark) extra)
                      (nat/orphaned-constants kb))
            ;; realized before the first retraction: the bookkeeping test reads the
            ;; bookkeeping this loop retracts
            handles (vec (distinct (mapcat #(nat/bookkeeping-handles kb %) orphans)))]
        (when (and (seq handles) (< guard 64))
          (doseq [h handles] (retract! kb h))
          (recur (count removed) (inc guard)))))))

(defn- respell-stranded!
  "Re-spell the uses of each object constant whose `natFormula` map is in the removal
  record `sink` and that uses still name (`chain/reconcile-stranded!`), then re-chain
  what that made and settle.  One pass over `sink`."
  [kb sink]
  (let [maps (into [] (comp (keep #(nat/departed-map (:sentence %))) (distinct)) @sink)]
    (when-let [new (and (seq maps) (chain/reconcile-stranded! kb maps))]
      (when (seq new) (settle/rechain-seeds kb new))
      (settle/settle kb))))

(defn collect-orphans!
  "Re-spell the uses a removed `natFormula` map left naming its constant
  (`respell-stranded!`), re-derive the values a removed declaration or corresponding
  fact moves (`reconcile-values!`), then collect the reified constants a teardown orphaned
  (docs/nat.md, Rename and remove).  `retract!` and `edit!`, and the rollback of a single
  refused `assert`, pass their removal record `sink`; `rollback-batch!` passes none, and
  the sweep asks the whole KB.  The sweep runs only when `nat/any-reified-constants?`
  holds.  Neither runs inside the sweep's own retractions.  `kept` names the handles the
  teardown retracted, which the sweep reads when they stay believed."
  ([kb retract!] (collect-orphans! kb nil nil retract!))
  ([kb sink kept retract!]
   (when-not *in-orphan-removal?*
     (when sink
       (respell-stranded! kb sink)
       (reconcile-values! kb (map :sentence @sink) false true))
     (when (nat/any-reified-constants? kb)
       (remove-orphaned-nats! kb sink kept retract!)))))
