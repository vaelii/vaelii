;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.overlay.kv
  "`OverlayKv` — a composite `KvBackend` layering a private **writable** overlay over a
  shared **read-only** base: reads resolve overlay-first and fall through to the base,
  writes land only in the overlay, and the base is never mutated.  A durable base's
  directory holds the exclusive single-writer lock (`vaelii.impl.overlay.mount`).

  This is the index half of the `:overlay` backend (record half:
  `vaelii.impl.overlay.store`); `KvIndexStore` writes every index family through it.

  ## The merge model, per key

  * **Sets.**  `members(K) = (base(K) ∪ overlay(K)) − removed(K)`; `[::removed K]` holds
    the base members the fork took out, and `[::own-base m]` a shared member the fork also
    holds, so a base removal does not subtract it twice.
  * **Counts.**  `[::count-delta K]` holds `merged-count − base-count` for a touched
    handle-set key (`kv/handle-key?`); `kv-count` adds the base's `kv-count`, and other
    set keys carry no delta.
  * **Counters.**  A counter not put whole holds `[::counter K]`, a delta over the base
    value; a whole-put counter is an explicit overlay scalar, incremented and decremented
    in place; `[::counter-deleted K]` marks a deleted counter absent.
  * **Scalars.**  An overlay value shadows the base's; `[::deleted-keys]` holds the hidden
    scalar keys.
  * **Wholesale clear.**  `kv-clear!` empties the overlay and sets `::cleared`, after
    which every base key reads absent; a set put stores the full count as its delta and a
    delete removes the key, count delta, counter and deleted-key marks, neither recording
    base maps.  That is what makes `reindex` work on a fork.

  Bookkeeping lives in the overlay under reserved keys (`::cleared`, `::deleted-keys`,
  `[::removed K]`, `[::count-delta K]`, `[::hidden m]`, `[::own-base m]`,
  `[::counter K]`, `[::counter-deleted K]`, `[::hidden-counter h]`); `::old-sentex` is
  transient and cleared on remount.

  `kv-member?` probes both sides without building the merged set, and `kv-intersect`
  hands an all-inherited narrowing to the base, which keeps the firing-path membership
  check O(1) across the protocol.

  **Single writer.**  Pure runs one (docs/storage.md).  The instance lock is held around
  the whole of `kv-batch`, so an incidental reader beside the writer sees a batch whole
  or not at all."
  (:require [clojure.set :as set]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.protocols :as p]))

;; ---- reserved bookkeeping keys --------------------------------------------

(def ^:private cleared-key ::cleared)
(def ^:private deleted-keys-key ::deleted-keys)
(def ^:private old-sentex-key ::old-sentex)

(defn- removed-key [k] [::removed k])
(defn- count-delta-key [k] [::count-delta k])
(defn- hidden-key [m] [::hidden m])
(defn- own-base-key [m] [::own-base m])
(defn- counter-key [k] [::counter k])
(defn- counter-deleted-key [k] [::counter-deleted k])
(defn- hidden-counter-key [h] [::hidden-counter h])

(defn- reserved-key? [k]
  (or (= k cleared-key)
      (= k deleted-keys-key)
      (= k old-sentex-key)
      (and (vector? k)
           (contains? #{::removed ::count-delta ::hidden ::own-base ::counter
                        ::counter-deleted ::hidden-counter}
                      (first k)))))

(defn- summary-key?
  "Is `k` a key of the base-summary family (`vaelii.impl.summary`)?  The family is the
  base's record bookkeeping, not an index over the sentexes, so a fork's projection leaves
  it out."
  [k]
  (and (vector? k) (= :base-summary (first k))))

;; ---- the merged contents --------------------------------------------------

(defn- cleared? [overlay] (some? (p/kv-get overlay cleared-key)))

(defn index-cleared?
  "Has the fork whose own index half is the `KvBackend` `own` cleared it — a `reindex`,
  after which the base's index reads absent and the fork's index is wholly its own?"
  [own]
  (cleared? own))

(defn old-sentex
  "The retained old sentex for event token `tok` in `okv`'s index overlay, or nil."
  [okv tok]
  (let [lock (:lock okv)]
    (locking lock
      (get (p/kv-get (:overlay okv) old-sentex-key) tok))))

(defn remember-old!
  "Retain `sx` for event token `tok` in `okv`'s index overlay."
  [okv tok sx]
  (let [lock (:lock okv)]
    (locking lock
      (let [own (:overlay okv)
            m   (or (p/kv-get own old-sentex-key) {})]
        (p/kv-put own old-sentex-key (assoc m tok sx)))))
  nil)

(defn remember-olds!
  "Retain each `[tok sx]` in `entries` in `okv`'s index overlay."
  [okv entries]
  (let [lock (:lock okv)]
    (locking lock
      (let [own (:overlay okv)
            m   (or (p/kv-get own old-sentex-key) {})
            m'  (reduce (fn [acc [tok sx]] (assoc acc tok sx)) m entries)]
        (when (not= (count m) (count m'))
          (p/kv-put own old-sentex-key m')))))
  nil)

(defn forget-old!
  "Drop the retained old sentexes of event tokens `toks` from `okv`'s index overlay."
  [okv toks]
  (let [lock (:lock okv)]
    (locking lock
      (let [own (:overlay okv)
            m   (p/kv-get own old-sentex-key)]
        (when m
          (let [m' (apply dissoc m toks)]
            (if (seq m')
              (p/kv-put own old-sentex-key m')
              (p/kv-delete own old-sentex-key)))))))
  nil)

(defn forget-hidden-counters!
  "Drop counter keys `ks` from the hidden-counter entry for handle `h` in `okv`'s index
  overlay."
  [okv h ks]
  (when (seq ks)
    (let [lock (:lock okv)]
      (locking lock
        (let [own (:overlay okv)
              k   (hidden-counter-key h)
              m   (p/kv-get own k)
              m'  (apply disj m ks)]
          (if (seq m')
            (p/kv-put own k m')
            (p/kv-delete own k))))))
  nil)

(defn clear-raw!
  "Clear `okv`'s raw overlay under its lock."
  [okv]
  (let [lock (:lock okv)]
    (locking lock (p/kv-clear! (:overlay okv))))
  nil)

(defn clear-raw-keeping-olds!
  "Clear `okv`'s raw overlay under its lock while restoring the retained old-record map
  captured in the same critical section."
  [okv]
  (let [lock (:lock okv)]
    (locking lock
      (let [own (:overlay okv)
            olds (p/kv-get own old-sentex-key)]
        (p/kv-clear! own)
        (when (seq olds) (p/kv-put own old-sentex-key olds)))))
  nil)

(defn clear-old!
  "Drop every retained old sentex from `okv`'s index overlay, skipping the write when none
  is retained."
  [okv]
  (let [lock (:lock okv)]
    (locking lock
      (let [own (:overlay okv)]
        (when (p/kv-get own old-sentex-key)
          (p/kv-delete own old-sentex-key)))))
  nil)

(defn- shadowed?
  "Is the base's value at `k` invisible — wholesale-cleared, or a deleted scalar?"
  [overlay k]
  (or (cleared? overlay)
      (p/kv-member? overlay deleted-keys-key k)))

(defn- overlay-has? [overlay k] (some? (p/kv-get overlay k)))

(defn- set-valued?
  "Does the base hold a set at `k`?  A handle-key family holds a posting representation
  that `kv-get` returns as its own type, so the key shape decides it there."
  [base k]
  (let [v (p/kv-get base k)]
    (and (some? v) (or (set? v) (kv/handle-key? k)))))

(defn- base-set-count [base k]
  (if (set-valued? base k) (p/kv-count base k) 0))

(defn- inherited?
  "Is the merged contents at `k` the base's own value — nothing to merge in and nothing to
  take out?  A key the fork has not touched delegates to the base's own `kv-count` and
  `kv-members`."
  [overlay k]
  (and (not (shadowed? overlay k))
       (not (overlay-has? overlay k))
       (not (overlay-has? overlay (removed-key k)))))

(defn- merged-members [overlay base k]
  (if (inherited? overlay k)
    (p/kv-members base k)
    (let [own     (p/kv-members overlay k)
          removed (p/kv-members overlay (removed-key k))]
      (if (shadowed? overlay k)
        own
        (let [merged (into (if (set-valued? base k) (p/kv-members base k) #{}) own)]
          (if (seq removed) (set/difference merged removed) merged))))))

(defn- merged-count [overlay base k]
  (if (inherited? overlay k)
    (p/kv-count base k)
    (let [d (p/kv-get overlay (count-delta-key k))]
      (if (some? d)
        (+ (if (shadowed? overlay k) 0 (long (base-set-count base k))) (long d))
        (count (merged-members overlay base k))))))

(defn- merged-member?
  "Membership in the merged contents, transcribed from the merge rule."
  [overlay base k m]
  (if (shadowed? overlay k)
    (p/kv-member? overlay k m)
    (and (or (p/kv-member? overlay k m)
             (p/kv-member? base k m))
         (not (p/kv-member? overlay (removed-key k) m)))))

(defn- counter-value [overlay base k]
  (let [bv     (p/kv-get base k)
        base-n (if (and (not (shadowed? overlay k)) (number? bv)) (long bv) 0)
        d      (p/kv-get overlay (counter-key k))]
    (cond
      (some? d)
      (let [n (+ base-n (long d))]
        (if (and (p/kv-get overlay (counter-deleted-key k)) (zero? n)) nil n))
      (p/kv-get overlay (counter-deleted-key k)) nil
      :else bv)))

(defn- merged-get [overlay base k]
  (cond
    (overlay-has? overlay k) (p/kv-get overlay k)
    (or (some? (p/kv-get overlay (counter-key k)))
        (some? (p/kv-get overlay (counter-deleted-key k)))) (counter-value overlay base k)
    (shadowed? overlay k)    nil
    (number? (p/kv-get base k)) (counter-value overlay base k)
    :else (p/kv-get base k)))

;; ---- the write primitives -------------------------------------------------

(defn- count-delta-of [overlay k]
  (long (or (p/kv-get overlay (count-delta-key k)) 0)))

(defn- put-count-delta!
  "Store `k`'s merged-minus-base count, dropping the entry when it is zero and the key
  carries no overlay member, removal or shadow."
  [overlay k d]
  (if (and (zero? (long d))
           (not (overlay-has? overlay k))
           (not (overlay-has? overlay (removed-key k)))
           (not (shadowed? overlay k)))
    (p/kv-delete overlay (count-delta-key k))
    (p/kv-put overlay (count-delta-key k) (long d))))

(defn- bump-count-delta! [overlay k d]
  (put-count-delta! overlay k (+ (count-delta-of overlay k) (long d))))

(defn- remove-from-map! [overlay map-key k]
  (when (p/kv-member? overlay map-key k)
    (p/kv-remove-from-set overlay map-key k)
    (when (zero? (long (p/kv-count overlay map-key)))
      (p/kv-delete overlay map-key))))

(defn- record-map! [overlay map-key k]
  (p/kv-add-to-set overlay map-key k))

(defn- clear-removed! [overlay k]
  (when-let [s (seq (p/kv-members overlay (removed-key k)))]
    (doseq [m s] (remove-from-map! overlay (hidden-key m) k)))
  (p/kv-delete overlay (removed-key k)))

(defn- clear-own-maps! [overlay k]
  (when (set? (p/kv-get overlay k))
    (when-let [s (seq (p/kv-members overlay k))]
      (doseq [m s] (remove-from-map! overlay (own-base-key m) k)))))

(defn- record-hidden-counter! [overlay h k]
  (p/kv-add-to-set overlay (hidden-counter-key h) k))

(defn- put* [overlay base k v]
  (let [bv       (p/kv-get base k)
        set-v?   (set? v)
        base-set? (set-valued? base k)
        hk?      (kv/handle-key? k)]
    (p/kv-delete overlay (counter-key k))
    (p/kv-delete overlay (counter-deleted-key k))
    (clear-own-maps! overlay k)
    (clear-removed! overlay k)
    (cond
      (and set-v? (cleared? overlay))
      (do (p/kv-remove-from-set overlay deleted-keys-key k)
          (p/kv-put overlay k v)
          (if hk?
            (put-count-delta! overlay k (count v))
            (p/kv-delete overlay (count-delta-key k))))
      (and set-v? base-set?)
      (let [bm      (p/kv-members base k)
            vs      (set v)
            removed (set/difference bm vs)
            shared  (set/intersection bm vs)]
        (p/kv-delete overlay k)
        (p/kv-remove-from-set overlay deleted-keys-key k)
        (doseq [m removed]
          (p/kv-add-to-set overlay (removed-key k) m)
          (when hk? (record-map! overlay (hidden-key m) k)))
        (p/kv-put overlay k v)
        (if hk?
          (do (doseq [m shared] (record-map! overlay (own-base-key m) k))
              (put-count-delta! overlay k (- (count vs) (base-set-count base k))))
          (p/kv-delete overlay (count-delta-key k))))
      (and set-v? (some? bv))
      (do (p/kv-add-to-set overlay deleted-keys-key k)
          (p/kv-put overlay k v)
          (if hk?
            (put-count-delta! overlay k (count v))
            (p/kv-delete overlay (count-delta-key k))))
      set-v?
      (do (p/kv-remove-from-set overlay deleted-keys-key k)
          (p/kv-put overlay k v)
          (if hk?
            (put-count-delta! overlay k (count v))
            (p/kv-delete overlay (count-delta-key k))))
      :else
      (do (p/kv-delete overlay (count-delta-key k))
          (if base-set?
            (p/kv-add-to-set overlay deleted-keys-key k)
            (p/kv-remove-from-set overlay deleted-keys-key k))
          (p/kv-put overlay k v)))))

(defn- delete* [overlay base k]
  (let [bv        (p/kv-get base k)
        ov        (p/kv-get overlay k)
        hk?       (kv/handle-key? k)
        counter?  (or (some? (p/kv-get overlay (counter-key k)))
                      (some? (p/kv-get overlay (counter-deleted-key k)))
                      (number? bv)
                      (number? ov))
        base-set? (set-valued? base k)
        base-vis? (not (shadowed? overlay k))]
    (clear-own-maps! overlay k)
    (p/kv-delete overlay k)
    (clear-removed! overlay k)
    (cond
      (cleared? overlay)
      (do (p/kv-delete overlay (count-delta-key k))
          (p/kv-delete overlay (counter-key k))
          (p/kv-delete overlay (counter-deleted-key k))
          (p/kv-remove-from-set overlay deleted-keys-key k))
      counter?
      (let [base-n (if (and base-vis? (number? bv)) (long bv) 0)]
        (if (and (nil? bv) (not (cleared? overlay)))
          (do (p/kv-delete overlay (counter-key k))
              (p/kv-delete overlay (counter-deleted-key k)))
          (do (p/kv-put overlay (counter-key k) (- base-n))
              (p/kv-put overlay (counter-deleted-key k) true)
              (when-let [h kv/*unindex-handle*]
                (when (and base-vis? (number? bv) (pos? (long bv)))
                  (record-hidden-counter! overlay h k)))))
        (p/kv-remove-from-set overlay deleted-keys-key k))
      base-set?
      (let [bm (p/kv-members base k)]
        (p/kv-delete overlay (count-delta-key k))
        (doseq [m bm]
          (p/kv-add-to-set overlay (removed-key k) m)
          (when hk? (record-map! overlay (hidden-key m) k)))
        (when hk? (put-count-delta! overlay k (- (base-set-count base k))))
        (p/kv-remove-from-set overlay deleted-keys-key k))
      (some? bv)
      (do (p/kv-delete overlay (count-delta-key k))
          (p/kv-delete overlay (counter-key k))
          (p/kv-add-to-set overlay deleted-keys-key k))
      :else
      (do (p/kv-delete overlay (count-delta-key k))
          (p/kv-delete overlay (counter-key k))
          (p/kv-remove-from-set overlay deleted-keys-key k)))))

(defn- add-to-set*
  "Adding a member un-records it as removed.  A member the visible base already holds
  stays out of the overlay's own set: the base contributes it, so a base arrival's
  postings leave no overlay copy.  When both halves hold the member, `own-base` records
  the key so a later base removal of that member keeps the merged count."
  [overlay base k m]
  (let [hk?    (kv/handle-key? k)
        before (merged-member? overlay base k m)
        base?  (and (not (shadowed? overlay k)) (p/kv-member? base k m))
        own?   (p/kv-member? overlay k m)]
    (when (p/kv-member? overlay (removed-key k) m)
      (p/kv-remove-from-set overlay (removed-key k) m)
      (when hk? (remove-from-map! overlay (hidden-key m) k)))
    (when-not base? (p/kv-add-to-set overlay k m))
    (when (and hk? base? own?)
      (record-map! overlay (own-base-key m) k))
    (when (and hk? (not before)) (bump-count-delta! overlay k 1))))

(defn- remove-from-set*
  "Drop `m` from the overlay's own set, and — when the base contributes it to the merged
  contents — record it as removed.  The base is asked through `kv-member?`, never
  `kv-members`."
  [overlay base k m]
  (let [hk?    (kv/handle-key? k)
        before (merged-member? overlay base k m)]
    (p/kv-remove-from-set overlay k m)
    (when hk? (remove-from-map! overlay (own-base-key m) k))
    (when (and (not (shadowed? overlay k))
               (p/kv-member? base k m)
               (not (p/kv-member? overlay (removed-key k) m)))
      (p/kv-add-to-set overlay (removed-key k) m)
      (when hk? (record-map! overlay (hidden-key m) k)))
    (when (and hk? before) (bump-count-delta! overlay k -1))))

(defn- set-counter! [overlay k delta deleted?]
  (p/kv-put overlay (counter-key k) (long delta))
  (if deleted?
    (p/kv-put overlay (counter-deleted-key k) true)
    (p/kv-delete overlay (counter-deleted-key k))))

(defn- key-handle
  "The handle a `[:tax-installs h]` or `[:exception-keys h]` key is spelled with, or nil."
  [k]
  (when (and (vector? k) (contains? #{:tax-installs :exception-keys} (nth k 0 nil)))
    (let [h (nth k 1 nil)] (when (integer? h) h))))

(defn- note-handles!
  "Hand `note` each handle a set write at `k` names: member `m` of a handle set
  (`kv/handle-key?`), and the handle `k` is spelled with (`key-handle`)."
  [overlay note k m]
  (when-let [f @note]
    (when-let [h (if (and (integer? m) (kv/handle-key? k)) m (key-handle k))]
      (when-not (cleared? overlay) (f h)))))

(defn set-note!
  "Have the fork index half `okv` call `f` with each handle its set writes name."
  [okv f]
  (reset! (:note okv) f))

;; ---- base changes ----------------------------------------------------------

(defn forget-base-member!
  "Adjust `okv`'s bookkeeping for base handle `h` leaving the base store: for each set
  key whose removal record hides `h`, drop the record and raise its count delta; for each
  set key whose own members include `h` from the base, raise its count delta; and for
  each counter key whose delta moved when `h` was unindexed, raise the delta."
  [okv h]
  (let [lock    (:lock okv)
        overlay (:overlay okv)]
    (locking lock
      (when-let [ks (seq (p/kv-members overlay (hidden-key h)))]
        (doseq [k ks]
          (p/kv-remove-from-set overlay (removed-key k) h)
          (when (zero? (long (p/kv-count overlay (removed-key k))))
            (p/kv-delete overlay (removed-key k)))
          (when (kv/handle-key? k) (bump-count-delta! overlay k 1))))
      (p/kv-delete overlay (hidden-key h))
      (when-let [ks (seq (p/kv-members overlay (own-base-key h)))]
        (doseq [k ks] (bump-count-delta! overlay k 1))
        (p/kv-delete overlay (own-base-key h)))
      (when-let [ks (seq (p/kv-members overlay (hidden-counter-key h)))]
        (doseq [k ks]
          (p/kv-put overlay (counter-key k)
                    (inc (long (or (p/kv-get overlay (counter-key k)) 0)))))
        (p/kv-delete overlay (hidden-counter-key h)))))
  nil)

(defn unhide-member!
  "A base member `m` of set key `k` that a new base record names: drop the fork's removal
  record for it so the member is visible again.  A handle-set member the overlay also
  holds records `own-base` and lowers the delta, since the base's new member joins a set
  that already counts it."
  [okv k m]
  (let [lock    (:lock okv)
        overlay (:overlay okv)
        hk?     (kv/handle-key? k)]
    (locking lock
      (when-not (shadowed? overlay k)
        (if (p/kv-member? overlay (removed-key k) m)
          (do (p/kv-remove-from-set overlay (removed-key k) m)
              (when (zero? (long (p/kv-count overlay (removed-key k))))
                (p/kv-delete overlay (removed-key k)))
              (remove-from-map! overlay (hidden-key m) k)
              (when hk? (bump-count-delta! overlay k 1)))
          (when (and hk? (p/kv-member? overlay k m))
            (bump-count-delta! overlay k -1)
            (record-map! overlay (own-base-key m) k)))))))

;; ---- the decorator --------------------------------------------------------

(defrecord OverlayKv [overlay base lock note]
  p/KvBackend
  (kv-get  [_ k]   (locking lock (merged-get overlay base k)))
  (kv-put  [_ k v] (locking lock (put* overlay base k v)) nil)
  (kv-delete [_ k] (locking lock (delete* overlay base k)) nil)

  (kv-increment [_ k]
    (locking lock
      (let [ov (p/kv-get overlay k)]
        (if (some? ov)
          (let [n (inc (long ov))]
            (p/kv-put overlay k n)
            (p/kv-delete overlay (counter-deleted-key k))
            n)
          (let [bv     (p/kv-get base k)
                base-n (if (and (not (shadowed? overlay k)) (number? bv)) (long bv) 0)
                old    (long (or (p/kv-get overlay (counter-key k)) 0))
                d      (inc old)]
            (p/kv-put overlay (counter-key k) d)
            (p/kv-delete overlay (counter-deleted-key k))
            (+ base-n d))))))

  (kv-decrement [_ k]
    (locking lock
      (let [ov (p/kv-get overlay k)]
        (if (some? ov)
          (let [n (max 0 (dec (long ov)))]
            (p/kv-put overlay k n)
            (p/kv-delete overlay (counter-deleted-key k))
            n)
          (let [bv     (p/kv-get base k)
                base-n (if (and (not (shadowed? overlay k)) (number? bv)) (long bv) 0)
                old    (long (or (p/kv-get overlay (counter-key k)) 0))
                d      (dec old)
                n      (+ base-n d)]
            (when-let [h kv/*unindex-handle*]
              (when (and (not (shadowed? overlay k)) (number? bv) (pos? (long bv)))
                (record-hidden-counter! overlay h k)))
            (if (neg? n)
              (do (p/kv-put overlay (counter-key k) (- base-n))
                  (p/kv-delete overlay (counter-deleted-key k))
                  0)
              (do (p/kv-put overlay (counter-key k) d)
                  (p/kv-delete overlay (counter-deleted-key k))
                  n)))))))

  (kv-add-to-set      [_ k m] (locking lock (note-handles! overlay note k m) (add-to-set* overlay base k m)) nil)
  (kv-remove-from-set [_ k m]
    (locking lock (note-handles! overlay note k m) (remove-from-set* overlay base k m)) nil)
  (kv-members [_ k]   (locking lock (merged-members overlay base k)))
  (kv-member? [_ k m] (locking lock (merged-member? overlay base k m)))
  (kv-count   [_ k]   (locking lock (merged-count overlay base k)))

  (kv-intersect [_ ks]
    (locking lock
      (cond
        (empty? ks)                          #{}
        (every? #(inherited? overlay %) ks)  (p/kv-intersect base ks)
        :else (reduce set/intersection (map #(merged-members overlay base %) ks)))))

  (kv-batch [this ops]
    (locking lock
      (mapv (fn [[op k a]]
              (case op
                :put             (p/kv-put this k a)
                :delete          (p/kv-delete this k)
                :increment       (p/kv-increment this k)
                :decrement       (p/kv-decrement this k)
                :add-to-set      (p/kv-add-to-set this k a)
                :remove-from-set (p/kv-remove-from-set this k a)
                :counter-set     (let [[d del?] a] (set-counter! overlay k d del?) nil)
                (p/unknown-op! op)))
            ops)))

  (kv-entries [_]
    (locking lock
      (let [own-raw (p/kv-entries overlay)
            own-map (into {} (remove (comp reserved-key? first)) own-raw)
            base-es (when-not (cleared? overlay)
                      (into [] (keep (fn [[k v]]
                                       (when-not (or (summary-key? k)
                                                     (contains? own-map k)
                                                     (p/kv-member? overlay deleted-keys-key k))
                                         (if (set? v)
                                           (let [ms (merged-members overlay base k)]
                                             (when (seq ms) [k ms]))
                                           (let [mv (merged-get overlay base k)]
                                             (when (some? mv) [k mv]))))))
                            (p/kv-entries base)))
            own-es  (into []
                          (mapcat
                           (fn [[k v]]
                             (cond
                               (= k cleared-key) nil
                               (= k deleted-keys-key) nil
                               (= k old-sentex-key) nil
                               (and (vector? k) (= ::removed (first k))) nil
                               (and (vector? k) (= ::count-delta (first k))) nil
                               (and (vector? k) (= ::hidden (first k))) nil
                               (and (vector? k) (= ::own-base (first k))) nil
                               (and (vector? k) (= ::hidden-counter (first k))) nil
                               (and (vector? k) (= ::counter (first k)))
                               (let [ck (second k) mv (merged-get overlay base ck)]
                                 (when (some? mv) [[ck mv]]))
                               (and (vector? k) (= ::counter-deleted (first k)))
                               (let [ck (second k) mv (merged-get overlay base ck)]
                                 (when (some? mv) [[ck mv]]))
                               (set? v)
                               (let [ms (merged-members overlay base k)]
                                 (when (seq ms) [[k ms]]))
                               :else [[k v]])))
                          own-raw)
            by-k    (reduce (fn [m [k v]] (assoc m k v)) {} base-es)]
        (vec (reduce (fn [m [k v]] (assoc m k v)) by-k own-es)))))

  (kv-load [_ entries]
    (locking lock
      (doseq [[k v] entries] (put* overlay base k v)))
    nil)

  (kv-clear! [_]
    (locking lock
      (p/kv-clear! overlay)
      (p/kv-put overlay cleared-key true))
    nil))

(defn overlay-kv
  "Compose a writable `overlay` `KvBackend` over a read-only `base` one."
  [overlay base]
  (->OverlayKv overlay base (Object.) (atom nil)))

(defn overlay-kv?
  "Is `backend` one of these — i.e. is it already a fork's index half?"
  [backend]
  (instance? OverlayKv backend))

(defn- counter-key? [target k]
  (and (instance? OverlayKv target)
       (let [o (:overlay target) b (:base target)]
         (or (some? (p/kv-get o (counter-key k)))
             (some? (p/kv-get o (counter-deleted-key k)))
             (number? (p/kv-get b k))))))

(defn- explicit-counter? [target k]
  (and (instance? OverlayKv target)
       (number? (p/kv-get (:overlay target) k))))

(defn- layer-candidates
  "`{k members}` over the scratch overlays `layers`: each key one holds a value or a removal
  record at, with the set members it names there, `::scalar` for a counter or scalar, and
  `::all` for a key one tombstoned."
  [layers]
  (let [add (fn [acc k ms] (if (= ::all (acc k)) acc (update acc k #(into (if (set? %) % #{}) ms))))
        scalar (fn [acc k] (if (contains? acc k) acc (assoc acc k ::scalar)))]
    (reduce (fn [acc [k v]]
              (cond
                (= k deleted-keys-key) (reduce scalar acc v)
                (= k cleared-key) acc
                (= k old-sentex-key) acc
                (and (vector? k) (= ::removed (first k))) (add acc (second k) v)
                (and (vector? k) (= ::counter (first k))) (scalar acc (second k))
                (and (vector? k) (= ::counter-deleted (first k))) (scalar acc (second k))
                (and (vector? k) (= ::count-delta (first k))) acc
                (and (vector? k) (= ::hidden (first k))) acc
                (and (vector? k) (= ::own-base (first k))) acc
                (and (vector? k) (= ::hidden-counter (first k))) acc
                (set? v) (add acc k v)
                :else (scalar acc k)))
            {} (mapcat p/kv-entries layers))))

(defn align-ops
  "The `kv-batch` ops that make `target`'s merged contents equal `source`'s at every key
  the scratch overlays `layers` wrote, both `KvBackend`s that merge: a counter's delta is
  set, a scalar is put or deleted, and a set gains or loses each member a layer names
  there, or each member of either side at a key a layer tombstoned.  Applying the ops
  twice leaves the contents they left."
  [target source layers]
  (into []
        (mapcat
         (fn [[k ms]]
           (let [nv (p/kv-get source k) tv (p/kv-get target k)]
             (if (or (number? nv) (number? tv) (counter-key? target k))
               (if (= (some-> nv long) (some-> tv long))
                 nil
                 (cond
                   (explicit-counter? target k)
                   (cond (nil? nv) [[:delete k]]
                         :else [[:put k (long nv)]])

                   (counter-key? target k)
                   (let [o       (:overlay target)
                         b       (:base target)
                         bv      (p/kv-get b k)
                         base-n  (if (and (not (shadowed? o k)) (number? bv)) (long bv) 0)
                         n       (some-> nv long)
                         delta   (- (or n 0) base-n)]
                     [[:counter-set k [delta (nil? nv)]]])

                   (nil? nv) [[:delete k]]
                   :else [[:put k (long nv)]]))
               (let [ms (if (= ::all ms)
                          (into (set (p/kv-members source k)) (p/kv-members target k))
                          (when (set? ms) ms))]
                 (keep (fn [m]
                         (let [in-source? (p/kv-member? source k m) in-target? (p/kv-member? target k m)]
                           (cond (and in-source? (not in-target?)) [:add-to-set k m]
                                 (and in-target? (not in-source?)) [:remove-from-set k m])))
                       ms))))))
        (layer-candidates layers)))

(defn own-handles
  "Every handle the raw own layer `overlay` of a fork's index half names: each member of a
  handle set (`kv/handle-key?`) it holds or records a removal from, and the handle each
  key is spelled with (`key-handle`)."
  [overlay]
  (into #{}
        (mapcat (fn [[k v]]
                  (let [k (if (and (vector? k) (= ::removed (first k))) (second k) k)]
                    (concat (when (and (set? v) (kv/handle-key? k)) (filter integer? v))
                            (some-> (key-handle k) vector)))))
        (p/kv-entries overlay)))

(defn own-deltas
  "`{k {:added :removed :tombstoned?}}` for each key of family `tag` the raw own layer
  `overlay` of a fork's index half wrote: the members it holds, the base members it records
  as removed, and whether it shadows the base's value."
  [overlay tag]
  (let [of-tag? #(and (vector? %) (= tag (first %)))
        tomb    (set (filter of-tag? (p/kv-members overlay deleted-keys-key)))
        ks      (into tomb (keep (fn [[k _]]
                                   (cond (of-tag? k) k
                                         (and (vector? k) (= ::removed (first k)) (of-tag? (second k)))
                                         (second k))))
                      (p/kv-entries overlay))]
    (into {} (map (fn [k] [k {:added       (set (p/kv-members overlay k))
                              :removed     (set (p/kv-members overlay (removed-key k)))
                              :tombstoned? (contains? tomb k)}]))
          ks)))
