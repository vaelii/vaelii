;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.overlay.follow
  "The registry a base record store notifies of its writes and the per-fork queue of
  handle deltas those writes append.  The base holds each `Follower` through a weak
  reference, so a dropped fork leaves the registry with no `close!` owed.  A base arrival
  never waits on a fork; a base removal or replacement waits on the fork's overlay lock to
  retain the old record.  A fork applies its queue before its next read
  (`apply-pending!`) or write (`apply-pending-for-write!`), and
  `vaelii.impl.overlay.rebase` installs the function that applies it.  See
  docs/overlay.md."
  (:require [vaelii.impl.overlay.kv :as okv]))

(def ^:dynamic *applying*
  "True on the thread applying a fork's queued deltas, so a read the application makes
  does not re-enter the application."
  false)

(defrecord Follower [id queue kb apply-fn base-kb old-index needs-old? closed?])

(defonce ^{:private true :tag 'java.util.concurrent.atomic.AtomicLong} id-counter
  (java.util.concurrent.atomic.AtomicLong.))

(defonce ^{:private true :tag 'java.util.concurrent.atomic.AtomicLong} token-counter
  (java.util.concurrent.atomic.AtomicLong.))

(defn- next-old-token
  "A fresh token for one queued event's retained old sentex."
  []
  (.incrementAndGet ^java.util.concurrent.atomic.AtomicLong token-counter))

(defn new-follower
  "An empty follower: no queued delta, no KB, no apply function and no base KB yet."
  []
  (->Follower (.incrementAndGet ^java.util.concurrent.atomic.AtomicLong id-counter)
              (atom []) (atom nil) (atom nil) (atom nil) (atom nil) (atom nil) (atom false)))

(defn set-base-kb!
  "Record the base KB value `kb` a fork was forked from, for `merge!`."
  [f kb]
  (reset! (:base-kb f) kb)
  f)

(defn follower-of
  "The `Follower` attached to `kb`'s record store, or nil for a KB that is no fork."
  [kb]
  (::follower (:records kb)))

(defn base-kb-of
  "The base KB value `kb`'s fork was forked from, or nil."
  [kb]
  (some-> (follower-of kb) :base-kb deref))

(defn attach-follower
  "`records` with `f` attached for `follower-of`."
  [records f]
  (assoc records ::follower f))

(defn install!
  "Give `f` the KB value `kb` and the function `apply-fn` that applies its queued
  deltas."
  [f kb apply-fn]
  (reset! (:kb f) kb)
  (reset! (:apply-fn f) apply-fn)
  f)

(defn set-old-needed!
  "Have `f` retain a base record's old sentex on each removal or replacement event when
  `pred` answers true."
  [f pred]
  (reset! (:needs-old? f) pred)
  f)

(defn set-old-index!
  "Record `okv`, the fork's `OverlayKv` index half, where `f` retains old sentexes under
  a reserved key."
  [f okv]
  (reset! (:old-index f) okv)
  f)

(defn old-sentex
  "The retained old sentex for event token `tok` on `f`, or nil."
  [f tok]
  (when (and tok (some? @(:old-index f)))
    (okv/old-sentex @(:old-index f) tok)))

(defn forget-old!
  "Drop the retained old sentexes of event tokens `toks` on `f`."
  [f toks]
  (when (seq toks)
    (when-let [o @(:old-index f)] (okv/forget-old! o toks)))
  nil)

(defn clear-old!
  "Drop every retained old sentex on `f`."
  [f]
  (when-let [o @(:old-index f)] (okv/clear-old! o))
  nil)

;; ---- the base-store registry ----------------------------------------------

(defn- unwrap-store
  "The record store under the frozen and summary decorators."
  [store]
  (cond
    (and (record? store) (contains? store :inner)) (recur (:inner store))
    (and (record? store) (contains? store :base) (not (contains? store :state)))
    (recur (:base store))
    :else store))

(defn store-key
  "The identity a base record store's writes notify under: a memory store's shared state
  atom, else the store itself."
  [store]
  (let [s (unwrap-store store)]
    (if-let [st (:state s)]
      (if (instance? clojure.lang.IAtom st) st s)
      s)))

(defonce ^{:private true
           :doc "A `WeakHashMap` of `{store-key {follower-id WeakReference<Follower>}}` — the mounted forks of each base record store, with weak keys and weak follower values."}
  registry
  (java.util.Collections/synchronizedMap (java.util.WeakHashMap.)))

(defn- refs-at
  "The ref map at `k` in `registry`, or nil."
  [k]
  (locking registry (get registry k)))

(defn- prune-refs
  "Drop every cleared WeakReference from `refs`, returning the live followers."
  [refs]
  (let [m @refs
        alive (into [] (keep #(.get ^java.lang.ref.WeakReference %)) (vals m))]
    (when (> (count m) (count alive))
      (swap! refs (fn [m] (into {} (filter (fn [[_ r]] (some? (.get ^java.lang.ref.WeakReference r)))) m))))
    alive))

(defn register!
  "Have `store`'s writes append their handle deltas to `f`'s queue."
  [store f]
  (let [k  (store-key store)
        id (:id f)
        refs (locking registry
               (or (get registry k)
                   (let [a (atom {})] (.put ^java.util.Map registry k a) a)))]
    (swap! refs (fn [m]
                  (let [m (into {} (filter (fn [[_ r]] (some? (.get ^java.lang.ref.WeakReference r)))) m)]
                    (assoc m id (java.lang.ref.WeakReference. f)))))
    f))

(defn unregister!
  "Stop notifying fork `kb`'s follower, and drop its base-store key when no follower
  remains there."
  [kb]
  (when-let [f (follower-of kb)]
    (let [id (:id f)
          k  (some-> (:base (:records kb)) store-key)]
      (when k
        (locking registry
          (when-let [refs (get registry k)]
            (swap! refs (fn [m]
                          (let [m (dissoc m id)
                                m (into {} (filter (fn [[_ r]] (some? (.get ^java.lang.ref.WeakReference r)))) m)]
                            m)))
            (when (empty? @refs) (.remove ^java.util.Map registry k))))))
    ;; close! must reach close-dir! to release the directory lock.
    (when-let [o @(:old-index f)]
      (let [lock (:lock o)]
        (locking lock
          (reset! (:closed? f) true)
          (try (okv/clear-old! o) (catch Exception _ nil)))))
    (reset! (:apply-fn f) nil))
  nil)

(defn note-store!
  "Append handle delta `event` to every mounted fork's queue on the base record store
  `store`."
  [store event]
  (when-let [refs (refs-at (store-key store))]
    (doseq [f (prune-refs refs)]
      (swap! (:queue f) conj event)))
  nil)

(defn note-store-all!
  "Append each of `events` to every mounted fork's queue on `store`, in one swap per
  fork."
  [store events]
  (when (seq events)
    (when-let [refs (refs-at (store-key store))]
      (doseq [f (prune-refs refs)]
        (swap! (:queue f) into events))))
  nil)

(defn note-store-removed!
  "Append handle delta `event` for handle `h` to every mounted fork's queue on `store`,
  retaining old sentex `old` under a fresh event token in the fork's index overlay for a
  follower whose `needs-old?` predicate answers true.  A replacement event carries
  `:replaced?` metadata."
  [store event _h old]
  (when-let [refs (refs-at (store-key store))]
    (doseq [f (prune-refs refs)]
      (let [o (when (and old (when-let [pred @(:needs-old? f)] (pred)))
                @(:old-index f))
            lock (when o (:lock o))]
        (if lock
          (locking lock
            (when-not @(:closed? f)
              (let [tok (next-old-token)]
                (okv/remember-old! o tok old)
                (swap! (:queue f) conj
                       (vary-meta event assoc :replaced? true :old-token tok)))))
          (swap! (:queue f) conj event)))))
  nil)

(defn note-store-removals!
  "Append each `[event h old]` to every mounted fork's queue on `store`, in one swap per
  fork, retaining each non-nil `old` under a fresh event token for a follower whose
  `needs-old?` predicate answers true."
  [store entries]
  (when (seq entries)
    (when-let [refs (refs-at (store-key store))]
      (doseq [f (prune-refs refs)]
        (let [o (when (when-let [pred @(:needs-old? f)] (pred)) @(:old-index f))
              lock (when o (:lock o))]
          (if lock
            (locking lock
              (when-not @(:closed? f)
                (let [[events olds]
                      (reduce (fn [[events olds] [event _h old]]
                                (let [tok (when (and old o) (next-old-token))
                                      event' (cond-> event
                                               (some? old) (vary-meta assoc :replaced? true)
                                               tok (vary-meta assoc :old-token tok))]
                                  [(conj events event')
                                   (if tok (conj olds [tok old]) olds)]))
                              [[] []] entries)]
                  (when (seq olds) (okv/remember-olds! o olds))
                  (swap! (:queue f) into events))))
            (swap! (:queue f) into (map first entries)))))))
  nil)

(defn drain!
  "Take and clear `f`'s queued events."
  [f]
  (let [[old _] (swap-vals! (:queue f) (constantly []))]
    old))

(defn- holds-rebase-lock?
  "Does the current thread hold the fork's rebase lock, as a reader or as its writer?"
  [kb]
  (when-let [^java.util.concurrent.locks.ReentrantReadWriteLock l
             (some-> (:records kb) :rebase-lock)]
    (or (pos? (.getReadHoldCount l)) (.isWriteLockedByCurrentThread l))))

(defn- apply-now!
  "Apply `kb`'s queued base deltas now, when it has any."
  [kb]
  (when-let [f (follower-of kb)]
    (when-let [g @(:apply-fn f)]
      (when (seq @(:queue f))
        (binding [*applying* true]
          (g kb nil))))))

(defn apply-pending!
  "Apply `kb`'s queued base deltas, when it is a fork with a queue and an apply
  function.  Called before every public read.  A thread that already holds the fork's
  rebase lock skips it because the lock cannot upgrade from read to write; the next read
  after the lock is released applies the queue."
  [kb]
  (when-not (or *applying* (holds-rebase-lock? kb))
    (apply-now! kb)))

(defn apply-pending-for-write!
  "Apply `kb`'s queued base deltas before a public write.  A thread that holds only the
  read side of the fork's rebase lock releases its read holds, applies under the write
  side and reacquires the same read holds.  A thread already holding the write side skips
  the application."
  [kb]
  (when-not *applying*
    (let [^java.util.concurrent.locks.ReentrantReadWriteLock l
          (some-> (:records kb) :rebase-lock)
          holds (when l (.getReadHoldCount l))]
      (cond
        (nil? l) (apply-now! kb)
        (.isWriteLockedByCurrentThread l) nil
        (pos? (long holds))
        (let [rl (.readLock l)]
          (dotimes [_ holds] (.unlock rl))
          (try (apply-now! kb)
               (finally (dotimes [_ holds] (.lock rl)))))
        :else (apply-now! kb)))))
