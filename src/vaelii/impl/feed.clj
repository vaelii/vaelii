;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.feed
  "The change feed's registry, accumulator and reentrancy guard, on the KB's `:feed`
  atom.  `vaelii.core` installs the renderer that turns a region into the entries a
  listener receives, and this namespace holds no part of that.  See docs/feed.md."
  (:require [taoensso.trove :as trove]
            [vaelii.impl.caches :as caches]))

(def ^:dynamic *enabled?*
  "Does a settle file its region into the feed at all?  False inside `core/preview`,
  its rollback included (docs/feed.md)."
  true)

(def ^:dynamic *held?*
  "Is delivery deferred to an enclosing operation?  `core/retract!`, `core/edit!` and
  `core/assert` with a listener installed hold it; the regions union, holds nest, and
  the outermost hold delivers one event (docs/feed.md)."
  false)

(def ^:private max-delivery-rounds
  "How many delivery-loop rounds before it gives up and says so, rather than hanging a
  writer whose listener writes on every event (docs/feed.md)."
  64)

(defonce ^{:private true
           :doc "A `(fn [kb region was-in])` that renders the region and calls the listeners, or nil.
  Installed by `vaelii.core/watch` on its first call; nil means no watch has run in this
  process, and `deliver!` is a single deref."}
  dispatch
  (atom nil))

(defn install-dispatch!
  "Register the renderer `deliver!` hands each region to — `vaelii.core`'s, installed by
  each `watch`.  Global rather than per-KB for `observe`'s reason: the function dispatches
  on the `kb` it is handed, so every live KB shares one installation and each keeps its
  own listeners."
  [f]
  (reset! dispatch f))

(def ^:private initial-state
  "A KB's feed state at construction: no listeners, nothing accumulated, nobody
  delivering.  `:next` is the token counter — monotone per KB, so a token is never
  reissued and `unwatch` on a stale one is a no-op rather than a mis-hit."
  {:listeners [] :next 0 :region #{} :was-in #{} :delivering? false})

(defn create-feed
  "The atom a KB's `:feed` slot holds."
  []
  (atom initial-state))

;; ---- the registry --------------------------------------------------------

(defn register!
  "Add `entry` — a map carrying at least `:f`, plus `:goal` / `:context` for a standing
  query — and return its token.  Appended, so the vector is registration order."
  [kb entry]
  (when-let [a (:feed kb)]
    ;; the token is read *inside* the swap, so two registrations cannot be handed the
    ;; same one — which would make one `unregister!` drop both listeners
    (let [[old] (swap-vals! a (fn [s] (-> s
                                          (update :next inc)
                                          (update :listeners conj
                                                  (assoc entry :token (:next s))))))]
      (:next old))))

(defn unregister!
  "Drop the listener `token` names; true if there was one, false if the token names no
  listener on this KB."
  [kb token]
  (if-let [a (:feed kb)]
    ;; one `swap-vals!`, for `claim!`'s reason turned the other way round: the answer is
    ;; read off the CAS that did the removal, so exactly one of two concurrent unwatches of
    ;; one token can say it removed it.
    (let [[old new] (swap-vals! a update :listeners
                                #(into [] (remove (fn [l] (= token (:token l)))) %))]
      (not= (count (:listeners old)) (count (:listeners new))))
    false))

(defn unregister-all!
  "Drop every listener and whatever has accumulated for them — `core/close!`'s step.
  The token counter is kept, so a token issued before the close is never reissued."
  [kb]
  (when-let [a (:feed kb)]
    (swap! a assoc :listeners [] :region #{} :was-in #{})
    nil))

(defn listeners
  "The registered listeners, in registration order."
  [kb]
  (if-let [a (:feed kb)] (:listeners @a) []))

(defn watched?
  "Is anything listening?  One deref and a `seq`."
  [kb]
  (boolean (when-let [a (:feed kb)] (seq (:listeners @a)))))

(defn wants-region?
  "Would a region filed now reach anybody?  `settle-finish` reads this **before**
  assembling one, so a KB nobody is listening to never builds the two sets it would have
  had nowhere to put."
  [kb]
  (and *enabled?* (watched? kb)))

;; ---- the accumulator -----------------------------------------------------

(defn note-region!
  "A settle relabelled `region`, of which `was-in` was believed when first touched.
  Union both into the accumulator for the next delivery; a handle already held keeps the
  reading an earlier settle filed it with.  Called behind `wants-region?`, which is what
  keeps the caller from assembling a region for a KB nobody is listening to."
  [kb region was-in]
  (when (and (wants-region? kb) (seq region))
    (swap! (:feed kb) (fn [s] (let [filed (:region s)]
                                (-> s
                                    (update :region into region)
                                    (update :was-in into (remove #(contains? filed %)) was-in)))))))

(defn- claim!
  "Take what has accumulated and mark this caller as the one delivering it, or nil —
  nothing accumulated, or a frame further up is already delivering, so listeners never
  nest."
  [kb]
  (when-let [a (:feed kb)]
    ;; `swap-vals!`, not read-then-`swap!`: the test and the clear are one CAS, and the
    ;; old value it hands back is exactly what that CAS took.  Read separately, a
    ;; `note-region!` landing between the deref and the swap is cleared without ever
    ;; being delivered — a change notification lost rather than deferred.
    (let [[old] (swap-vals! a (fn [{:keys [delivering? region] :as s}]
                                (if (and (not delivering?) (seq region))
                                  (assoc s :region #{} :was-in #{} :delivering? true)
                                  s)))]
      (when (and (not (:delivering? old)) (seq (:region old)))
        {:region (:region old) :was-in (:was-in old)}))))

(defn- take-accumulated!
  "Take whatever accumulated since the last take — the delivery loop's later rounds,
  where the claim is already held.  Nil when nothing did, which is what ends the loop."
  [kb]
  ;; one CAS, for `claim!`'s reason
  (let [a (:feed kb)
        [old] (swap-vals! a (fn [s] (cond-> s (seq (:region s))
                                            (assoc :region #{} :was-in #{}))))]
    (when (seq (:region old))
      {:region (:region old) :was-in (:was-in old)})))

(defn- release! [kb] (swap! (:feed kb) assoc :delivering? false) nil)

(defn deliver!
  "Hand every accumulated region to the installed renderer, then let go of the claim.
  Called at the tail of every settle, so a listener that writes starts a fresh settle.
  A no-op while `*enabled?*` is false, while `*held?*`, when nothing installed a
  renderer, and when nothing accumulated — in that order, and the first three are var
  reads.  The fourth is not: `claim!` takes the accumulator with a `swap-vals!`, so a
  settle with a renderer installed and nothing to say still pays one CAS.  Re-drains
  until the accumulator is empty, and gives up at `max-delivery-rounds`."
  [kb]
  (when (and *enabled?* (not *held?*))
    (when-let [f @dispatch]
      (when-let [claimed (claim! kb)]
        (try
          (loop [{:keys [region was-in]} claimed, round 1]
            (f kb region was-in)
            (when-let [more (take-accumulated! kb)]
              (if (< round max-delivery-rounds)
                (recur more (inc round))
                (trove/log! {:level :warn :id ::delivery-fixpoint
                             :msg  (str "change feed did not quiesce in "
                                        max-delivery-rounds
                                        " rounds; a listener is writing on every event")
                             :data {:rounds round :pending (count (:region more))}}))))
          (finally (release! kb)))))))

(defmacro with-one-event
  "Run `body` with delivery deferred, then deliver once; returns `body`'s value.  The
  delivery runs even when `body` **throws**, so a teardown that raised part-way still
  reports the belief it did move.

  **It is not a `finally`, and the difference is which exception the caller sees.**  A
  delivery that throws on the failure path would out of a `finally` replace the refusal
  `body` raised, and the refusal is the news.  So the failure path rethrows what `body`
  threw and hangs the delivery's failure off it as a suppressed exception."
  [kb & body]
  `(let [kb# ~kb]
     (try
       (let [v# (binding [*held?* true] ~@body)]
         (deliver! kb#)
         v#)
       (catch Throwable t#
         (try (deliver! kb#)
              (catch Throwable d# (.addSuppressed t# d#)))
         (throw t#)))))

;; ---- derived state (docs/caches.md, "The derived-state register") ----------------

(caches/register-derived
 {:id :Q6 :label "Feed accumulator" :kind :queue :keyed-by :handle :reads [:M2]
  :holds-content? false
  :retired-by {:settle-exit :Q :recover :Q}
  :computed :settle :imaged? false
  :value (fn [kb] (some-> (:feed kb) deref (select-keys [:region :was-in :delivering?])))
  :note "the region and prior belief a delivery owes the feed's listeners, filed at the settle exit and taken by `claim!` and `take-accumulated!`"})
