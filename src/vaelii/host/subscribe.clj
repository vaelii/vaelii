;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.host.subscribe
  "The change feed with a **cursor** where the in-process one has a callback: the
  daemon-side state a remote caller holds a feed open against, one bounded ring per
  subscription read forward from an integer.  The entry points are spelled without `!`
  for `core/watch`'s reason — nothing here destroys stored knowledge (docs/api.md).
  See docs/feed.md, \"Across the wire\"."
  (:require [vaelii.core :as core]
            [vaelii.impl.opts :as opts]))

(def max-subscriptions
  "How many live subscriptions one daemon holds at once.  Reached, a further `watch` is
  refused (`:too-many-subscriptions`) rather than evicting somebody else's."
  64)

(def max-events
  "How many events one subscription's ring retains.  Past it the oldest goes and the
  drop is counted.  Reported by `watch`, since it is the number a poll interval is
  chosen against."
  256)

(def max-wait-ms
  "The longest a long poll parks before answering, whatever `:wait-ms` asks for.  The
  ceiling is on the daemon's threads: a parked poll holds one."
  30000)

(def max-parked
  "How many long polls may be **parked at once** on one daemon, well under
  `vaelii.host.serve/http-threads` — a parked poll holds one of them, and `serve_test`
  asserts the relationship.  Over it a poll asking to wait is refused
  (`:too-many-waiters`) rather than parked."
  16)

(def idle-ms
  "How long a subscription survives with nobody polling it.  Reaped lazily at the head
  of `watch` and `poll`, so nothing here needs a thread of its own."
  300000)

(defn registry
  "The subscription state one daemon holds; `serve/app` builds one per handler, beside
  the monitor, because a token names a subscription *on this daemon*.  `:next` is the
  token counter, monotone and never reissued.  `:parked` is how many long polls hold a
  thread now.  `:stopping` is set by `release-parked`, and a poll answers without
  parking once it is."
  []
  (atom {:next 0 :subs {} :parked 0 :stopping false}))

(defn- now [] (System/currentTimeMillis))

(defn- claim-park!
  "Take one of this daemon's parking permits; true when there was one to take.  Read off
  `max-parked` inside the swap rather than compared outside it, so two polls arriving
  together cannot both see the last permit."
  [reg]
  (let [[old new] (swap-vals! reg update :parked
                              #(if (< (long %) max-parked) (inc (long %)) %))]
    (not= (:parked old) (:parked new))))

(defn- release-park! [reg] (swap! reg update :parked #(max 0 (dec (long %)))))

(defn- push
  "File one event into a subscription's ring, dropping the oldest when it is full.  A
  `PersistentQueue` rather than a vector with the head sliced off: `subvec` retains the
  vector it was cut from, so a ring built that way holds every event it ever saw."
  [sub event]
  (let [q (conj (:events sub) event)]
    (assoc sub
           :events    (if (> (count q) max-events) (pop q) q)
           :delivered (inc (:delivered sub)))))

(defn- since
  "What a subscription owes a reader at `cursor`: the events past it, the cursor to send
  next, and how many were dropped before this one could read them.  `:delivered` counts
  every event the subscription has ever been handed, so the oldest the ring still holds
  sits at `delivered - (count events)`."
  [sub cursor]
  (let [delivered (:delivered sub)
        oldest    (- delivered (count (:events sub)))]
    {:events (into [] (drop (- (max cursor oldest) oldest)) (:events sub))
     :cursor delivered
     :lagged (max 0 (- oldest cursor))}))

(defn- wake!
  "Wake whatever is parked on `sig`.  Held for the notify alone, so the writing thread
  filing an event waits at most for a poller's compare."
  [^Object sig]
  (when sig (locking sig (.notifyAll sig))))

(defn- file-event!
  "The listener `watch` registers: put the event in this subscription's ring and wake a
  parked poll.  Runs on the **writing** thread, inside the settle that caused it, so it
  is a swap and a notify and nothing else.  A no-op for a token no longer registered:
  `unwatch` drops the entry and unregisters the listener, and the two are not one
  atomic step."
  [reg token sig event]
  (swap! reg (fn [r] (cond-> r
                       (get-in r [:subs token]) (update-in [:subs token] push event))))
  (wake! sig))

(defn- unregister!
  "Take `sub`'s listener off the KB it was registered on.  That KB is on the entry and
  not an argument: one registry can hold subscriptions over several KBs (the browser's
  serves whichever is active), and listener tokens are numbered per KB, so unregistering
  a token from another KB would take that KB's listener of the same number."
  [sub]
  (when-let [wt (:watch-token sub)]
    (core/unwatch (:watch-kb sub) wt)))

(defn- drop-where!
  "Drop every subscription `dead?` answers true for, unregistering each listener and waking
  a poll parked on it, and answer how many went.  The test and the removal are one swap,
  so a subscription is dropped, unregistered and woken by one caller only."
  [reg dead?]
  (let [[old new] (swap-vals! reg update :subs
                              #(into {} (remove (comp dead? val)) %))
        gone      (remove (:subs new) (keys (:subs old)))]
    (doseq [t gone
            :let [sub (get (:subs old) t)]]
      (unregister! sub)
      (wake! (:signal sub)))
    (count gone)))

(defn- reap
  "Drop the subscriptions nobody has polled inside `idle-ms`, unregistering each
  listener, and answer how many went.  Called at the head of `watch` and `poll`, so the
  cost is bounded by the traffic that causes it."
  [reg at]
  (drop-where! reg (fn [sub] (> (- at (:polled-at sub)) idle-ms))))

(defn release-parked
  "Answer every long poll parked on `reg` now, with the events it has, and park none
  after it.  A daemon that stops calls this (`serve/stop-ops`): the op thread a parked
  poll runs on belongs to no server, so nothing else ends its wait before `max-wait-ms`."
  [reg]
  (swap! reg assoc :stopping true)
  (doseq [sub (vals (:subs @reg))]
    (wake! (:signal sub))))

(defn release-listeners
  "Take every subscription's listener off the KB it was registered on, and keep each entry
  and its ring for a poll to read.  A daemon that stops calls this (`serve/stop-ops`) once
  no op can register another, since the daemon's KB can outlive the daemon and no client
  polls the daemon after the stop."
  [reg]
  (doseq [sub (vals (:subs @reg))]
    (unregister! sub)))

(defn unwatch-kb
  "Drop every subscription over `kb` — the KB each was registered on, by identity — and
  answer how many went.  A poll parked on one is woken and answers
  `:unknown-subscription`, as `unwatch` does.  For a registry that serves several KBs
  when one of them is released."
  [reg kb]
  (drop-where! reg (fn [sub] (identical? kb (:watch-kb sub)))))

(defn unwatch-all
  "Drop every subscription in `reg` as `unwatch-kb` drops those over one KB, and answer how
  many went.  The registry stays open: a later `watch` registers as usual."
  [reg]
  (drop-where! reg (constantly true)))

(defn watch
  "Register a subscription over `kb` and answer `{:token :cursor :max-events}`.  `goal`
  and `context` are `core/watch`'s, and nil for the whole feed; a goal `core/watch`
  refuses is refused here by the same code.  **A context with no goal is refused**, since
  `core/watch`'s whole-feed arity takes no context at all.

  The entry lands in the registry **before** the listener is registered, so an event fired
  between the two has somewhere to go; a refused goal takes the entry back out.  The token
  is read inside the swap that allocates it, so two concurrent registrations cannot be
  handed one."
  [reg kb goal context]
  (when (and (nil? goal) (some? context))
    (throw (ex-info (str "a whole-feed subscription is not scoped, and " (pr-str context)
                         " arrived with no goal for it to scope — watch with no"
                         " arguments for every belief change, or name a goal beside"
                         " the context.")
                    {:type :not-watchable :context context
                     :reason "a context scopes a goal, and this subscription has none"})))
  (let [at (now)
        _  (reap reg at)
        [old new]
        (swap-vals! reg
                    (fn [r]
                      (if (>= (count (:subs r)) max-subscriptions)
                        r
                        (let [t (:next r)]
                          (-> r
                              (assoc :next (inc t))
                              (assoc-in [:subs t]
                                        {:token     t :goal goal :context context
                                         :events    clojure.lang.PersistentQueue/EMPTY
                                         :delivered 0 :polled-at at
                                         :signal    (Object.)}))))))]
    (when (= (:next old) (:next new))
      (throw (ex-info (str "this daemon already holds " max-subscriptions
                           " feed subscriptions — unwatch one before opening another")
                      {:type :too-many-subscriptions
                       :max-subscriptions max-subscriptions})))
    (let [token (:next old)
          sig   (get-in new [:subs token :signal])
          f     (fn [event] (file-event! reg token sig event))
          wt    (try (if goal
                       (core/watch kb goal context f)
                       (core/watch kb f))
                     (catch Throwable t
                       (swap! reg update :subs dissoc token)
                       (throw t)))]
      ;; Guarded like `file-event!` and `poll`'s `:polled-at` write: a bare `assoc-in` on a
      ;; token that has gone **recreates** the entry with no `:polled-at`, `:events`,
      ;; `:delivered` or `:signal`, and `reap` runs at the head of every feed op, so the next
      ;; one anywhere on this daemon reads `(- at nil)` and throws.  The entry either
      ;; survived and takes its token or the listener comes straight back off the KB.
      (let [[old] (swap-vals! reg (fn [r] (cond-> r
                                            (get-in r [:subs token])
                                            (update-in [:subs token] assoc
                                                       :watch-token wt :watch-kb kb))))]
        (when-not (get-in old [:subs token])
          (core/unwatch kb wt)
          (throw (ex-info (str "feed subscription " (pr-str token)
                               " was dropped while it was being registered — watch again"
                               " to open one")
                          {:type :unknown-subscription :token token}))))
      {:token token :cursor 0 :max-events max-events})))

(def ^:private poll-opt-keys #{:wait-ms})

(defn- check-poll-opts!
  "Refuse an option `poll` does not read, and a `:wait-ms` that is not a duration.  The
  failure this prevents is a long poll that is not one: an unread option key answers
  instantly and forever."
  [opts]
  (opts/check! opts poll-opt-keys "poll")
  (when-let [w (:wait-ms opts)]
    ;; `nat-int?` rather than `number?`: a double admits `##NaN`, which coerces to 0 and
    ;; turns a long poll into one that answers instantly forever.  It also admits `##Inf`
    ;; and a magnitude no long holds, which reached `long` below as an
    ;; `IllegalArgumentException` and answered **500** for a well-formed request.
    (when-not (nat-int? w)
      (throw (ex-info (str "poll :wait-ms must be a whole number of milliseconds,"
                           " got " (pr-str w))
                      {:type :unknown-option :mismatch :bad-value :options (vec (sort poll-opt-keys))})))))

(defn- park
  "Hold the calling thread until this subscription has an event past `cursor`, the
  subscription goes away, or `deadline` passes.  The whole loop runs **inside** the
  monitor, and `file-event!` takes it to notify: reading the registry and then waiting
  would lose an event filed between the two.  `.wait` releases the monitor while parked.

  `release-parked` ends the park the way the deadline does, **and so does an interrupt**,
  which puts the flag back (`.wait` clears it): letting the exception travel would answer
  a 500 the caller takes for the feed stopping."
  [reg token cursor ^Object sig deadline]
  (locking sig
    (loop []
      (let [r         @reg
            sub       (get-in r [:subs token])
            remaining (- deadline (now))]
        (when (and sub (not (:stopping r)) (<= (:delivered sub) cursor) (pos? remaining))
          (if (try (.wait sig (long remaining)) true
                   (catch InterruptedException _
                     (.interrupt (Thread/currentThread))
                     false))
            (recur)
            nil))))))

(defn poll
  "Read a subscription forward: the events past `cursor`, the cursor to send next time,
  and the number the ring dropped before this call could see them.

    (poll reg 3 17)                  => {:events [{…}] :cursor 19 :lagged 0}
    (poll reg 3 17 {:wait-ms 20000}) => the same, waiting for the first one

  `:wait-ms` parks until an event arrives or the wait runs out, capped at `max-wait-ms`;
  the reply is unchanged.  Refused rather than answered empty: a `token` naming no live
  subscription (`:unknown-subscription`), and a `cursor` that is not a whole number or
  that runs ahead of what the subscription has delivered (`:bad-cursor`)."
  ([reg token cursor] (poll reg token cursor nil))
  ([reg token cursor opts]
   (check-poll-opts! opts)
   (let [at  (now)
         _   (reap reg at)
         sub (or (get-in @reg [:subs token])
                 (throw (ex-info (str "no feed subscription " (pr-str token)
                                      " — it was dropped, it timed out, or it belongs"
                                      " to another daemon; watch again")
                                 {:type :unknown-subscription :token token})))]
     (when-not (nat-int? cursor)
       (throw (ex-info (str "a feed cursor is a whole number, got " (pr-str cursor))
                       {:type :bad-cursor :token token :cursor cursor})))
     (when (> cursor (:delivered sub))
       (throw (ex-info (str "feed cursor " cursor " is ahead of subscription "
                            (pr-str token) ", which has delivered " (:delivered sub))
                       {:type :bad-cursor :token token :cursor cursor
                        :delivered (:delivered sub)})))
     ;; `:polled-at` is written before the park as well as after it, so a wait that
     ;; outlasts `idle-ms` cannot have this subscription reaped out from under the thread
     ;; parked on it
     (swap! reg (fn [r] (cond-> r
                          (get-in r [:subs token])
                          (assoc-in [:subs token :polled-at] at))))
     ;; `min` before `long`, not after: `:wait-ms` is a whole number with no upper bound
     ;; — the cap is applied here rather than refused above — so coercing first throws on
     ;; a magnitude no long holds, for a request the cap was going to answer in 30 s.
     (let [wait (long (min max-wait-ms (:wait-ms opts 0)))]
       ;; A permit is taken only when this poll would really block.  With events already
       ;; past the cursor, or with no wait asked for, `park` returns at once and holds no
       ;; thread, so an ordinary timer poll is never refused.
       (when (and (pos? wait) (<= (long (:delivered sub)) (long cursor)))
         (if (claim-park! reg)
           (try (park reg token cursor (:signal sub) (+ at wait))
                (finally (release-park! reg)))
           (throw (ex-info (str "this daemon already has " max-parked " long polls parked"
                                " — poll again without :wait-ms until one of them returns")
                           {:type :too-many-waiters :max-parked max-parked
                            :token token})))))
     (let [current (or (get-in @reg [:subs token])
                       (throw (ex-info (str "feed subscription " (pr-str token)
                                            " was dropped while this poll was waiting —"
                                            " watch again, and poll the new token from"
                                            " cursor 0")
                                       {:type :unknown-subscription :token token})))]
       (swap! reg (fn [r] (cond-> r
                            (get-in r [:subs token])
                            (assoc-in [:subs token :polled-at] (now)))))
       (since current cursor)))))

(defn unwatch
  "Drop the subscription `token` names and unregister its listener; true if there was
  one.  Idempotent, like `core/unwatch`.  A poll parked on it is woken rather than left
  to time out: it finds the subscription gone and answers `:unknown-subscription`."
  [reg token]
  (let [[old] (swap-vals! reg update :subs dissoc token)]
    (if-let [sub (get-in old [:subs token])]
      (do (unregister! sub)
          (wake! (:signal sub))
          true)
      false)))

(defn subscriptions
  "What this daemon is holding open, in token order: the goal and context each
  subscription watches, how far it has been delivered, and how many events are waiting on
  its ring.  The listener functions are left out, for `core/watchers`' reason.
  `:delivered` is how many events the subscription has been handed and `:pending` how
  many its ring still holds; neither is the *reader's* position, which lives on the
  client.  Reaps first, like the other three."
  [reg]
  (reap reg (now))
  (->> (vals (:subs @reg))
       (sort-by :token)
       (mapv (fn [s] (cond-> {:token     (:token s)
                              :delivered (:delivered s)
                              :pending   (count (:events s))}
                       (:goal s)    (assoc :goal (:goal s))
                       (:context s) (assoc :context (:context s)))))))
