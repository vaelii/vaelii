;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.except
  "The `except` set: which handles a believed `except` hides from a
  reading context, with the meta-except cascade; and the read walk that applies the
  placed `defeat`s at a reader.  See docs/exceptions.md and docs/nmtms.md."
  (:require [vaelii.impl.budget :as budget]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.rewrite :as rewrite]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.wiring :as wiring]))

(defn- except-of
  "The handle the `except` stored at `eh` hides, or nil when `eh` holds no `(except
  (sentexHandle H))`."
  [recs eh]
  (let [s (:sentence (p/get-sentex recs eh))]
    (when (and (seq? s) (= sx/except-functor (first s)) (= 2 (count s)))
      (sx/handle-id (second s)))))

(defn- two-stage?
  "Does a read at a context take two stages (`staged`): does an except reach a `genlCx`
  supporter (`tax/context-filter-active?`), outside a read for one (`tax/*edge-stage*`)?
  The caller has read that an except is stored."
  [kb]
  (and (not tax/*edge-stage*) (tax/context-filter-active? (reasoning/taxonomy kb))))

(defn- read-up
  "The contexts whose excepts and defeats `ctx` reads, for a caller that has read that an
  except is stored: its ancestor set after the excepts on `genlCx` supporters
  (`tax/context-up`) while `two-stage?`, else the unscoped one."
  [kb ctx]
  (let [tax (reasoning/taxonomy kb)]
    (if (two-stage? kb) (tax/context-up tax ctx) (tax/context-up-global tax ctx))))

(defn- staged
  "`(build)`, a predicate `(fn [handle])` or nil, for a caller that has read that an except
  is stored.  While `two-stage?`, a `genlCx` supporter is answered by a build under
  `tax/*edge-stage*`, and every other handle by a build over the scoped ancestor set
  (`read-up`).  Each build runs at its first use.  The two-stage predicate is never nil."
  [kb build]
  (if-not (two-stage? kb)
    (build)
    (let [tax  (reasoning/taxonomy kb)
          edge (delay (binding [tax/*edge-stage* true] (build)))
          rest (delay (build))]
      (fn [h]
        (boolean
         (if (tax/context-supporter? tax h)
           (binding [tax/*edge-stage* true] (when-let [f @edge] (f h)))
           (when-let [f @rest] (f h))))))))

(defn- staged-read
  "`(build)`, for a diagnostic read of one `handle`: while `two-stage?`, a build under
  `tax/*edge-stage*` when `handle` installs a `genlCx` edge, else a build over
  `read-up`'s set; else `(build)` alone.  The `staged` split without the boolean coercion,
  for a build that returns records."
  [kb handle build]
  (if-not (two-stage? kb)
    (build)
    (if (tax/context-supporter? (reasoning/taxonomy kb) handle)
      (binding [tax/*edge-stage* true] (build))
      (build))))

(defn visible-exception-index
  "The excepts stated in a context of `view-context`'s ancestor set, as `{target-handle ->
  #{except-handle ...}}`, or nil when none is stated there or `view-context` is a
  variable: the `except` extent in that set, one record read per except.  Both the hot
  boolean reads and diagnostic exception forest use this one index so they cannot
  disagree about scope.

  The ancestor set is `read-up`'s."
  [kb view-context]
  (let [idx (:index kb)]
    (when-not (or (sx/variable? view-context) (not (reads/stores-any? idx sx/except-functor)))
      (let [up   (read-up kb view-context)
            recs (:records kb)]
        (not-empty
         (reduce (fn [m eh] (if-let [t (except-of recs eh)] (update m t (fnil conj #{}) eh) m))
                 {} (reads/as-stored-with-functor-in idx sx/except-functor up)))))))

(defn- exception-states
  "`{handle {:in? bool :in-force? bool}}` for every except reachable from `roots`, each
  evaluated once, so a chain of n excepts costs n reads: an except is in force when it is
  believed and no except of it is (the meta-except cascade, docs/contexts.md).  An except
  met a second time on one walk reads as not in force.  `ehs-of` is `(fn [handle])`, the
  excepts naming a handle that the reader sees."
  [tms ehs-of roots]
  (let [states (atom {})]
    (letfn [(active? [eh seen]
              (if (contains? seen eh)
                false
                (if-some [state (get @states eh)]
                  (:in-force? state)
                  (let [in? (boolean (jtms/in? tms eh))
                        ;; Eagerly evaluate every child: `not-any?` directly over the
                        ;; recursive calls would short-circuit after one active child,
                        ;; leaving its siblings absent from the diagnostic state map.
                        child-active (mapv #(active? % (conj seen eh)) (ehs-of eh))
                        active (boolean (and in? (not-any? true? child-active)))]
                    (swap! states assoc eh {:in? in? :in-force? active})
                    active))))]
      (doseq [eh roots] (active? eh #{}))
      @states)))

(defn- exception-node
  "One node of `exception-status`' forest, its children in content order.  A node met a
  second time on one walk is `:cycle? true`."
  [records states ehs-of eh seen]
  (if (contains? seen eh)
    {:handle eh :in? (get-in states [eh :in?] false) :in-force? false
     :cycle? true :excepted-by []}
    (let [seen' (conj seen eh)
          {:keys [in? in-force?]} (get states eh)]
      {:handle eh
       :in? in?
       :in-force? in-force?
       :excepted-by (mapv #(exception-node records states ehs-of % seen')
                          (nm/sort-by-content-key
                           (fn [h]
                             (let [s (p/get-sentex records h)]
                               [(:context s) (:sentence s)]))
                           (ehs-of eh)))})))

(defn- excepts-seen
  "`(fn [handle])`, the excepts naming a handle stated in a context of `view-context`'s
  ancestor set (`reads/as-stored-naming`), or nil when no except is stored or
  `view-context` is a variable, since an except hides its target below its own context
  and not above it.  The ancestor set is `read-up`'s."
  [kb view-context]
  (let [idx (:index kb)]
    (when-not (or (sx/variable? view-context) (not (reads/stores-any? idx sx/except-functor)))
      (let [up (read-up kb view-context)]
        #(reads/as-stored-naming idx sx/except-functor % up)))))

(defn- exception-forest
  "`exception-status`' forest for `handle` over `ehs-of` (`excepts-seen`)."
  [kb handle ehs-of]
  (let [records (:records kb)
        ordered-roots (nm/sort-by-content-key
                       (fn [h]
                         (let [s (p/get-sentex records h)]
                           [(:context s) (:sentence s)]))
                       (ehs-of handle))
        states (exception-states (reasoning/tms kb) ehs-of ordered-roots)
        roots (mapv #(exception-node records states ehs-of % #{}) ordered-roots)]
    {:exceptions roots
     :excepted? (boolean (some :in-force? roots))}))

(defn exception-status
  "Diagnostic exception forest for `handle` from `view-context`.

  Returns `{:exceptions [...] :excepted? bool}`.  Roots are every visible exception
  directly targeting `handle`, ordered by assertion context and content; nested
  meta-exceptions live under `:excepted-by`.  Reads the excepts naming `handle` and,
  through the cascade, those naming them, and no others, at `handle`'s stage (`staged`)."
  [kb handle view-context]
  (if-let [ehs-of (excepts-seen kb view-context)]
    (if (and (some? handle) (two-stage? kb) (tax/context-supporter? (reasoning/taxonomy kb) handle))
      (binding [tax/*edge-stage* true] (exception-forest kb handle (excepts-seen kb view-context)))
      (exception-forest kb handle ehs-of))
    {:exceptions [] :excepted? false}))

(defn in-force-targets
  "The targets of `target->ehs` (`visible-exception-index`'s answer) that an except in
  force hides, as a set: `excepted-handles` over an index answer its caller already read."
  [kb target->ehs]
  (if (empty? target->ehs)
    #{}
    (let [states    (exception-states (reasoning/tms kb) #(get target->ehs %)
                                      (into [] cat (vals target->ehs)))
          in-force? #(get-in states [% :in-force?])]
      (persistent!
       (reduce-kv (fn [acc target ehs]
                    (if (some in-force? ehs)
                      (conj! acc target)
                      acc))
                  (transient #{})
                  target->ehs)))))

(defn excepted-handles
  "The handles a believed `except` in force hides from `view-context`, read off the
  `except` extent over its ancestor set (docs/contexts.md, \"except\").  Empty when
  nothing is excepted, and for a variable `view-context`, since an except hides its
  target below its own context and not above it.  A caller asking about particular
  handles asks `except-hidden-fn` or `excepted?` instead.  A `genlCx` supporter is read at
  its stage (`staged`)."
  [kb view-context]
  (let [at-stage #(in-force-targets kb (visible-exception-index kb view-context))]
    (if-not (and (not (sx/variable? view-context))
                 (reads/stores-any? (:index kb) sx/except-functor) (two-stage? kb))
      (at-stage)
      (let [edge? (partial tax/context-supporter? (reasoning/taxonomy kb))]
        (into (into #{} (filter edge?) (binding [tax/*edge-stage* true] (at-stage)))
              (remove edge?) (at-stage))))))

(defn except-hidden-fn
  "A predicate `(fn [handle]) -> boolean` answering, for one `view-context`, what
  `excepted-handles` answers as a set, or **nil** when no context of its ancestor set
  states an except.  The nil answers a storage presence check, not a belief one: excepts
  that are all defeated still give a predicate, which answers false.  The presence check
  reads the `except` extent, which holds both polarities, so a stored `(not (except …))`
  in a context of the set gives a predicate too.  This is the excepts alone, which a
  derivation asks (`chain/antecedent-hidden?`); a read asks `exc/hidden-fn`.  The
  predicate reads the excepts naming the asked handle, and the cascade over the excepts
  naming those, over `read-up`'s ancestor set at the handle's stage (`staged`)."
  [kb view-context]
  (let [idx (:index kb)]
    (when-not (or (sx/variable? view-context) (not (reads/stores-any? idx sx/except-functor)))
      (staged
       kb
       (fn []
         (let [up (read-up kb view-context)]
           (when (reads/stores-in? idx sx/except-functor up)
             (let [ehs-of #(reads/as-stored-naming idx sx/except-functor % up)
                   tms    (reasoning/tms kb)]
               (fn [handle]
                 (boolean
                  (when-let [ehs (ehs-of handle)]
                    (let [states (exception-states tms ehs-of ehs)]
                      (some #(get-in states [% :in-force?]) ehs)))))))))))))

;; ---- the read walk: the placed defeats applied at read time ---------------------
;;
;; A placed nogood stores `(defeat (sentexHandle L))` (`chain/place-nogood!`), and a
;; reader at or below its placement does not believe `L`, nor what rests only on `L`.
;; Nothing records which reader reads what: each read walks the asked handle's support
;; at the reader and forces OUT the targets hidden there, with a memo that lives as long
;; as the predicate one read builds.  See docs/nmtms.md, "A nogood placed as a
;; conclusion".

(def nogood-informant
  "The informant of every justification a placed nogood stores (`chain/place-nogood!`)."
  'nogood)

(def guard-informant
  "The informant of every justification a guard defeat stores
  (`chain/place-guard-defeats!`): a firing's `exceptWhen` or `unknown` that holds below its
  placement, or its `different` that fails there."
  'guard)

(def edge-reading-informant
  "The informant of every justification an edge reading stores
  (`chain/sync-edge-readings!`): a membership `(s x)` and the supporters of a `genl` path
  from `s` to `q` that is not held at `:monotonic`, concluding `(q x)` while a denial of
  `(q x)` is stored."
  'edgeReading)

(defn edge-read-only?
  "Is the handle `h` no premise, with every justification concluding it as an edge reading
  (`edge-reading-informant`)?  False for a handle with no justification."
  [tms h]
  (let [js (jtms/supports tms h)]
    (boolean (and (seq js) (not (jtms/premise? tms h))
                  (every? #(= edge-reading-informant (:informant (jtms/justification tms %))) js)))))

(defn edge-read?
  "Does an edge reading of `(q x)` rest on the membership `h`, `(s x)`: is `(q x)` stored,
  in any context, concluded by an `edge-reading-informant` justification holding `h`?  One
  read when the index keeps no fact of `q` about `x` beside another unary fact of `x`
  (`reads/stored-unary-kept?`)."
  [kb h q]
  (let [recs (:records kb)
        s    (some-> (p/get-sentex recs h) :sentence)]
    (boolean
     (when (and (seq? s) (= 2 (count s)) (not= sx/not-functor (first s))
                (reads/stored-unary-kept? (:index kb) q (second s)))
       (let [tms (reasoning/tms kb)]
         (some (fn [r]
                 (some #(let [j (jtms/justification tms %)]
                          (and (= edge-reading-informant (:informant j))
                               (some #{h} (:antecedents j))))
                       (jtms/supports tms r)))
               (reads/as-stored-at-path (:index kb) (sx/path (sx/sentex (list q (second s)) '?c)))))))))

(defn- join-belief-only
  "Union a handle or handle set with another, retaining the scalar ordinary path."
  [a b]
  (cond (nil? b) a
        (nil? a) b
        :else (into (if (set? a) a #{a}) (if (set? b) b #{b}))))

(defn- copy-belief-only
  "The equality witness of an except-reading copy, if present."
  [j]
  (when (= 'except (:informant j)) (nth (:antecedents j) 1 nil)))

(defn belief-only-antecedent
  "The handle or set justification `j` reads at network label, or nil.
  A reader's copy has one: `[original equality except]` under informant `except`
  (`special/migrate-sentex`) is stored in a context that reads the except, so the equality
  is hidden wherever the copy is read, and that hiding is the copy's reason rather than a
  withdrawal of it. An explicitly recorded source reading can name `:label-only`
  antecedents for this proof alone. It cannot exempt the rule or an unrelated handle.
  The read walk adds a placed nogood's own loser (`placed-belief-only`)."
  [j]
  (let [roles (get-in j [:reading :label-only])]
    (join-belief-only (copy-belief-only j)
                      (when (seq roles) (not-empty (into #{} (filter roles) (:antecedents j)))))))

(defn- defeat-target*
  "The handle a `(defeat (sentexHandle H))` sentence names, or nil."
  [s]
  (when (and (seq? s) (= sx/defeat-functor (first s)) (= 2 (count s)))
    (sx/handle-id (second s))))

(def ^:private no-stop
  "The `stop?` predicate that stops at no handle: the calls that read a whole support
  share it, so `support` finds the re-check's memo."
  (constantly false))

(def ^:dynamic *support-memo*
  "`{:tms tms :m java.util.HashMap}` mapping `[handle past-premises?]` to the support
  region `support` walked, or nil (default).  `with-recheck-memos` binds it over one
  re-check, whose reads hold the network and the records still."
  nil)

(defn support
  "`h` and its justification ancestors: every handle a justification of one of them rests
  on, transitively, not descending past a premise unless `past-premises?`, and leaving
  out each handle `stop?` names, which the read takes at its label.  A premise's other
  justifications decide its class, not its belief, so only a class read descends past
  it.  Under `*support-memo*` a call with `no-stop` answers from the memo."
  ([tms h stop?] (support tms h stop? false))
  ([tms h stop? past-premises?]
   (let [memo (when (and *support-memo* (identical? stop? no-stop)
                         (identical? tms (:tms *support-memo*)))
                (:m *support-memo*))
         k    [h past-premises?]]
     (if-let [hit (and memo (.get ^java.util.Map memo k))]
       hit
       (let [region (if (stop? h)
                      #{}
                      (graph/reach-all [h]
                                       (fn [d]
                                         (when-not (and (not past-premises?) (jtms/premise? tms d))
                                           (into [] (comp (keep #(jtms/justification tms %))
                                                          (mapcat jtms/rests-on)
                                                          (remove stop?))
                                                 (jtms/supports tms d))))))]
         (when memo (.put ^java.util.Map memo k region))
         region)))))

;; ---- a defeat met again on one read: the cycle, broken in content order ------------
;;
;; A defeat's force reads the belief of its support, and that belief reads the force of
;; the defeats naming a handle in it, so a defeat can rest on itself through other
;; defeats.  The read keeps each defeat it is reading open under the index it opened at
;; (`::open`).  A defeat met again while open answers false and lowers the read's mark
;; (`::open-low`) to that index, and a value that met an index below its own start is
;; provisional: it is kept apart (`::provisional`) only until the defeat at that index
;; closes.  The defeats left provisional when the first of them
;; closes form a cycle, which `close-cycle` breaks in content order.  See docs/nmtms.md,
;; "A defeat-dependency cycle".

(def ^:private no-low Long/MAX_VALUE)

(defn- marked
  "`[(f) low]`: `f`'s value and the least index of an open defeat it met again.  The mark
  of the computation around `f` is lowered to `low` too."
  [memo f]
  (let [saved (get @memo ::open-low no-low)]
    (vswap! memo assoc ::open-low no-low)
    (let [r (f) low (get @memo ::open-low no-low)]
      (vswap! memo assoc ::open-low (min saved low))
      [r low])))

(defn- unit-cleared
  "`(f)`, with the read's memo `memo` emptied when the unit's budget passes inside it
  (`budget/check-unit!`): the read stops part-way, and the keys it held open or assumed
  would answer a later read of the memo."
  [memo f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e
         (when (budget/unit-over? e) (vreset! memo {}))
         (throw e))))

(defn- opened
  "`(f)` with the defeat key `k` open at index `n`, once the unit's budget is checked
  (`budget/check-unit!`)."
  [memo k n f]
  (vswap! memo assoc-in [::open k] n)
  (try (unit-cleared memo #(do (budget/check-unit!) (f)))
       (finally (vswap! memo update ::open dissoc k))))

(defn- provisional
  "`[value low]` the read keeps for `k` while the defeat open at `low` stays open
  (`in-force-once`), or nil."
  [m k]
  (some (fn [[low ks]] (when-let [e (find ks k)] [(val e) low])) (::provisional m)))

(defn- close-provisional
  "The memo `m` without the provisional values resting on a defeat open at `n` or above,
  which closes."
  [m n]
  (update m ::provisional #(into {} (filter (fn [[low]] (< (long low) (long n)))) %)))

(defn- kept
  "`(f)`, kept in the read's memo under `k` unless it met a defeat open when it started."
  [memo k f]
  (let [v (get @memo k ::absent)]
    (if (identical? ::absent v)
      (let [n (count (::open @memo)) [r low] (marked memo f)]
        (when (>= low n) (vswap! memo assoc k r))
        r)
      v)))

(defn- key-loser
  "`[kind own loser]` for the defeat key `k`, one of a `defeat` handle (`in-force?`, kind
  0), `[::guard d]` (`guard-in-force?`, kind 1), `[::conflict c x]` (`conflict-in-force?`,
  kind 2) and `[::belief d]` (`in-force?` sparing the target, kind 3).  `own` is the
  handle of the defeat or `contradicts`, and `loser` the handle it removes."
  [recs k]
  (let [target #(defeat-target* (:sentence (p/get-sentex recs %)))]
    (cond (integer? k)           [0 k (target k)]
          (= ::guard (first k))  [1 (second k) (target (second k))]
          (= ::belief (first k)) [3 (second k) (target (second k))]
          :else                  [2 (second k) (nth k 2)])))

(defn- cycle-order
  "The cycle members `ms`, `[key f]` pairs, in content order of the handle each key
  removes, then of the defeat itself (`key-loser`), each `(sentexHandle h)` the defeat
  names read as `h`'s content, so no handle number decides the order."
  [recs ms]
  (let [content #(let [s (p/get-sentex recs %)] [(:sentence s) (:context s)])
        named   #(let [s (p/get-sentex recs %)]
                   [(mapv (fn [a] (if-let [h (sx/handle-id a)] (content h) a)) (:sentence s))
                    (:context s)])]
    (nm/sort-by-content-key
     (fn [[k]] (let [[kind own loser] (key-loser recs k)] [(content loser) (named own) kind]))
     ms)))

(def ^:private enumerated-members
  "The most members of one cycle whose assignments `close-cycle` enumerates: 2^8
  assignments, each member read once per assignment."
  8)

(defn- close-cycle
  "Break the cycle `ms` (`[key f]` pairs, opened at index `n`) in content order
  (`cycle-order`).  A cycle of at most `enumerated-members` members takes the first
  assignment in content order, in force first, that every member reads as its own value,
  with the members removing another loser held at its values.  A larger cycle, or one
  with no consistent assignment, starts every member out of force, and at most 2m + 1
  passes over m members read each member at the current values, until a pass changes no
  value.  A key a member's read opens that rests on a member joins the members, which
  start again, so each key that joins costs another 2^m · m member reads, plus
  (2m + 1) · m when no assignment is consistent, or (2m + 1) · m above
  `enumerated-members`.  A value a member's read kept, one that read no held member,
  stays in the memo, so a cycle closed inside that read and resting on no member is
  closed once per read.  A guard defeat's seen justifications (`guard-covered`) are
  those its read under the chosen values left.  See docs/nmtms.md, \"A defeat-dependency cycle\".

  Answers nil with every member's value kept in the memo, or `{:low i :members ms'}` when a
  member's read met a defeat open at an index `i` below `n`: the members rest on that
  defeat, which the frame owning it closes with them."
  [{:keys [memo recs]} n ms]
  (let [loser     #(peek (key-loser recs %))
        seen-key  (fn [k] (when (and (vector? k) (= ::guard (first k))) [::guard-seen (second k)]))
        ;; met again inside its own read a member answers false, so its own target does
        ;; not count against it; two defeats of one loser do not compete, so neither is held
        ;; while the other is read
        ;; a value the read kept in the memo stays there: `kept`, `in-force-once` and
        ;; `route-answer` keep a value opened at index i only when its read met no defeat
        ;; open below i, and every key the read opens has i > n, while a held member
        ;; answers at n, so a kept value read no held member and holds under every
        ;; assignment.  The read's own marks, and the guard justifications of the other
        ;; members, are put back as they stood.
        read      (fn [members vals [k f]]
                    (let [saved @memo
                          c     (count (::cycle saved []))
                          held  (into {} (keep (fn [[o]] (when (not= (loser k) (loser o))
                                                           [o [n (get vals o false)]])))
                                      members)
                          seen  (seen-key k)]
                      (vswap! memo update ::assumed (fnil into {}) held)
                      (let [[r low] (marked memo #(opened memo k n f))
                            found   (subvec (vec (::cycle @memo [])) (min c (count (::cycle @memo []))))]
                        (vswap! memo (fn [m] (reduce (fn [m rk] (if-let [[_ v] (find saved rk)] (assoc m rk v) (dissoc m rk)))
                                                     m
                                                     (into [::assumed ::open ::open-low ::cycle ::provisional ::depth ::low]
                                                           (comp (keep seen-key) (remove #{seen}))
                                                           (keys members)))))
                        [r low found])))
        ;; each member read once in content order, at the values the reads before it left
        ;; (`step?`) or at `vals`: `[vals' outer-low new-members]`
        sweep     (fn [members order vals step?]
                    (reduce (fn [[vs lo new] [k :as m]]
                              (let [[r low found] (read members (if step? vs vals) m)]
                                [(assoc vs k r) (min lo (if (< low n) low no-low))
                                 (into new (remove (fn [[fk]] (contains? members fk))) found)]))
                            [vals no-low []]
                            order))
        ;; every assignment read: `[a outer-low new-members]`, `a` the first consistent one
        ;; with the seen justifications its reads left, or nil
        enumerate (fn [members order]
                    (let [ks  (mapv first order)
                          m   (count ks)
                          sks (keep seen-key ks)]
                      (vswap! memo #(apply dissoc % sks))
                      (reduce (fn [[best lo new] bits]
                                (let [a (zipmap ks (map #(bit-test bits (- m 1 %)) (range m)))
                                      [a' low found] (sweep members order a false)]
                                  [(or best (when (= a a') (into a (select-keys @memo sks))))
                                   (min lo low) (into new found)]))
                              [nil no-low []]
                              (range (dec (bit-shift-left 1 m)) -1 -1))))
        start     (fn [members] (zipmap (keys members) (repeat false)))]
    (loop [members (into {} ms), vals nil, i 0]
      (let [order           (cycle-order recs (vec members))
            enum?           (and (nil? vals) (<= (count members) enumerated-members))
            vals            (when-not enum? (or vals (start members)))
            [vals' low new] (if enum? (enumerate members order) (sweep members order vals true))]
        (cond
          (< low no-low) {:low low :members (vec members)}
          (seq new)      (recur (into members new) nil 0)
          enum?          (if vals'
                           (do (vswap! memo into vals') nil)
                           (recur members (start members) 0))
          (or (= vals vals') (>= i (* 2 (count members))))
          (do (vswap! memo into vals') nil)
          :else (recur members vals' (inc i)))))))

(defn- in-force-once
  "`(f)`, whether the defeat key `k` (`cycle-order`) is in force at the reader, kept in the
  read's memo.  Met again while open it answers false, and held by `close-cycle` it
  answers the value held; either lowers the read's mark.  A value that met a key open
  below its own is kept as provisional (`provisional`) until that lower key closes, so
  each path of the read reaching it takes the value and lowers its mark, and its key
  joins the cycle that lower key closes.  A
  cycle whose members rest on a key open below its own index (`close-cycle`) joins the
  cycle that key closes, and lowers the read's mark to it."
  [{:keys [memo] :as st} k f]
  (let [m @memo, v (get m k ::absent)]
    (cond
      (not (identical? ::absent v)) v
      (contains? (::open m) k)      (do (vswap! memo update ::open-low (fnil min no-low) (get-in m [::open k])) false)
      (contains? (::assumed m) k)   (let [[i held] (get-in m [::assumed k])]
                                      (vswap! memo update ::open-low (fnil min no-low) i)
                                      held)
      :else
      (if-let [[r low] (provisional m k)]
        (do (vswap! memo update ::open-low (fnil min no-low) low) r)
        (let [n (count (::open m)) c (count (::cycle m []))
              [r low] (marked memo #(opened memo k n f))]
          (vswap! memo close-provisional n)
          (cond
            (< low n) (do (vswap! memo #(-> (update % ::cycle (fnil conj []) [k f])
                                            (assoc-in [::provisional low k] r)))
                          r)
            (and (= low n) (> (count (::cycle @memo [])) c))
            (let [ms (conj (subvec (::cycle @memo) c) [k f])]
              (vswap! memo update ::cycle subvec 0 c)
              (if-let [{:keys [low members]} (close-cycle st n ms)]
                (do (vswap! memo #(-> (update % ::cycle (fnil into []) members)
                                      (update ::open-low (fnil min no-low) low)
                                      (assoc-in [::provisional low k] r)))
                    r)
                (in-force-once st k f)))
            :else (do (vswap! memo assoc k r) r)))))))

;; ---- a second route at the reader ----------------------------------------------

(def ^:dynamic *routes*
  "The second-route answers of the read that opened the search, a volatile map, while a
  search runs, and nil outside one.  A read nested in the search answers its own second
  routes into the same map, so a route met again on one path reads as not reaching
  (`route-answer`)."
  nil)

(defn- open-marked
  "`[(f) settled?]`: `f`'s value, and whether its computation read no route question open
  in the search's memo `m` (`caches/*open-mark*`).  The mark of the computation around `f`
  is lowered as `f` lowered it."
  [m f]
  (let [saved (get @m ::low Long/MAX_VALUE)]
    (vswap! m assoc ::low Long/MAX_VALUE)
    (let [r (f) low (get @m ::low Long/MAX_VALUE)]
      (vswap! m assoc ::low (min saved low))
      [r (= Long/MAX_VALUE low)])))

(defn- route-answer
  "`(f)`, the answer to the second-route question `k`, memoized for one read in the memo of
  the read that opened the search (`*routes*`, else `st`'s).  `f` runs under
  `tax/*search*`, `:belief` with `with-excepts?` and `:withdrawn` without.  A question met
  again while it is being answered reads false.  An answer that read false off a question
  still open above it, or that met a defeat the read has open (`marked`), is provisional
  and is not kept, so an answer kept never depends on which question the read asked
  first.  A cache entry computed inside the search is held by the same rule
  (`caches/*open-mark*`)."
  [{:keys [memo]} with-excepts? k f]
  (let [m (or *routes* memo)
        v (get @m k ::absent)]
    (cond
      (vector? v)       (do (vswap! m update ::low (fnil min Long/MAX_VALUE) (second v)) false)
      (not= ::absent v) v
      :else
      (unit-cleared
       m
       (fn []
         (let [d   (inc (get @m ::depth 0))
               low (get @m ::low Long/MAX_VALUE)
               n   (count (::open @memo))]
           (vswap! m assoc k [::open d] ::depth d ::low Long/MAX_VALUE)
           (let [[r flow] (marked memo
                                  #(binding [*routes*            m
                                             tax/*search*        (if with-excepts? :belief :withdrawn)
                                             caches/*open-mark*  (partial open-marked m)]
                                     (f)))
                 low' (::low @m)
                 open (if (< low' d) low' Long/MAX_VALUE)]
             (vswap! m (fn [mm] (-> (if (or (< open d) (< flow n)) (dissoc mm k) (assoc mm k r))
                                    (assoc ::depth (dec d) ::low (min low open)))))
             r)))))))

(defn- witness-paths
  "The witness edges among `sentences` (`{handle sentence}`, one justification's
  antecedents) joined into paths, as `{:rel :a :b :edges :swaps}`.  The edges are the
  `genl` edges and those of a relation some `transitiveInArgInverse` among them preserves a
  claim along.  Swap edges (`genlInverse`, and `inverse` in either direction) join a `genl`
  path, and `:swaps` counts them.  A path starts where no edge of its relation ends, and
  beside an `inverse` edge at a stated positive literal's functor; it ends at a negated
  one's.  A `genlCx` edge is on no path (docs/contexts.md, \"An except on a `genlCx` edge\")."
  [sentences]
  (let [binary    (fn [s] (when (and (seq? s) (= 2 (count (nm/args s))))
                            [(nm/functor s) (first (nm/args s)) (second (nm/args s))]))
        preserved (into #{} (keep (fn [s] (when (and (seq? s) (= 'transitiveInArgInverse (nm/functor s)))
                                            (last (nm/args s)))))
                        (vals sentences))
        edges     (into [] (mapcat (fn [[h s]]
                                     (when-let [[f a b] (binary s)]
                                       (cond (or (= 'genl f) (contains? preserved f)) [[h f a b 0]]
                                             (= 'genlInverse f) [[h 'genl a b 1]]
                                             (= 'inverse f) [[h 'genl a b 1] [h 'genl b a 1]]))))
                        sentences)
        on-edge   (into #{} (map first) edges)
        two-way   (into #{} (keep (fn [[h s]] (when (= 'inverse (first (binary s))) h))) sentences)
        heads     (fn [neg?] (into #{} (keep (fn [[h s]]
                                               (let [l (if neg? (second s) s)]
                                                 (when (and (not (on-edge h)) (seq? s) (seq? l)
                                                            (= neg? (= 'not (nm/functor s))))
                                                   (nm/functor l)))))
                                   sentences))
        walk      (fn [adj step n]
                    (loop [n n, hs #{}, k 0]
                      (if-let [e (first (remove #(contains? hs (first %)) (adj n)))]
                        (recur (step e) (conj hs (first e)) (+ k (long (peek e))))
                        [n hs k])))]
    (into []
          (comp (mapcat (fn [[rel es]]
                          (let [out  (group-by #(nth % 2) es)
                                in   (group-by #(nth % 3) es)
                                tgts (into #{} (map #(nth % 3)) es)
                                fwd  (fn [a] (let [[b hs k] (walk out #(nth % 3) a)]
                                               {:rel rel :a a :b b :edges hs :swaps k}))
                                bwd  (fn [b] (let [[a hs k] (walk in #(nth % 2) b)]
                                               {:rel rel :a a :b b :edges hs :swaps k}))]
                            (concat (map fwd (distinct (remove tgts (map #(nth % 2) es))))
                                    (when (some #(contains? two-way (first %)) es)
                                      (concat (map fwd (filter out (heads false)))
                                              (map bwd (filter in (heads true)))))))))
                (distinct))
          (group-by second edges))))

(defn- route-reaches?
  "Does `ctx` reach `b` from `a` over `rel` on the edges it believes, and with
  `with-excepts?` sees: the scoped `genl` closure, or `vaelii.impl.inherit`'s
  fact-relation walk (`wiring/route-reach`), memoized for one read (`route-answer`).  A
  `genl` path crossing `swaps` swap edges reads the scoped signed closure, swapped at an
  odd count (`tax/signed-closure`)."
  [{:keys [kb tax ctx] :as st} with-excepts? rel a b swaps]
  (route-answer st with-excepts? [::route ctx with-excepts? rel a b swaps]
                #(cond
                   (not= 'genl rel) (wiring/route-reach kb rel a b ctx)
                   (zero? swaps)    (tax/genl? tax a b ctx)
                   :else            (contains? ((if (odd? swaps) second first)
                                                (tax/signed-closure tax :up a ctx))
                                               b))))

(defn- firing-stands?
  "Does the rule firing `j` stand at `ctx` with the handles `gone` forced OUT: no handle of
  `gone` states one of its literals, and the backward search (`wiring/goal-reach`) finds
  each goal it matched through a reach, over the claims and edges `ctx` believes, and with
  `with-excepts?` sees, with the placed defeats applied.  Each goal's answer is memoized
  for one read (`route-answer`), so the justifications sharing a goal ask it once.  nil
  when it reads no goal off `j`."
  [{:keys [kb ctx] :as st} with-excepts? j gone]
  (when-let [[goals stated] (wiring/firing-goals kb j)]
    (and (not-any? #(contains? stated %) gone)
         (every? (fn [g] (route-answer st with-excepts? [::goal ctx with-excepts? g]
                                       #(binding [tax/*network-belief* false]
                                          (wiring/goal-reach kb g ctx))))
                 goals))))

(defn- rerouted
  "`{justification-id #{handle}}`: for each justification of `asked` or of a handle of
  `region` that is no premise (the fixpoint, `jtms/region-in`, reads none of a premise's)
  that rests on a handle of `forced`, or on a `genl` or `genlCx` edge whose support
  reaches one and which a second supporter in `up` states with no forced handle in its support, those
  handles read at their label, when the firing stands at the reader another way.  A rule
  firing stands when the backward search finds each goal it matched through a reach
  reached by a claim the reader believes, over edges it believes, and with
  `with-excepts?` a claim and edges it also sees (`firing-stands?`).
  Any other justification stands when every such handle is a witness edge on a path its
  antecedents name and the reader reaches both ends of each path holding one
  (`route-reaches?`), since `tax/supporters` lists a second supporter the reader may not
  believe.  A read inside the search reads its own second routes the same way.
  Nothing is re-derived (docs/nmtms.md, \"Where the layer stops\").  Asks only of a
  justification a forced handle reaches."
  [{:keys [tms recs tax up] :as st} region forced with-excepts? asked]
  (let [clear?     #(not-any? forced (support tms % no-stop))
        edge-gone? (memoize
                    (fn [h]
                      (let [[f a b] (some-> (p/get-sentex recs h) :sentence)]
                        (and (contains? #{'genl 'genlCx} f)
                             (not (clear? h))
                             (boolean (some (fn [[s c]] (and (not= s h) (contains? up c) (clear? s)))
                                            (tax/supporters tax [(keyword f) a b])))))))]
    (into {}
          (keep (fn [j]
                  (let [gone (into #{} (filter #(or (contains? forced %) (edge-gone? %))) (:antecedents j))]
                    (when (seq gone)
                      (let [stands (firing-stands? st with-excepts? j gone)]
                        (if (some? stands)
                          (when stands [(:id j) gone])
                          (let [sentences (into {} (keep (fn [h] (when-let [s (p/get-sentex recs h)]
                                                                   [h (:sentence s)])))
                                                (:antecedents j))
                                paths     (witness-paths sentences)
                                on-path   (into #{} (mapcat :edges) paths)]
                            (when (and (every? #(contains? on-path %) gone)
                                       (every? (fn [{:keys [rel a b edges swaps]}]
                                                 (or (not-any? gone edges)
                                                     (route-reaches? st with-excepts? rel a b swaps)))
                                               paths))
                              [(:id j) gone]))))))))
          (into [] (comp (filter #(or (= asked %) (not (jtms/premise? tms %))))
                         (mapcat #(jtms/supports tms %)) (distinct) (keep #(jtms/justification tms %)))
                region))))

(defn- with-routes
  "`belief-only` with the forced handles `routes` names for a justification
  (`rerouted`) read at their label beside the one `belief-only` names."
  [belief-only routes]
  (if (empty? routes)
    belief-only
    (fn [j] (join-belief-only (belief-only j) (get routes (:id j))))))

(defn- except-hidden-in
  "Is the handle `h`, IN in the network, hidden by the excepts alone, where `excepted?` is
  `except-hidden-fn`'s predicate at one context: IN no longer once each handle of its
  support an except in force names is forced OUT (`jtms/region-in`).  No `defeat` and no
  verdict is read.  With `st`, a read's state, a justification resting on a forced witness
  edge stands where the reader reaches the path's ends another way (`rerouted`)."
  [tms excepted? h st]
  (let [region (support tms h no-stop)
        forced (into #{} (filter excepted?) region)]
    (and (seq forced)
         (not (contains? (jtms/region-in tms region region #{} forced
                                         (with-routes belief-only-antecedent
                                           (when st (rerouted st region forced true nil)))
                                         #{})
                         h)))))

(defn- named-in-support?
  "Does a stored `except` with a premise mark or a justification name a handle of `h`'s
  support (`jtms/support-reaches?`)?  An except hides `h` only by naming one of those
  handles while IN, and one with neither is OUT, so a false answer stands in for both
  support walks below.  Within a chaining run or the settle re-check the answers are held,
  keyed by the stored except count, and each except read is watched
  (`jtms/watch-support!`)."
  [kb h]
  (let [idx        (:index kb)
        tms        (reasoning/tms kb)
        supported? (fn [e] (jtms/watch-support! tms e) (not (jtms/unsupported? tms e)))]
    (jtms/support-reaches? tms h
                           #(and (reads/stored-naming? idx sx/except-functor %)
                                 (boolean (some supported? (reads/as-stored-naming idx sx/except-functor %))))
                           [::named (reads/stored-count-with-functor idx sx/except-functor)])))

(def ^:dynamic *closure-memo*
  "`{:kb kb :m java.util.HashMap}` mapping `[ctx read?]` to the `except-closure-hidden-fn`
  predicate, or nil (default).  `with-recheck-memos` binds it over one re-check, so one
  predicate and its per-handle memo serve every candidate at a placement."
  nil)

(defmacro with-recheck-memos
  "Run `body` with one `except-closure-hidden-fn` predicate per `(kb, ctx, read?)` and one
  `support` region per handle shared by the re-check's reads.  A nested call over the same
  KB reuses the outer memos.  Bind this only over reads: a write to the network or a
  stored record can make either memo stale, so the settle binds it around the re-check's
  reads and again after the guard defeats are placed."
  [kb & body]
  `(let [kb# ~kb]
     (if (and *closure-memo* (identical? kb# (:kb *closure-memo*)))
       (do ~@body)
       (binding [*closure-memo* {:kb kb# :m (java.util.HashMap.)}
                 *support-memo* {:tms (reasoning/tms kb#) :m (java.util.HashMap.)}]
         ~@body))))

(defn except-closure-hidden-fn
  "A predicate `(fn [handle])` answering whether `ctx` reads `handle`, IN in the network, as
  hidden by the excepts alone: an except in force there names it, or names a handle every
  justification route of it rests on.  **nil** when no context of `ctx`'s ancestor set
  states an except (`except-hidden-fn`).  What a placement reads, a firing's and a
  nogood's alike: the stored `except`s and the network, and no `defeat`.  With `read?`, the
  visibility a read asks, a firing that rests on an excepted witness edge stands where
  `ctx` reaches the path's ends another way (`rerouted`).  Under `with-recheck-memos` one
  predicate and its per-handle memo serve a re-check."
  ([kb ctx] (except-closure-hidden-fn kb ctx false))
  ([kb ctx read?]
   (let [m     *closure-memo*
         cache (when (and m (identical? kb (:kb m))) (:m m))
         k     [ctx read?]]
     (if (and cache (.containsKey ^java.util.Map cache k))
       (.get ^java.util.Map cache k)
       (let [hidden?
             (when-let [excepted? (except-hidden-fn kb ctx)]
               (let [tms (reasoning/tms kb)
                     st  (when read? {:kb kb :ctx ctx :tms tms :recs (:records kb)
                                      :tax (reasoning/taxonomy kb) :memo (volatile! {})})]
                 (memoize (fn [h] (boolean (and (jtms/in? tms h) (named-in-support? kb h)
                                                (except-hidden-in tms excepted? h st)))))))]
         (when cache (.put ^java.util.Map cache k hidden?))
         hidden?)))))

(defn- reaching-targets
  "The handles of `targets` that a handle `supports?` answers for rests on through any
  chain, `support`'s reverse: a forward walk over the justifications from each target,
  stopped at the first such handle.  nil once the walks have visited `budget` handles."
  [tms targets supports? budget]
  (loop [ts (seq targets), seen #{}, stack (vec (take 1 ts)), left (long budget), acc []]
    (let [d (peek stack)]
      (cond
        (nil? ts) acc
        ;; this target's walk is done: a supporter rests on it, or none does
        (or (nil? d) (supports? d))
        (let [more (next ts)]
          (recur more #{} (vec (take 1 more)) left (cond-> acc (some? d) (conj (first ts)))))
        (contains? seen d) (recur ts seen (pop stack) left acc)
        (zero? left) nil
        :else (recur ts (conj seen d)
                     (into (pop stack) (comp (keep #(jtms/justification tms %)) (map :consequence))
                           (jtms/dependents tms d))
                     (dec left) acc)))))

(defn- visible-except-targets
  "The handles the stored `except` facts stated in a context of `ctxs` name."
  [idx recs ctxs]
  (into [] (comp (keep #(except-of recs %)) (distinct))
        (reads/as-stored-with-functor-in idx sx/except-functor (set ctxs))))

(defn- genlCx-excepts
  "`[context except-handle]` for each stored `except` naming a handle in the support of a
  `genlCx` supporter in the supporter summary `sups`, and each stored `except` of one of
  those, transitively.  While no more `except`s are stored than `sups` counts (with
  `seen`, stated in a context of `seen`), the direct ones are read forward from their
  targets (`reaching-targets`, under the same budget).  Otherwise they are read from each
  supporter's support, one probe per handle (`reads/as-stored-naming-by-context`).
  Without `seen`, targets are read in every context, as `named-entries` reads them.
  Nothing read while no `except` is stored."
  [kb {n :count :keys [supports? handles]} seen]
  (let [idx (:index kb)]
    (when (reads/stores-any? idx sx/except-functor)
      (let [tms    (reasoning/tms kb)
            recs   (:records kb)
            naming (fn [h] (for [[c hs] (reads/as-stored-naming-by-context idx sx/except-functor h seen)
                                 eh hs]
                             [c eh]))
            vctxs  (when seen
                     (set (first (reads/as-stored-contexts-with-functor idx sx/except-functor seen))))
            direct (if-some [ts (when (<= (if seen
                                            (reads/stored-count-with-functor-in idx sx/except-functor vctxs)
                                            (reads/stored-count-with-functor idx sx/except-functor))
                                          (long n))
                                  (let [targets (if seen
                                                  (visible-except-targets idx recs vctxs)
                                                  (reads/as-stored-named-global idx sx/except-functor))]
                                    (reaching-targets tms targets supports? n)))]
                     (mapcat naming ts)
                     (mapcat (fn [s] (mapcat naming (support tms s no-stop true))) (handles)))]
        ((fn step [todo done]
           (lazy-seq
            (when-let [[[_ eh :as e] & more] (seq todo)]
              (if (contains? done eh)
                (step more done)
                (cons e (step (concat more (naming eh)) (conj done eh)))))))
         direct #{})))))

(defn genlCx-except-contexts
  "The contexts stating an `except` that reaches the support of a `genlCx` supporter in
  the supporter summary `sups` (`genlCx-excepts`), with the contexts stating an `except`
  of one of those, transitively, as a sorted set.  The set splits the readers under a
  moved edge into classes (`tax/context-move`).  When `seen` is given, only `except`s
  stated in a context of `seen` are read."
  ([kb sups] (genlCx-except-contexts kb sups nil))
  ([kb sups seen]
   (into (sorted-set-by #(compare (str %1) (str %2))) (map first) (genlCx-excepts kb sups seen))))

(defn genlCx-excepted?
  "Does a stored `except` reach the support of a `genlCx` supporter in `sups`
  (`genlCx-excepts`)?  `kb/supporter-reaches?` reads this as the `genlCx` filter's presence
  check."
  [kb sups]
  (boolean (seq (genlCx-excepts kb sups nil))))

(defn- cascade-contexts
  "The contexts stating an `except` that names a handle of `hs`, or names one of those
  excepts, transitively: the contexts whose excepts the meta-except cascade over `hs`
  reads (`exception-states`)."
  [idx hs]
  (loop [todo (vec hs), seen (set hs), ctxs #{}]
    (if-let [h (peek todo)]
      (let [named (reads/as-stored-naming-by-context idx sx/except-functor h)
            ehs   (into [] (comp (mapcat second) (remove seen)) named)]
        (recur (into (pop todo) ehs) (into seen ehs) (into ctxs (map first) named)))
      ctxs)))

(defn- reader-meets
  "`ctxs` closed under the maximal common descendants of their pairs, over the `genlCx`
  edges `handle`'s except read takes (`staged`): the scoped ones (`tax/meet-closure`) while
  `two-stage?` and `handle` installs no `genlCx` edge, else the unscoped ones
  (`tax/meet-closure-global`).  A `genlCx` supporter's read runs inside the scoped `genlCx`
  walk, which a scoped read would enter again."
  [kb handle ctxs]
  (let [tax (reasoning/taxonomy kb)]
    (if (and (two-stage? kb) (not (tax/context-supporter? tax handle)))
      (tax/meet-closure tax ctxs)
      (tax/meet-closure-global tax ctxs))))

(defn closure-excepted-anywhere?
  "Is `handle` hidden from at least one context by the excepts alone
  (`except-closure-hidden-fn`)?  It asks the contexts stating an except of the cascade over
  the support (`cascade-contexts`), closed under the maximal common descendants of their
  pairs (`reader-meets`).  Every reader sees the excepts one of those contexts sees, so
  excepts stated in two sibling contexts are read together below both.  It costs the
  support and not the standing excepts on other targets."
  [kb handle]
  (let [idx (:index kb)]
    (boolean
     (when (and (reads/stores-any? idx sx/except-functor) (named-in-support? kb handle))
       (let [ctxs (cascade-contexts idx (support (reasoning/tms kb) handle no-stop))]
         (some #(when-let [hidden? (except-closure-hidden-fn kb %)] (hidden? handle))
               (reader-meets kb handle ctxs)))))))

(defn defeated-anywhere?
  "Can a placed defeat remove `handle` from some context's belief: a stored `defeat` names
  a handle of its support?  One count read per handle of the support, and none on the
  standing defeats on other targets."
  [kb handle]
  (let [idx (:index kb)]
    (boolean (when (reads/stores-any? idx sx/defeat-functor)
               (some #(reads/stored-naming? idx sx/defeat-functor %)
                     (support (reasoning/tms kb) handle no-stop))))))

(defn- named-entries
  "`[[defeat targets] [except targets]]`, each entry keyed by its functor and present when
  a fact of the functor is stored, the first only with `defeats?`: a delay of the handles
  the stored `defeat`s and `except`s name (`reads/as-stored-named-global`), so a caller
  that needs only whether one is stored reads two counts, and one that counts or probes
  them reads the index by the key."
  [kb defeats?]
  (let [idx   (:index kb)
        entry (fn [f] (clojure.lang.MapEntry/create f (delay (reads/as-stored-named-global idx f))))]
    (seq (cond-> []
           (and defeats? (reads/stores-any? idx sx/defeat-functor)) (conj (entry sx/defeat-functor))
           (reads/stores-any? idx sx/except-functor) (conj (entry sx/except-functor))))))

(defn supporter-entries
  "What the taxonomy's whole-KB presence-check callback answers for a reader's belief
  (`tax/install-supporter-visibility!`): nil when no `except` and no `defeat` is stored,
  else the entries `[defeat targets]` and `[except targets]`, each a delay of the set of
  handles the stored facts of that functor name.  Two counts on the index."
  [kb]
  (named-entries kb true))

(defn except-entries
  "`supporter-entries` over the stored `except`s alone: what a firing's witness search
  reads (`tax/*network-belief*`)."
  [kb]
  (named-entries kb false))

(defn placed-reads?
  "Does a read owe the walk over the placed nogoods (`defeat-hidden-fn`): a `defeat` is
  stored, or a placed `(contradicts …)` beside a stored `except`, which can lower a
  member's class at the reader that sees it (`conflict-loser?`)."
  [kb]
  (let [idx (:index kb)]
    (boolean (or (reads/stores-any? idx sx/defeat-functor)
                 (and (reads/stores-any? idx sx/except-functor)
                      (pos? (reads/stored-count-with-functor idx 'contradicts)))))))

(defn exemption-reads?
  "Can a placement be exempt at some reader: a `(contradicts …)` is stored beside a
  `siblingDisjointException` or an equality edge (`exempt-justifications`), or a `defeat`
  beside such an exception (`pair-exempted?`).  The whole-KB presence check of
  `exempting-at?` and of the settle's report."
  [kb]
  (let [tax  (reasoning/taxonomy kb)
        idx  (:index kb)
        sib? (tax/sib-exceptions? tax)]
    (and (or sib? (seq (tax/equality-edges tax)))
         (or (pos? (reads/stored-count-with-functor idx 'contradicts))
             (and sib? (reads/stores-any? idx sx/defeat-functor))))))

(defn- forced-reads?
  "Can a forced-monotonic declaration hide a handle at some reader: a predicate a
  declaration makes forced-monotonic outside the baseline set (`decide/declared`) has a
  rule concluding it, or a rule reading it that some reader of the rule may not see a
  declaration beside, or a rule's consequent functor is a variable.  A declaration IN in
  the network that no stored `except` or `defeat` names is seen by every reader whose
  ancestor set holds its context, so a rule whose own context's ancestor set holds one is
  read alike at every reader of it.  The rule's ancestor set is the unscoped one; the
  reader's is `read-up`'s, scoped while `two-stage?`.  Read over every context and held for one stretch of
  the change clock: it is the whole-KB presence check of `walk-reads?`, and each reader
  scopes it (`forced-state`)."
  [kb]
  (let [tax (reasoning/taxonomy kb)]
    (tax/clock-held
     tax ::forced-reads :global
     #(let [idx     (:index kb)
            tms     (reasoning/tms kb)
            named?  (fn [f h] (and (reads/stores-any? idx f) (reads/as-stored-naming idx f h)))
            seen?   (fn [h] (and (jtms/in? tms h)
                                 (not (named? sx/except-functor h))
                                 (not (named? sx/defeat-functor h))))
            unseen? (fn [ds rc]
                      (let [up (tax/context-up-global tax rc)]
                        (not-any? (fn [[h c]] (and (contains? up c) (seen? h))) ds)))]
        (boolean (when-let [declared (seq (decide/declared tax))]
                   (or (seq (reads/as-stored-rules-by-consequent-global idx p/var-consequent-key))
                       (some (fn [[[_ pred] ds]]
                               (or (seq (reads/as-stored-rules-by-consequent-global idx pred))
                                   (some (partial unseen? ds)
                                         (reads/as-stored-rule-contexts-by-antecedent-global idx pred))))
                             declared))))))))

(defn walk-reads?
  "Does a belief-filtered read owe the walk (`defeat-hidden-fn`): `placed-reads?`, a
  placement some reader can exempt (`exemption-reads?`), or a forced-monotonic declaration
  that can hide a handle at some reader (`forced-reads?`)."
  [kb]
  (boolean (or (placed-reads? kb) (exemption-reads? kb) (forced-reads? kb))))

(defn- exempting-at?
  "Can a placement be exempt at a reader with ancestor set `up`: `exemption-reads?`, a
  `(contradicts …)` stated in a context of `up`, and an exemption source the reader sees,
  which is a `siblingDisjointException` or an equality relation stated in a context of
  `up`.  Each extent is read by context (`reads/stores-in?`), so the answer is flat in the
  placements and sources stated where the reader does not see."
  [kb up]
  (let [idx (:index kb)
        in? #(reads/stores-in? idx % up)]
    (boolean (and (exemption-reads? kb)
                  (in? 'contradicts)
                  (or (in? 'siblingDisjointException)
                      (some in? rewrite/equality-relations))))))

;; The forced-monotonic reading decides which declarations the reader sees (`forced-state`),
;; through `in-force?`, whose verdict reads that reading (`forced-member-fn`): the two recur into
;; each other.  `verdict-at` and `mark-defeated` recur through a mark's own defeat.
(declare in-force?)

(defn- forced-state
  "What the forced-monotonic declarations read at a reader with ancestor set `up`: `:on?`,
  its forced-monotonic reading (`decide/reader-reading`), which sees a declaration IN in the
  network, stated in a context of `up`, hidden by no except in force there and named by no
  `defeat` in force at the reader (`in-force?`, read over the baseline set); and
  `:void?`, whether a predicate declared where it does not see is read by a rule stated in
  `up`, or one it sees declared is concluded by one, or a rule stated in `up` concludes a
  variable functor.
  The contexts stating a rule on a predicate are read off the antecedent index over every
  context and kept by `up`, with no rule record fetched.  `:void?` reads the rules before
  `seen?`, so `in-force?` runs only for a predicate a rule reads or concludes."
  [kb tax tms up excepted?]
  (let [declared  (decide/declared tax)
        idx       (:index kb)
        base      (delay {:kb kb :tax tax :tms tms :recs (:records kb) :idx idx :up up
                          :excepted? excepted? :exempting? (exempting-at? kb up)
                          :forced {:on? (decide/global-reading tax)}})
        ;; each declaration's answer is read once per forced state, with a memo of its own
        answers   (volatile! {})
        defeated? (fn [h]
                    (let [v (get @answers h ::absent)]
                      (if (identical? ::absent v)
                        (let [r (boolean
                                 (when-let [ds (seq (reads/as-stored-naming idx sx/defeat-functor h up))]
                                   (let [st (assoc @base :memo (volatile! {}))]
                                     (some #(in-force? st %) ds))))]
                          (vswap! answers assoc h r)
                          r)
                        v)))
        seen?    (fn [h c] (and (contains? up c) (jtms/in? tms h) (not (and excepted? (excepted? h)))
                                (not (defeated? h))))
        on?      (if (seq declared) (decide/reader-reading tax seen?) (decide/global-reading tax))]
    (if (empty? declared)
      {:on? on?}
      (let [sees? (fn [[_ ds]] (boolean (some (fn [[h c]] (seen? h c)) ds)))]
        {:on?    on?
         :void?  (boolean
                  (or (some (fn [[[_ pred] :as e]]
                              (and (some #(contains? up %)
                                         (reads/as-stored-rule-contexts-by-antecedent-global idx pred))
                                   (not (sees? e))))
                            declared)
                      (some (fn [[[_ pred] :as e]]
                              (and (seq (reads/as-stored-rules-by-consequent-in idx pred up))
                                   (sees? e)))
                            declared)
                      (and (seq (reads/as-stored-rules-by-consequent-in idx p/var-consequent-key up))
                           (some sees? declared))))}))))

(defn- opposed-forced?
  "Is a body of a predicate of the forced-monotonic set stored in both polarities, read
  whole: one or two counts per predicate of the set (`reads/stores-opposed-with-functor?`,
  `reads/stores-opposed-between?`), whatever the number of opposed bodies."
  [kb tax]
  (let [idx (:index kb)]
    (boolean
     (or (some (partial reads/stores-opposed-with-functor? idx)
               (decide/forced-predicates tax :forced-monotonic))
         (some (partial reads/stores-opposed-between? idx)
               (decide/forced-predicates tax :forced-between-predicates))))))

(defn- opposed-functor?
  "`opposed-forced?` for the one functor `f`."
  [tax idx f]
  (or (and (decide/forced-monotonic? tax :forced-monotonic f)
           (reads/stores-opposed-with-functor? idx f))
      (and (decide/forced-monotonic? tax :forced-between-predicates f)
           (reads/stores-opposed-between? idx f))))

(defn- yielding-reads?
  "Can a defeat name a `:monotonic` handle: a body stored in both polarities is a
  forced-monotonic literal over every reader (`decide/forced-literal?`), and
  `decide/verdict` defeats its denial at any class (`opposed-forced?`).  Held in the
  taxonomy's closure memo across writes while no fact leaves `kb`'s index
  (`note-stored!`'s `:leaving`) and the index and the KB-wide forced-monotonic sets stand:
  the answer is one for every reader.  A store adds an opposed body and removes none, so a
  held true stays true and a held false asks only the functors stored since (`:fs`)."
  [kb tax]
  (let [memo  (:closure-memo @tax)
        idx   (:index kb)
        w     (observe/except-writes (:clock kb))
        ;; the counts are read before the index, so a store this read misses is one the
        ;; next read asks
        {:keys [leaving base fs]} @w
        bw    (some-> (observe/base-except-writes (:clock kb)) deref)
        at    [w leaving idx (:leaving bw) (some-> bw :base (+ (count (:fs bw))))
               (tax/props tax :forced-monotonic) (tax/props tax :forced-between-predicates)]
        top   (+ (long base) (count fs))
        prev  (some-> memo deref ::yielding)
        same? (and prev (= at (:at prev)))
        since (when (and same? (>= (long (:seen prev)) (long base)))
                (subvec fs (- (long (:seen prev)) (long base))))
        y     (cond
                (nil? since)      (opposed-forced? kb tax)
                (:yielding? prev) true
                :else             (boolean (some #(opposed-functor? tax idx %) (distinct since))))]
    (when (and memo (not (and same? (= top (:seen prev)))))
      (swap! memo assoc ::yielding {:at at :seen top :yielding? y}))
    y))

(defn- reader-frame
  "What the walk reads at `ctx` that only a move `frames-hold?` reads can change: the
  reader state without its one-read memo and `:yielding?`, or nil when `ctx` is a variable,
  the read takes the network reading (`tax/*network-belief*`), or no defeat is stored, no
  except is in force at `ctx` and no placement can be exempt at `ctx` (`exempting-at?`).
  `:closable?` is true when only a defeat stated in a context `ctx` sees can hide a
  handle there: no except is stated in one, no placement can be exempt (`region-at`) and
  the forced-monotonic declarations hide nothing there (`forced-state`).
  The ancestor set is `read-up`'s when an except is stated in the unscoped one."
  [kb ctx]
  (let [idx   (:index kb)
        ndefs (reads/stored-count-at idx [sx/defeat-functor])]
    (when-not (or tax/*network-belief* (sx/variable? ctx) (not (walk-reads? kb)))
      (let [tax        (reasoning/taxonomy kb)
            excepted?  (except-hidden-fn kb ctx)
            up         (if excepted? (read-up kb ctx) (tax/context-up-global tax ctx))
            tms        (reasoning/tms kb)
            exempting? (exempting-at? kb up)
            forced     (forced-state kb tax tms up excepted?)
            hides?     (boolean (:void? forced))]
        (when (or (pos? ndefs) excepted? exempting? hides?)
          {:kb kb :ctx ctx :tms tms :recs (:records kb) :tax tax :up up
           :idx idx
           :excepted? excepted?
           :exempting? exempting?
           :forced forced
           :closable? (not (or excepted? exempting? hides?))
           :conflicts? (pos? (reads/stored-count-with-functor (:index kb) 'contradicts))})))))

(defn- with-read-memo
  "`frame` as one stretch of the change clock reads it, with `yielding-reads?`' answer
  `yielding?` and a fresh one-read memo."
  [frame yielding?]
  (when frame
    (assoc frame :yielding? yielding? :memo (volatile! {}))))

(def ^:private clock-frame-limit
  "The most contexts a change-clock value keeps a frame for (`clock-frame`), cleared
  wholesale past it, like the resident cache that holds them."
  256)

(defn- clock-frame
  "`reader-frame` at `ctx`, kept in `kb`'s resident cache for one value of the change clock,
  so the reads between two writes build one frame per context.  This reads `clocked` and
  not `cached`, so a held-values scope reads what a rebuild reads.  The frames sit under one
  key of the cache: a read across many contexts clears only each other."
  [kb ctx]
  (when-not (or tax/*network-belief* (sx/variable? ctx))
    (caches/read-through (observe/clocked (:clock kb) (reasoning/qcn kb) ::frames (fn [_] (atom {})))
                         (caches/limit-of :resident clock-frame-limit)
                         [ctx tax/*search* tax/*edge-stage*]
                         #(reader-frame kb ctx))))

(defn- build-reader-state
  "What the walk reads at `ctx`, with a one-read memo of its own, or nil (`reader-frame`).
  A memo holds the defeats its read has open, so no two reads share one."
  [kb ctx]
  (when-let [fr (clock-frame kb ctx)]
    (with-read-memo fr (yielding-reads? kb (:tax fr)))))

;; ---- a pass's reader states ----------------------------------------------------------
;;
;; What a frame reads and what retires it: docs/nmtms.md, "A pass's reader states".

(def ^:private declaration-functors
  "The functors of the forced-monotonic declarations (`decide/declared`)."
  ['forced_monotonic_predicate 'forced_monotonic_between_predicates])

(def ^:private frame-functors
  "The functors whose stored facts, either polarity, a reader frame reads by storage."
  (into #{sx/defeat-functor sx/except-functor 'contradicts 'siblingDisjointException}
        (concat declaration-functors rewrite/equality-relations)))

(defn frame-write-count
  "How many times a rule or a fact of `frame-functors` has entered or left `kb`'s index or
  its fork base's (`note-stored!`).  The count moves whenever the stored `except`s and
  `defeat`s, and so the targets they name, can have moved."
  [kb]
  (+ (long (:frames @(observe/except-writes (:clock kb))))
     (long (or (some-> (observe/base-except-writes (:clock kb)) deref :frames) 0))))

(defn- log-stored
  "`w` (`note-stored!`) with `f` logged as the functor of the next fact stored, `:fs`'s
  i-th the (`:base` + i + 1)-th such store.  Past 256 the oldest 128 are dropped into a
  copy, since a `subvec` keeps every element of the vector under it."
  [{:keys [base fs] :as w} f]
  (if (< (count fs) 256)
    (assoc w :fs (conj fs f))
    (assoc w :base (+ (long base) 128) :fs (conj (into [] (subvec fs 128)) f))))

(defn note-stored!
  "Count `sx` entering (`stored?`) or leaving the index of `kb` when a reader frame reads
  it by storage (a rule, or a fact whose functor, under one `not`, is in `frame-functors`):
  `:frames`.  The counts are the store's (`observe/except-writes`).  Every fact is counted
  leaving (`:leaving`) and logged by functor entering (`log-stored`), which
  `yielding-reads?` reads against the reader's forced-monotonic sets.  Called at each index
  write of a record: `kb/create-sentex`, `kb/respell-sentex!` and
  `integrate/sentex-removed!`; a write that bypasses them calls `note-rewritten`."
  [kb sx stored?]
  (let [s      (:sentence sx)
        f      (when s (nm/functor (if (sx/negation? s) (second s) s)))
        rule?  (some? (:antecedent sx))
        frame? (or rule? (contains? frame-functors f))
        fact?  (and (not rule?) (symbol? f))]
    (when (or frame? fact?)
      (swap! (observe/except-writes (:clock kb))
             #(cond-> %
                frame?                    (update :frames inc)
                (and fact? (not stored?)) (update :leaving inc)
                (and fact? stored?)       (log-stored f)))))
  nil)

(defn note-rewritten
  "Count a write of `kb`'s index that bypassed `note-stored!` as a frame functor and a
  fact leaving, so every frame and `yielding-reads?` answer held for
  `kb` reads again.  Called once the writes land by `reindex/reindex`, an import's record
  phase and `core/clear!`.  `record-edit/apply!` does not call it: it writes only a KB
  with no belief, and `settle-record-edits!` builds belief by `reindex` or `recover`."
  [kb]
  (swap! (observe/except-writes (:clock kb)) #(-> % (update :frames inc) (update :leaving inc)))
  nil)

(defn- frame-inputs
  "What a reader frame reads off the store and the taxonomy, as one value to compare.
  KB-wide: the frame at every context reads a part of each."
  [kb]
  (let [tax (reasoning/taxonomy kb)
        w   (observe/except-writes (:clock kb))]
    [(:index kb) w (frame-write-count kb)
     (tax/relation-epoch tax) (tax/relation-gen tax :genlCx)
     (tax/props tax :forced-monotonic) (tax/props tax :forced-between-predicates)
     (tax/sib-exceptions? tax) (boolean (seq (tax/equality-edges tax)))]))

(defn- frame-watch
  "What the frames a pass builds from now on are kept under: `frame-inputs`, the stored
  excepts and declarations with the set of those IN, a mark of the touched sets taken
  before their labels are read (`jtms/touch-mark`), and `:declaration-defeated?` when a stored `defeat`
  in any context names a declaration: the frames of every context are kept together."
  [kb]
  (let [idx   (:index kb)
        tms   (reasoning/tms kb)
        mark  (jtms/touch-mark-if-kept tms)
        decls (into [] (mapcat #(reads/as-stored-with-functor idx %)) declaration-functors)
        hs    (into (set decls) (reads/as-stored-with-functor idx sx/except-functor))]
    {:inputs   (frame-inputs kb)
     :watched hs
     :in      (into #{} (filter #(jtms/in? tms %)) hs)
     :mark    mark
     :declaration-defeated? (boolean (and (reads/stores-any? idx sx/defeat-functor)
                                          (some #(reads/stored-naming? idx sx/defeat-functor %)
                                                decls)))}))

(defn- frames-hold?
  "`w` (`frame-watch`) with a fresh mark when every frame kept under it reads now as it did
  when built, else nil: nothing in `frame-inputs` moved, no watched handle went IN or OUT,
  and no defeat names a declaration.  The labels read are those of the watched handles the
  touched sets recorded since `w`'s mark (`jtms/touched-since`), or of every watched handle
  when a reset outdated the mark.  A thread reading held belief keeps none."
  [kb w]
  (when (and w
             (not (:declaration-defeated? w))
             (not (observe/held-reader? (:clock kb)))
             (= (:inputs w) (frame-inputs kb)))
    (let [tms    (reasoning/tms kb)
          [g]    (:mark w)
          mark   (jtms/touch-mark-if-kept tms)
          in     (:in w)
          seen   (:watched w)
          labels (if (and g (= g (first mark)))
                   (filter #(contains? seen %) (jtms/touched-since tms (:mark w)))
                   seen)]
      (when (every? #(= (contains? in %) (jtms/in? tms %)) labels)
        (assoc w :mark mark)))))

(def ^:dynamic *reader-states*
  "A volatile a pass that reads many handles binds (`with-reader-states`), holding per KB
  each context's reader frame while `frames-hold?` and its reader state for one value of
  `observe/change-clock`, or nil."
  nil)

(defmacro with-reader-states
  "Run `body` with a `*reader-states*` memo, the one already bound if there is one."
  [& body]
  `(binding [*reader-states* (or *reader-states* (volatile! nil))] ~@body))

(def ^:private kept-kbs
  "How many KBs one `*reader-states*` memo keeps states for: a pass reads its KB and, for
  the feed, the KB before its write (`kb/prior-kb`)."
  4)

(defn- kb-states
  "The states `*reader-states*` value `slots` keeps for `kb`, told apart by the identity of
  its reasoning volatile: a rebuild KB shares the index and a prior KB the configuration."
  [slots kb]
  (let [r (:reasoning kb)]
    (some #(when (identical? r (nth % 0)) (nth % 1)) slots)))

(defn- keep-kb-states
  "`slots` with `v` as `kb`'s states, the oldest other KB's dropped past `kept-kbs`."
  [slots kb v]
  (let [r  (:reasoning kb)
        vs (conj (filterv #(not (identical? r (nth % 0))) slots) [r v])]
    (if (> (count vs) kept-kbs) (subvec vs (- (count vs) kept-kbs)) vs)))

(defn- reader-state
  "`build-reader-state` at `ctx`, kept in `*reader-states*`: the state while the change
  clock stands, and its frame while `frames-hold?`.  The network reading builds none, and
  the key holds `tax/*search*` and `tax/*edge-stage*`."
  [kb ctx]
  (if-let [m (when-not tax/*network-belief* *reader-states*)]
    (let [now (observe/change-clock (:clock kb))
          v0  (kb-states @m kb)
          v   (if (and v0 (== now (long (:clock v0 -1))))
                v0
                (if-let [w (and v0 (frames-hold? kb (:watch v0)))]
                  (assoc v0 :watch w :clock now :states {})
                  {:clock now :watch nil :frames {} :states {}}))
          k   [ctx tax/*search* tax/*edge-stage*]]
      (if-let [e (find (:states v) k)]
        (do (when-not (identical? v v0) (vswap! m keep-kb-states kb v))
            (val e))
        (let [w  (or (:watch v) (frame-watch kb))
              fe (find (:frames v) k)
              fr (if fe (val fe) (reader-frame kb ctx))
              st (when fr (with-read-memo fr (yielding-reads? kb (:tax fr))))]
          (vswap! m keep-kb-states kb
                  (-> (assoc v :watch w)
                      (assoc-in [:frames k] fr)
                      (assoc-in [:states k] st)))
          st)))
    (build-reader-state kb ctx)))

(defn- sees-defeat?
  "Is a defeat stated in a context of the reader's ancestor set: the contexts `defeat`'s
  predicate extent lists, intersected with that set, kept in the read's memo.  The extent
  holds both polarities, and no `(not (defeat …))` is stored: `checks/check-no-defeat`
  refuses `defeat` in every asserted literal, a negation included, and the engine stores
  only the positive form."
  [{:keys [idx up memo]}]
  (let [v (get @memo ::sees-defeat ::absent)]
    (if (identical? ::absent v)
      (let [r (reads/stores-in? idx sx/defeat-functor up)]
        (vswap! memo assoc ::sees-defeat r)
        r)
      v)))

(defn- mark-key?
  "Is taxonomy key `k` a permuting or `reifiable_function` mark's: `[:prop :symmetric p]`,
  `[:commuting p g]` or `[:prop :reifiable f]`?"
  [k]
  (case (nth k 0 nil)
    :prop      (contains? #{:symmetric :reifiable} (nth k 1 nil))
    :commuting true
    false))

(defn- in-mark-support?
  "Is `t` in the support of a mark statement (`support`, read upward): `t` or a handle
  above it installs a mark key (`mark-key?`, `reads/as-stored-installed-keys`), each step
  up a justification that rests on the handle below and concludes a handle that is not a
  premise, since `support` does not descend past one."
  [tms idx t]
  (loop [seen #{}, stack [t]]
    (if-let [x (peek stack)]
      (let [stack (pop stack)]
        (cond
          (contains? seen x) (recur seen stack)
          (some mark-key? (reads/as-stored-installed-keys idx x)) true
          :else (recur (conj seen x)
                       (into stack (comp (keep #(jtms/justification tms %))
                                         (filter #(some #{x} (jtms/rests-on %)))
                                         (map :consequence)
                                         (remove #(jtms/premise? tms %)))
                             (jtms/dependents tms x)))))
      false)))

(defn- mark-hazard?
  "Does a defeat stated in a context the reader sees name a handle in the support of a
  statement of a permuting or `reifiable_function` mark (`mark-key?`)?  A defeat hides a
  `:monotonic` handle only through such a mark: a `respell` justification rests on its
  marks and takes its class from the written row alone (`jtms/class-antecedents`).  Read
  once per read and kept in its memo, from the smaller side by index counts: the defeats
  stated in contexts of the reader's ancestor set, each target walked up its dependents
  (`in-mark-support?`), or the mark statements, each walked down its support with an index
  read per handle.  The marks are read from every context, since a mark the reader does
  not see still sorts the rows it reads (`tax/has-prop?`).  Held per ancestor set for
  one stretch of the change clock (`tax/clock-held`) as well, since each `excepted?`
  builds a reader state of its own."
  [{:keys [tms tax idx recs up memo] :as st}]
  (let [v (get @memo ::mark-hazard ::absent)]
    (if (identical? ::absent v)
      (let [t  @tax
            r  (tax/clock-held
                tax ::mark-hazard up
                (fn []
                  (boolean
                   (and (sees-defeat? st)
                        (if (<= (reads/stored-count-with-functor-in idx sx/defeat-functor up)
                                (+ (count (get-in t [:props :symmetric])) (count (:commuting t))
                                   (count (get-in t [:props :reifiable]))))
                          (some #(some->> (defeat-target* (:sentence (p/get-sentex recs %)))
                                          (in-mark-support? tms idx))
                                (reads/as-stored-with-functor-in idx sx/defeat-functor up))
                          (some (fn [k]
                                  (some (fn [m] (some #(reads/as-stored-naming idx sx/defeat-functor % up)
                                                      (support tms m no-stop)))
                                        (keys (tax/supporters tax k))))
                                (concat (map #(vector :prop :symmetric %) (get-in t [:props :symmetric]))
                                        (for [[p gs] (:commuting t), g gs] [:commuting p g])
                                        (map #(vector :prop :reifiable %) (get-in t [:props :reifiable])))))))))]
        (vswap! memo assoc ::mark-hazard r)
        r)
      v)))

(defn- region-at
  "The support of `h` the walk reads at the reader (`support` with `stop?`), or nil when
  nothing in it can be hidden there: the reader's state is `:closable?` and no defeat is
  stated in a context it sees (`sees-defeat?`, read before any support handle).  A read
  there costs the defeat extent's contexts the reader sees, flat in the depth of the
  support and in the defeats stated elsewhere."
  [{:keys [tms closable?] :as st} h stop?]
  (when (or (not closable?) (sees-defeat? st))
    (support tms h stop?)))

(defn- by-content
  "The handles `hs` in content order (sentence, then context)."
  [recs hs]
  (nm/sort-by-content-key (fn [d] (let [s (p/get-sentex recs d)] [(:sentence s) (:context s)])) hs))

(defn- nogood-justifications
  "The justifications of the handle `x` under `nogood-informant`."
  [tms x]
  (into [] (comp (keep #(jtms/justification tms %)) (filter #(= nogood-informant (:informant %))))
        (jtms/supports tms x)))

(defn- member-sets
  "Each `nogood` justification of the defeat `d` naming `l`, paired with the members of
  the placed nogood it concludes: `[j members contradicts]`, where `contradicts` is the
  `(contradicts …)` at `d`'s context with a `nogood` justification on the same
  antecedents, read off the term index by `l`.  A defeat several nogoods share has one
  pair per nogood, in content order of their `contradicts`."
  [{:keys [kb recs tms]} d l]
  (when-let [js (seq (nogood-justifications tms d))]
    (let [ctx   (:context (p/get-sentex recs d))
          ctrs  (into [] (keep (fn [h]
                                 (let [c (p/get-sentex recs h) s (:sentence c)]
                                   (when (and (seq? s) (= 'contradicts (first s)) (= ctx (:context c)))
                                     [h (into #{} (map sx/handle-id) (rest s))
                                      (into #{} (map #(set (:antecedents %)))
                                            (nogood-justifications tms h))]))))
                      (reads/as-stored-naming-handle (:index kb) l))
          order (zipmap (by-content recs (map first ctrs)) (range))]
      (sort-by (comp order peek)
               (for [j js, [h ms antes] ctrs :when (contains? antes (set (:antecedents j)))]
                 [j ms h])))))

(defn- mark-defeated
  "The handles of `region`, a support, that a defeat in force at the reader names and that
  lie in the support of a mark a `respell` justification of `region` rests on
  (`jtms/respell-informant`, every antecedent but the first)."
  [{:keys [tms idx up] :as st} region]
  (let [marks (into #{} (comp (mapcat #(jtms/supports tms %)) (keep #(jtms/justification tms %))
                              (filter #(= jtms/respell-informant (:informant %)))
                              (mapcat #(rest (:antecedents %))))
                    region)]
    (into #{} (filter (fn [t] (some #(in-force? st %) (reads/as-stored-naming idx sx/defeat-functor t up))))
          (into #{} (mapcat #(support tms % no-stop)) marks))))

(defn- forced-member-fn
  "`(fn [h])`: is the handle `h` a forced-monotonic literal under the reader's
  forced-monotonic reading (`forced-state`'s `:on?`)?"
  [{:keys [kb recs forced]}]
  (fn [h] (boolean (some-> (p/get-sentex recs h) :sentence
                           (as-> s (decide/forced-literal? kb s (:on? forced)))))))

(defn- member-sentence
  "`(fn [h])`: the stored sentence of the handle `h`, which `decide/verdict` reads to find
  a denial of a forced-monotonic member."
  [{:keys [recs]}]
  (fn [h] (:sentence (p/get-sentex recs h))))

(defn- excepted-rule?
  "Does a believed `exceptWhen` stand against the rule at `rh`: one stored against it,
  IN in the network, read off the term index once the rule is in the watched-rule set
  (`provers/rule-exception-entries` reads the same records)."
  [{:keys [tms recs idx]} rh]
  (boolean (and (reads/watched-rule? idx rh)
                (some #(when-let [s (:sentence (p/get-sentex recs %))]
                         (and (sx/exceptWhen-meta? s) (= rh (sx/exceptWhen-rule-handle s))
                              (jtms/in? tms %)))
                      (reads/as-stored-naming-handle idx rh)))))

(defn- forced-void
  "The ids of the justifications of `x` the reader reads void.  Each is a rule firing valid
  in the network whose conclusion `x` is a forced-monotonic literal at the reader.  The
  firing is no `decide/forced-rule?` under the reader's reading, or its rule has an
  `exceptWhen` the reader believes.  The network reads the antecedents over every reader and
  the conclusion on the baseline set (`checks/network-void?`), so the reader can see less,
  or more, than the network does."
  [{:keys [kb tms recs forced] :as st} x]
  (let [on? (:on? forced)
        js  (into [] (comp (keep #(jtms/justification tms %))
                           (filter #(and (integer? (:informant %)) (not (jtms/forced? tms :void (:id %))))))
                  (jtms/supports tms x))
        s   (when (seq js) (:sentence (p/get-sentex recs x)))]
    (when (and s (not (sx/negation? s)) (decide/forced-literal? kb s on?))
      (into #{}
            (comp (filter (fn [j]
                            (when-let [r (p/get-sentex recs (:informant j))]
                              (when (seq (:antecedent r))
                                (let [b (delay (:bindings (p/get-justification recs (:id j))))]
                                  (or (not (decide/forced-rule? kb r on? b (:antecedents j)))
                                      (excepted-rule? st (:informant j))))))))
                  (map :id))
            js))))

(defn- verdict-at
  "`decide/verdict` over `members` with the classes the reader reads: the network's, or,
  where an except in force at the reader reaches the members' support, or a defeat in
  force there reaches a mark a `respell` justification in it rests on (`mark-defeated`),
  the classes the support carries with those targets forced OUT
  (`jtms/classes-in-region`).  nil when such a target hides a member.  An except naming
  `spared` is not applied.  The forced-monotonic reading is the reader's
  (`forced-member-fn`)."
  ([st members] (verdict-at st members nil))
  ([{:keys [tms excepted?] :as st} members spared]
   (let [forced? (forced-member-fn st)
         marks?  (mark-hazard? st)
         region  (when (or excepted? marks?)
                   (into #{} (mapcat #(support tms % no-stop true)) members))
         ex      (cond-> #{}
                   excepted? (into (filter #(and (excepted? %) (not= spared %))) region)
                   marks?    (into (mark-defeated st region)))]
     (if (empty? ex)
       (decide/verdict #(or (jtms/defeat-class tms %) :default) forced? (member-sentence st) members)
       (let [in (jtms/region-in tms region region #{} ex belief-only-antecedent #{})]
         (when (every? #(contains? in %) members)
           (let [classes (jtms/classes-in-region tms region in belief-only-antecedent)]
             (decide/verdict #(get classes % :default) forced? (member-sentence st) members))))))))

;; `in-force?` reads whether the reader believes the defeat itself
;; (`believed-in`), and `believed-in` reads which defeats are in force over the support
;; it walks: a defeat's own support holds its target, so the two recur into each other.
;; `guard-in-force?` reads a guard defeat's blockers through `believed-in` too
;; (`guard-seen-fn`).
(declare believed-in)

(defn- unseen-fn
  "`(fn [h])`: does the reader not believe and see the handle `h`: OUT in the network, or
  IN and not read believed there (`believed-in` with the excepts)?  Each answer is kept in
  the read's memo (`kept`).  The exemptions read the reader's bindings and equality
  supporters through it (`decide/exempt-at?`)."
  [{:keys [tms memo] :as st}]
  (fn [h] (kept memo [::unseen h] #(not (and (jtms/raw-in? tms h) (believed-in st h true))))))

(defn- in-force?
  "Is the defeat at `d` in force at the reader: IN, no except in force hiding it, and IN
  at the reader through one of its `nogood` justifications whose nogood convicts its
  target there.  A nogood convicts when the verdict at the reader over its members names
  the target and no `siblingDisjointException`, equality edge or binding the reader reads
  removes it (`decide/exempt-at?`).  The justification is read with the defeat's other
  justifications invalid, the excepts in force and the target exempt
  (`placed-belief-only`), a `guard` one never counting.  Given the target `x`, both reads
  leave an except of `x` unapplied (key `[::belief d]`).  `in-force-once` closes a cycle."
  ([st d] (in-force? st d nil))
  ([{:keys [tms recs excepted?] :as st} d x]
   (let [spared (when (and x excepted? (excepted? x)) x)]
     (in-force-once
      st (if spared [::belief d] d)
      (fn []
        (let [l (defeat-target* (:sentence (p/get-sentex recs d)))]
          (boolean
           (and l (jtms/in? tms d)
                (not (and excepted? (excepted? d)))
                (let [pairs    (member-sets st d l)
                      convicts (into #{} (comp (map second) (distinct)
                                               (filter #(and (= {:defeat l} (verdict-at st % spared))
                                                             (not (decide/exempt-at? (:kb st) % (:up st)
                                                                                     (unseen-fn st))))))
                                     pairs)
                      through  (into #{} (keep (fn [[j ms]] (when (convicts ms) (:id j)))) pairs)]
                  (and (seq through)
                       (believed-in st d true (into #{} (remove through) (jtms/supports tms d))
                                    spared)))))))))))

(defn- conflict-in-force?
  "Is the placed `(contradicts …)` at `c` a conflict the reader decides against its member
  `x`: placed for a nogood in a context the reader sees, IN and hidden by no except in
  force there, a conflict in the network under the reader's forced-monotonic reading
  (`decide/verdict` answers `:hard`, `forced-member-fn`), the verdict at the reader over
  its members naming `x` (`verdict-at`, whose classes the reader's excepts lower), and `c`
  IN at the reader through one of its `nogood` justifications, read as `in-force?` reads a
  defeat's.  A contradicts met again while it is being read
  closes a cycle (`in-force-once`)."
  [{:keys [tms recs up excepted?] :as st} c x]
  (in-force-once
   st [::conflict c x]
   (fn []
     (let [sx  (p/get-sentex recs c)
           ms  (into #{} (map sx/handle-id) (rest (:sentence sx)))
           njs (into #{} (map :id) (nogood-justifications tms c))]
       (boolean
        (and (contains? up (:context sx)) (jtms/in? tms c)
             (not (excepted? c))
             (seq njs)
             ;; a conflict in the network, under this reader's forced-monotonic reading: a
             ;; decided nogood's `defeat` governs its loser, and an except of it releases it
             (= :hard (decide/verdict #(or (jtms/defeat-class tms %) :default)
                                      (forced-member-fn st) (member-sentence st)
                                      ms))
             (= {:defeat x} (verdict-at st ms))
             (not (decide/exempt-at? (:kb st) ms up (unseen-fn st)))
             (believed-in st c true (into #{} (remove njs) (jtms/supports tms c)))))))))

(defn- conflicts-naming
  "The placed `(contradicts …)` handles that name `x` and are conflicts the reader decides
  against it (`conflict-in-force?`).  Read only while an except is in force at the reader:
  a conflict's members are `:monotonic` in the network, and only an except lowers one
  (docs/nmtms.md, \"A nogood placed as a conclusion\")."
  [{:keys [kb recs excepted? conflicts?] :as st} x]
  (when (and excepted? conflicts?)
    (into [] (filter (fn [c] (let [s (:sentence (p/get-sentex recs c))]
                               (and (seq? s) (= 'contradicts (first s))
                                    (conflict-in-force? st c x)))))
          (reads/as-stored-naming-handle (:index kb) x))))

(defn- own-loser
  "What a placed nogood's or a guard's justification `j` removes from belief: `[:defeat
  l]` for the target `l` of the `defeat` it concludes, or of the `defeat` stored in the same context
  under a justification with the same antecedents; `[:conflict c]` for a `(contradicts
  …)` `c` with no such `defeat`, whose member a reader whose excepts lower its class reads
  as defeated (`conflict-in-force?`); nil for another justification."
  [{:keys [tms recs idx]} j]
  (if (= guard-informant (:informant j))
    (some->> (defeat-target* (:sentence (p/get-sentex recs (:consequence j)))) (vector :defeat))
    (when (= nogood-informant (:informant j))
      (let [c (p/get-sentex recs (:consequence j))
            s (:sentence c)]
        (or (some->> (defeat-target* s) (vector :defeat))
            (let [antes (set (:antecedents j))]
              (some (fn [a]
                      (when (some (fn [dh]
                                    (some #(and (= nogood-informant (:informant %))
                                                (= antes (set (:antecedents %))))
                                          (keep #(jtms/justification tms %) (jtms/supports tms dh))))
                                  (reads/as-stored-naming idx sx/defeat-functor a #{(:context c)}))
                        [:defeat a]))
                    (:antecedents j)))
            (when (= 'contradicts (nm/functor s))
              [:conflict (:consequence j)]))))))

(defn- placed-belief-only
  "`belief-only-antecedent` with the exemption: a placed nogood's justification reads its
  own loser at its label when nothing but its own reading hides the loser at the reader,
  so the nogood's conclusions do not rest on the handle they hide.  A `defeat`'s target is
  exempt when a defeat or a conflict hides it (`by-defeat`) and nothing else does
  (`by-other`); a conflict's loser at the reader (`verdict-at` over its members) is exempt
  when conflicts alone hide it (`by-conflict`, `{handle #{contradicts}}`), each of which
  decides against it."
  [st by-defeat by-conflict by-other]
  (fn [j]
    (join-belief-only
     (belief-only-antecedent j)
     (when-not (copy-belief-only j)
       (when-let [[k x] (own-loser st j)]
         (case k
           :defeat   (when (and (or (contains? by-defeat x) (contains? by-conflict x))
                                (not (contains? by-other x)))
                       x)
           :conflict (let [m (kept (:memo st) [::conflict-loser x]
                                   #(:defeat (verdict-at st (into #{} (map sx/handle-id)
                                                                  (rest (:sentence (p/get-sentex (:recs st) x)))))))]
                       (when (and m (contains? by-conflict m) (not (contains? by-defeat m))
                                  (not (contains? by-other m)))
                         m))))))))

(defn- exempt-justifications
  "The `nogood` justifications of the placed `(contradicts …)` or `defeat` at `x` whose
  nogood the reader reads no conviction of (`decide/exempt-at?`): an inherited placement
  whose mark route a `siblingDisjointException` the reader sees exempts, whose two fillers
  the reader reads as one class, or whose binding the reader does not read as binding the
  functor.  A defeat several nogoods share loses only the justifications of the exempt
  ones (`member-sets`).

  Both read only `nogood` justifications, so a handle with none is answered off the
  network before its record is read: the read walk asks this of every handle of a
  support, and on a postgres store each record read is a round trip per handle per
  membership a mint reads."
  [{:keys [kb tms recs up] :as st} x]
  (when-let [js (seq (nogood-justifications tms x))]
    (let [s       (:sentence (p/get-sentex recs x))
          exempt? #(decide/exempt-at? kb % up (unseen-fn st))]
      (if (and (seq? s) (= 'contradicts (first s)))
        (when (exempt? (into #{} (map sx/handle-id) (rest s)))
          (into #{} (map :id) js))
        (when-let [l (defeat-target* s)]
          (into #{} (keep (fn [[j ms]] (when (exempt? ms) (:id j)))) (member-sets st x l)))))))

(defn guard-owners
  "The ids of the justifications among `js` the `guard` justification `g` belongs to: of
  those whose rule and antecedents `g`'s antecedents hold, whose subsumptions `g` carries
  (`chain/justify-placed!`) and whose bindings `g` carries (read off `recs`; a `g` with no
  bindings matches any), each that no other one of the same rule holds a proper superset
  of the antecedents of.  An edge reading's justification has no rule handle, and is held
  on its antecedents alone.  A guard justification rests on its firing's antecedents, so a
  second firing of the rule with equal bindings over a subset of them is not taken for its
  owner."
  [recs g js]
  (let [ga   (set (:antecedents g))
        gb   (:bindings (p/get-justification recs (:id g)))
        owner-key (get-in g [:reading :owner-key])
        held (into [] (comp (filter #(every? ga (cond-> (:antecedents %)
                                                  (not= edge-reading-informant (:informant %))
                                                  (conj (:informant %)))))
                            (filter #(= (:subsumptions g) (:subsumptions %)))
                            (filter #(or (empty? gb)
                                         (= gb (:bindings (p/get-justification recs (:id %))))))
                            (filter #(if owner-key
                                       (= owner-key (jtms/justification-key (:informant %) (:antecedents %)
                                                                            (:subsumptions %) (:reading %)))
                                       (not (seq (:reading %)))))
                            (map (fn [j] [j (set (:antecedents j))])))
                   js)
        within? (fn [[j a] [k b]] (and (= (:informant j) (:informant k))
                                       (< (count a) (count b)) (every? b a)))]
    (into #{} (keep (fn [ja] (when-not (some #(within? ja %) held) (:id (first ja))))) held)))

(defn- guard-justifications-of
  "The `guard` justifications of the defeat `d`."
  [tms d]
  (into [] (comp (keep #(jtms/justification tms %))
                 (filter #(= guard-informant (:informant %))))
        (jtms/supports tms d)))

(defn- pair-exempted?
  "Does the reader read no separation of a pair the guard justification `g` records
  (`:separated`): a `siblingDisjointException` it believes and sees removes each
  (`tax/believed-exemption`, docs/inherit.md)."
  [{:keys [kb up] :as st} g]
  (when-let [pairs (seq (get-in g [:reading :separated]))]
    (let [tax (reasoning/taxonomy kb)]
      (when (tax/sib-exceptions? tax)
        (let [spared? (tax/believed-exemption tax up (unseen-fn st))
              apart?  (fn [a b] ((tax/disjointness-test tax a up spared?) b))]
          (not-any? (fn [[a b]] (or (apart? a b) (apart? b a))) pairs))))))

(defn- guard-fired
  "`x` and the rule and antecedents of each justification among `js`, those of `x`, that the
  `guard` justification `g` belongs to (`guard-owners`)."
  [recs g x js]
  (let [owners (guard-owners recs g js)]
    (into #{x} (comp (filter #(contains? owners (:id %)))
                     (mapcat #(conj (:antecedents %) (:informant %))))
          js)))

(defn guard-blockers
  "The antecedents of the `guard` justification `g` that are its blockers: all but the
  target of its defeat and the rule and antecedents of a firing of the target it belongs to
  (`guard-fired`).  A reader that hides a firing's antecedent may reach its goal by a second
  route (`rerouted`), so only the blockers decide whether an except hides the guard."
  [kb g]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)
        x    (defeat-target* (:sentence (p/get-sentex recs (:consequence g))))]
    (if-not x
      (:antecedents g)
      (let [js (into [] (keep #(jtms/justification tms %)) (jtms/supports tms x))]
        (into [] (remove (guard-fired recs g x js)) (:antecedents g))))))

(defn- guard-seen-fn
  "`(fn [g])`: does the reader believe every blocker of the guard justification `g` of a
  defeat of `x`, and no pair `g` records exempt there (`pair-exempted?`)?  A
  blocker is an antecedent of `g` other than `x` and the rule and antecedents of a firing
  of `x` that `g` belongs to (`guard-owners`).  The firing's own antecedents are not read:
  where one is not believed the firing is void there, and dropping it moves nothing."
  [{:keys [tms recs] :as st} x]
  (let [js (delay (into [] (keep #(jtms/justification tms %)) (jtms/supports tms x)))]
    (fn [g]
      (let [fired  (guard-fired recs g x @js)
            labels (belief-only-antecedent g)
            fired (cond-> fired labels (into (if (set? labels) labels #{labels})))]
        (and (not-any? #(and (not (contains? fired %)) ((unseen-fn st) %)) (:antecedents g))
             (not (pair-exempted? st g)))))))

(defn- guard-in-force?
  "Is the guard defeat at `d`, naming `x`, in force at the reader: IN, no except in force
  hiding it, and one of its `guard` justifications seen there (`guard-seen-fn`).  The
  justifications are read inside the defeat's own read and kept in the read's memo for
  `guard-covered`, so a guard defeat whose blocker rests on a firing another guard
  defeat removes is met again as a cycle (`in-force-once`), not read without end."
  [{:keys [tms excepted? memo] :as st} d x]
  (in-force-once st [::guard d]
                 #(boolean (and (jtms/in? tms d)
                                (not (and excepted? (excepted? d)))
                                (seq (let [seen (filterv (guard-seen-fn st x)
                                                         (guard-justifications-of tms d))]
                                       (vswap! memo assoc [::guard-seen d] seen)
                                       seen))))))

(defn- guard-covered
  "The justifications of `x` a guard defeat in force at the reader covers: those a
  justification of that defeat belongs to (`guard-owners`), where the reader believes that
  justification's blockers (docs/naf.md, \"A guard below the
  placement places a defeat\")."
  [{:keys [tms idx up memo recs] :as st} x]
  (let [gjs (into [] (mapcat (fn [d] (when (guard-in-force? st d x)
                                       (get @memo [::guard-seen d]))))
                  (reads/as-stored-naming idx sx/defeat-functor x up))]
    (when (seq gjs)
      (let [js (into [] (keep #(jtms/justification tms %)) (jtms/supports tms x))]
        (into #{} (mapcat #(guard-owners recs % js)) gjs)))))

(defn- reader-invalid
  "`{jid reason}`: the justifications of `x` the reader reads invalid where the network
  does not.  `:guard` is one a guard defeat in force there covers (`guard-covered`).
  `:void` is a firing void under the reader's forced-monotonic reading (`forced-void`),
  read when that reading can void one.  `:exempt` is a `nogood` justification of a
  placement the reader exempts (`exempt-justifications`), read when a placement can be
  exempt there.  A justification two of them name takes the first in that order.  Each
  answer is kept in the read's memo (`kept`): every walk whose support holds `x` asks it,
  and each of the three reads every justification of `x`."
  [{:keys [exempting? forced memo] :as st} x]
  (kept memo [::invalid x]
        #(merge (when exempting? (zipmap (exempt-justifications st x) (repeat :exempt)))
                (when (:void? forced) (zipmap (forced-void st x) (repeat :void)))
                (zipmap (guard-covered st x) (repeat :guard)))))

(defn invalid-supports-at
  "The reader-specific invalid justification ids of supplied support handles, with
  their existing guard/void/exemption reasons. Unlike a whole-row belief read, this
  inspects each alternative even when another monotonic proof keeps its row IN.
  A producer doing a counterfactual support read must not force that whole row OUT."
  [kb handles context]
  (when-let [st (reader-state kb context)]
    (into {} (mapcat #(reader-invalid st %)) handles)))

(defn- support-read
  "What the walk reads over `h`'s support at the reader: `:in`, the handles of the support
  it believes, or ::all when it hides none of them; `:reasons`, `{x {jid reason}}` for each
  handle `x` of the support with a justification the reader reads invalid
  (`reader-invalid`); and with a set `:in`, `:valid?`, `(fn [j])` reading a justification
  of the support as the fixpoint read it (`jtms/region-valid-fn`).

  Each justification `reader-invalid` names is dropped, each of the justification ids
  `invalid` is dropped, and each target hidden at the reader in `h`'s support is forced
  OUT: a defeat in force naming it, a placed conflict the reader decides against it
  (`conflicts-naming`), and, with `with-excepts?`, an except in force naming it
  (`jtms/region-in` over the support).  A justification that rests on a forced witness
  edge reads it at its label where the reader reaches the path's ends another way
  (`rerouted`).  With no except stated in a context the reader sees, no defeat it sees
  reaching a permuting mark (`mark-hazard?`) and no denial a defeat can name at
  `:monotonic` (`yielding-reads?`), a `:monotonic` handle is taken at its label, and the
  support is not walked when nothing in it can be hidden there (`region-at`, docs/nmtms.md).
  With `with-excepts?` false a defeat is read as the belief walk reads it (`in-force?`
  given its target).  An except naming `spared` is not applied."
  [{:keys [tms excepted? up idx forced yielding?] :as st} h with-excepts? invalid spared]
  (budget/check-unit!)
  (if-let [region (region-at st h (if (or excepted? (:void? forced) yielding?)
                                    (constantly false)
                                    #(and (= :monotonic (jtms/defeat-class tms %))
                                          (not (mark-hazard? st)))))]
    (let [;; every defeat naming `x` is read, so the cycle a read meets is the same
          ;; whichever defeat the index lists first
          by-def  (into #{} (filter (fn [x] (reduce (fn [hit d] (or (in-force? st d (when-not with-excepts? x)) hit))
                                                    false
                                                    (reads/as-stored-naming idx sx/defeat-functor x up))))
                        region)
          by-conf (into {} (keep (fn [x] (when-let [cs (seq (conflicts-naming st x))] [x (set cs)])))
                        region)
          other   (if (and with-excepts? excepted?)
                    (into #{} (filter #(and (excepted? %) (not= spared %))) region)
                    #{})
          reasons (into {} (keep (fn [x] (when-let [r (not-empty (reader-invalid st x))] [x r])))
                        region)
          by-cov  (into #{} (keep (fn [[x r]] (when (some #{:guard} (vals r)) x))) reasons)
          invalid (into invalid (mapcat (comp keys val)) reasons)
          forced  (-> by-def (into (keys by-conf)) (into other))]
      (if (and (empty? forced) (empty? invalid))
        {:in ::all :reasons reasons}
        (let [belief (with-routes (placed-belief-only st (into by-def by-cov) by-conf other)
                       (when (seq forced) (rerouted st region forced with-excepts? h)))
              in     (jtms/region-in tms region region #{} forced belief invalid)
              valid? (delay (jtms/region-valid-fn tms region belief invalid))]
          {:in in :reasons reasons :valid? #(@valid? in %)})))
    {:in ::all}))

(defn- believed-in
  "Does the reader read the handle `h` as unwithdrawn (`with-excepts?` false), or believe it
  (true): `h` is among the support handles `support-read` reads as believed there."
  ([st h with-excepts?] (believed-in st h with-excepts? #{} nil))
  ([st h with-excepts? invalid] (believed-in st h with-excepts? invalid nil))
  ([st h with-excepts? invalid spared]
   (let [in (:in (support-read st h with-excepts? invalid spared))]
     (or (= ::all in) (contains? in h)))))

(defn- verdicts-of
  "`{jid reason}` for each justification of `h`, read off `r`, `support-read`'s answer
  for `h`: `:inert` where the network holds a mint void (`kv/mint-justification?`, read
  off `recs`), `:void` and `:blocked` where it holds any other justification void or
  blocked, the reader's own reason (`reader-invalid`), `:supports` where every handle it
  rests on is believed there, else `:antecedent-out`."
  [tms recs {:keys [in reasons valid?]} h]
  (let [own     (get reasons h)
        blocked (jtms/blocked tms)
        valid?  (or (when-not (= ::all in) valid?)
                    (let [v (jtms/region-valid-fn tms #{} belief-only-antecedent #{})] #(v #{} %)))]
    (into {}
          (keep (fn [jid]
                  (when-let [j (jtms/justification tms jid)]
                    [jid (cond (jtms/forced? tms :void jid) (if (kv/mint-justification? recs j) :inert :void)
                               (contains? blocked jid)      :blocked
                               (contains? own jid)          (get own jid)
                               (valid? j)                   :supports
                               :else                        :antecedent-out)])))
          (jtms/supports tms h))))

(defn verdict-reader
  "`(fn [h ctx])`: `{:unwithdrawn? b :verdicts {jid reason}}`, whether `ctx` leaves the
  handle `h` unwithdrawn (`withdrawn-fn`'s reading, which applies no except to `h`'s
  support) and the verdict `ctx` reads on each justification of `h`, one of:

    :supports        valid there: every handle it rests on is believed there
    :antecedent-out  a handle it rests on is not believed there
    :blocked         the network blocks it (`jtms/blocked`): a condition its rule
                     carries, or an `except` hiding an antecedent
    :inert           a mint held void while its type is not mintable (docs/argtypes.md)
    :void            the network, or `ctx`'s forced-monotonic reading, holds it void
    :guard           a guard defeat in force at `ctx` covers it (docs/naf.md)
    :exempt          a `nogood` justification of a placement `ctx` exempts

  `:unwithdrawn?` is true exactly when `h` is IN, no defeat or conflict in force at `ctx`
  names it (`defeats-of`), and it is a premise or a justification of it reads `:supports`.
  One walk (`support-read`) at `h`'s stage (`staged-read`) reads both.  One reader's answers
  share a reader state per context and stage, so a defeat cycle breaks alike in any order."
  [kb]
  (let [tms (reasoning/tms kb)
        sts (volatile! {})
        at  (fn [ctx]
              (let [k [ctx tax/*edge-stage*]]
                (if-let [e (find @sts k)]
                  (val e)
                  (let [st (reader-state kb ctx)] (vswap! sts assoc k st) st))))]
    (fn [h ctx]
      (staged-read kb h
                   (fn []
                     (let [st (at ctx)
                           r  (if st (support-read st h false #{} nil) {:in ::all})]
                       {:unwithdrawn? (boolean (and (jtms/in? tms h)
                                                    (or (= ::all (:in r)) (contains? (:in r) h))))
                        :verdicts     (verdicts-of tms (:records kb) r h)}))))))

(defn justification-verdicts
  "`{jid reason}`: the verdict `ctx` reads on each justification of `h`
  (`verdict-reader`)."
  [kb h ctx]
  (:verdicts ((verdict-reader kb) h ctx)))

(defn defeat-hidden-fn
  "A predicate `(fn [handle])` answering whether `ctx` reads `handle`, IN in the network, as
  removed by the placed defeats it sees, or **nil** when no defeat is stored.  With
  `with-excepts?` false this is withdrawal (`withdrawn-fn`).  With it true it is belief:
  the excepts in force at `ctx` are forced OUT beside the defeats, so a handle resting on
  an excepted handle and a defeated one is hidden.

  A defeat is in force at `ctx` while it is IN, stated in a context `ctx` sees, not hidden
  by an except in force, its nogood's verdict at `ctx` names its target
  (`decide/verdict`), and `ctx` believes it with its own target exempt.
  The predicate holds a memo for its own lifetime and nothing past it."
  [kb ctx with-excepts?]
  (when-let [st (reader-state kb ctx)]
    (fn [handle]
      (boolean (and (jtms/in? (:tms st) handle)
                    (not (believed-in st handle with-excepts?)))))))

(defn defeats-hiding
  "The defeats in force at `ctx` whose targets lie in `handle`'s support, and the placed
  conflicts `ctx` decides against a handle there (`conflicts-naming`), in content order:
  what `defeat-hidden-fn` forced OUT to read `handle` as not believed there.  The ancestor
  set follows `handle`'s stage (`staged-read`), as `withdrawn-fn` reads it."
  [kb handle ctx]
  (staged-read kb handle
               (fn []
                 (when-let [{:keys [tms recs up idx] :as st} (reader-state kb ctx)]
                   (by-content recs (into [] (comp (mapcat #(concat (filter (fn [d] (in-force? st d %))
                                                                            (reads/as-stored-naming idx sx/defeat-functor % up))
                                                                    (conflicts-naming st %)))
                                                   (distinct))
                                          (support tms handle no-stop)))))))

(defn defeats-of
  "The defeats naming `handle` that are in force at `ctx`, and the placed conflicts `ctx`
  decides against it (`conflicts-naming`), in content order.  The ancestor set follows the
  handle's stage (`staged-read`), so the forest names the defeats the belief read counted."
  [kb handle ctx]
  (staged-read kb handle
               (fn []
                 (when-let [{:keys [recs up idx] :as st} (reader-state kb ctx)]
                   (by-content recs (into (filterv #(in-force? st % handle)
                                                   (reads/as-stored-naming idx sx/defeat-functor handle up))
                                          (conflicts-naming st handle)))))))

(defn- forced-at
  "`forced-state` at `ctx` outside a read walk: over `read-up`'s ancestor set, as
  `reader-state` reads it, and with the excepts in force there."
  [kb ctx]
  (let [tax       (reasoning/taxonomy kb)
        excepted? (when-not (sx/variable? ctx) (except-hidden-fn kb ctx))]
    (forced-state kb tax (reasoning/tms kb)
                  (cond (sx/variable? ctx) #{}
                        excepted?          (read-up kb ctx)
                        :else              (tax/context-up-global tax ctx))
                  excepted?)))

(defn forced-hidden-own-fn
  "A predicate `(fn [h])` answering whether the forced-monotonic declarations alone hide
  the handle `h` at its own context: a handle with no premise mark every justification of
  which is a firing void there (`forced-void`);
  or nil when no declaration outside the baseline set is stored.  A justification the
  network holds void (`:void`) counts for neither side.  The answer reads the declarations
  and `h`'s justifications only, so the answer is the same before and after a write that moves no
  declaration and removes none of `h`'s justifications.  The reader state of each context
  is kept for the predicate's lifetime."
  [kb]
  (let [tax (reasoning/taxonomy kb)]
    (when (seq (decide/declared tax))
      (let [tms  (reasoning/tms kb)
            recs (:records kb)
            sts  (volatile! {})
            at   (fn [c] (or (get @sts c)
                             (let [st {:kb kb :recs recs :tax tax :tms tms :idx (:index kb) :forced (forced-at kb c)}]
                               (vswap! sts assoc c st)
                               st)))]
        (fn [h]
          (boolean
           (when-let [c (:context (p/get-sentex recs h))]
             (let [st (at c)]
               (and (not (jtms/premise? tms h))
                    (let [js (remove #(jtms/forced? tms :void %) (jtms/supports tms h))]
                      (and (seq js) (= (count js) (count (forced-void st h))))))))))))))

(defn verdict-at-reader
  "`decide/verdict` over the placed nogood `members` as `ctx` reads it (`verdict-at`): the
  network's classes, or those `ctx`'s excepts leave; the network's verdict when the walk
  reads nothing at `ctx` (`reader-state`), under `ctx`'s forced-monotonic reading
  (`forced-state`)."
  [kb members ctx]
  (if-let [st (reader-state kb ctx)]
    (verdict-at st members)
    (let [tms (reasoning/tms kb)]
      (decide/verdict #(or (jtms/defeat-class tms %) :default)
                      (forced-member-fn {:kb kb :recs (:records kb) :forced (forced-at kb ctx)})
                      (member-sentence {:recs (:records kb)})
                      members))))

(defn forced-reading
  "The forced-monotonic reading `(fn [kind pred])` of `ctx` (`forced-state`'s `:on?`)."
  [kb ctx]
  (:on? (forced-at kb ctx)))

(defn- defeat-nogoods
  "`(f [justification members contradicts])` over the placed nogoods whose `defeat` is
  the handle `d` (`member-sets`), distinct, in content order of their `(contradicts …)`,
  or nil."
  [kb d f]
  (let [recs (:records kb)]
    (when-let [l (defeat-target* (:sentence (p/get-sentex recs d)))]
      (into [] (comp (map f) (distinct))
            (member-sets {:kb kb :recs recs :tms (reasoning/tms kb)} d l)))))

(defn defeat-member-sets
  "The member sets of the placed nogoods whose `defeat` is the handle `d`, one per nogood
  in content order of their `(contradicts …)`, or nil."
  [kb d]
  (defeat-nogoods kb d second))

(defn defeat-placements
  "The `(contradicts …)` handles of the placed nogoods whose `defeat` is the handle `d`, in
  content order, or nil."
  [kb d]
  (defeat-nogoods kb d peek))

;; ---- the reads: belief at a reader -----------------------------------------------
;;
;; believed(C) = in − superseded − defeat-hidden(C) − except-hidden(C), over the records C
;; sees; withdrawal leaves the excepts out.  Each is a walk over the asked handle's support,
;; with no state kept between reads.  See docs/nmtms.md, "A nogood placed as a conclusion".

(defn- either-fn
  "A predicate true where `f` or `g` is, or the one of them that is not nil, or nil."
  [f g]
  (cond (and f g) (fn [h] (boolean (or (f h) (g h))))
        :else     (or f g)))

(def ^:dynamic *unscoped-own*
  "True while a read that names no reader is answered unscoped (`vantage/answers` with
  nothing to witness, or no reader to fan over): `hidden-fn` of a variable context then
  answers `own-hidden-fn`, so the read believes a handle as its own context does.  False
  for the engine's own unscoped joins, which read the network."
  false)

(defn withdrawn-fn
  "A predicate `(fn [handle])` answering whether the placed defeats `view-context` sees
  withdraw `handle`, IN in the network: `defeat-hidden-fn` with no except forced OUT in
  `handle`'s support, though a defeat's force still reads them.  Nil when the walk reads
  nothing (`walk-reads?`).  This is not belief (`belief-hidden-fn`): it is the reading of
  the settle's passes and the computed `genlCx` edges, which no except write moves.  A
  `genlCx` supporter handle reads its defeats over the unscoped ancestor set, as the
  belief read does; every other one over the scoped set (`staged`)."
  [kb view-context]
  (when (walk-reads? kb)
    (staged kb #(defeat-hidden-fn kb view-context false))))

(defn own-withdrawn-fn
  "`withdrawn-fn` of each handle at the context it is stored in, or nil when the walk
  reads nothing (`walk-reads?`).  The `staged` split of `withdrawn-fn` holds per asked
  handle."
  [kb]
  (when (walk-reads? kb)
    (let [recs (:records kb)]
      (fn [handle]
        (boolean
         (when-let [c (:context (p/get-sentex recs handle))]
           (when-let [hid (staged kb #(defeat-hidden-fn kb c false))]
             (hid handle))))))))

(defn unwithdrawn-own?
  "Is `handle` IN in the network and not withdrawn at the context it is stored in
  (`own-withdrawn-fn`)?"
  [kb handle]
  (boolean (and (jtms/in? (reasoning/tms kb) handle)
                (not (when-let [hid (own-withdrawn-fn kb)] (hid handle))))))

(defn- reader-hidden-at
  "`reader-hidden-fn` with `excepted?`, `except-hidden-fn` at `view-context`, read."
  [kb view-context excepted?]
  (either-fn excepted?
             (if (walk-reads? kb)
               (defeat-hidden-fn kb view-context true)
               (except-closure-hidden-fn kb view-context true))))

(defn- reader-hidden-fn
  "`hidden-fn` at the concrete `view-context` outside a placement and a route search: an
  except in force there, a defeat in force there, or resting only on a handle either
  removes, each read at the asked handle's stage (`staged`).  Nil when nothing there can
  hide a handle."
  [kb view-context]
  (let [excepted? (except-hidden-fn kb view-context)]
    (if (and excepted? (two-stage? kb))
      (staged kb #(reader-hidden-at kb view-context (except-hidden-fn kb view-context)))
      (reader-hidden-at kb view-context excepted?))))

(defn own-hidden-fn
  "A predicate `(fn [handle])` answering whether `handle`, IN in the network, is not
  believed at the context it is stored in (`reader-hidden-fn` there), or nil when no
  except is stored and the walk reads nothing (`walk-reads?`).  The belief filter of every
  read that names no reader (docs/nmtms.md, \"A read with no reader\").  The predicate holds
  one reading per context for its own lifetime."
  [kb]
  (when (or (walk-reads? kb) (reads/stores-any? (:index kb) sx/except-functor))
    (let [recs (:records kb)
          at   (volatile! {})]
      (fn [handle]
        (boolean
         (when-let [c (:context (p/get-sentex recs handle))]
           (when-let [hid (if-let [e (find @at c)]
                            (val e)
                            (let [f (reader-hidden-fn kb c)] (vswap! at assoc c f) f))]
             (hid handle))))))))

(defn believed-own?
  "Is `handle` believed at the context it is stored in: IN in the network and not hidden
  there (`own-hidden-fn`)?  The answer of every read that names no reader."
  [kb handle]
  (boolean (and (jtms/in? (reasoning/tms kb) handle)
                (not (when-let [hid (own-hidden-fn kb)] (hid handle))))))

(defn own-seq
  "`s`, realized under `*unscoped-own*` one element at a time: a read that names no
  context answers as each handle's own context believes it."
  [s]
  (lazy-seq
   (binding [*unscoped-own* true]
     (when-let [c (seq s)]
       (cons (first c) (own-seq (rest c)))))))

(defn belief-hidden-fn
  "A predicate `(fn [handle])` answering whether `view-context` does not believe `handle`,
  IN in the network: `reader-hidden-fn` hides it there, or `view-context` does not see the
  context it is stored in (`tax/sees?`).  A variable `view-context` reads each handle at
  its own context (`own-hidden-fn`).  Never nil."
  [kb view-context]
  (if (sx/variable? view-context)
    (or (own-hidden-fn kb) (constantly false))
    (let [hid  (reader-hidden-fn kb view-context)
          tax  (reasoning/taxonomy kb)
          recs (:records kb)]
      (fn [handle]
        (boolean (or (when-let [c (:context (p/get-sentex recs handle))]
                       (not (tax/sees? tax view-context c)))
                     (and hid (hid handle))))))))

(defn hidden-fn
  "A predicate `(fn [handle]) -> boolean` answering whether `handle` is hidden at
  `view-context`, or **nil** when nothing is hidden there.  Every belief-filtered read with a concrete
  context asks this.  An except in force naming `handle` hides it
  (`except-hidden-fn`); for a handle IN in the network, so does resting only on an
  excepted handle (`except-closure-hidden-fn`), or not being believed there by the placed
  defeats (`defeat-hidden-fn` with the excepts).  Nil is the O(1) presence check for the KB
  that excepts nothing and holds no placed nogood.  A variable context under
  `*unscoped-own*` answers `own-hidden-fn`.  Inside a second-route search for a withdrawn
  read (`tax/*search*` `:withdrawn`) this answers `withdrawn-fn`.  Under the network reading
  (`tax/*network-belief*`), the one a placement in `chain` reads, no defeat is read and
  the excepts alone hide."
  [kb view-context]
  (cond
    tax/*network-belief* (either-fn (except-hidden-fn kb view-context)
                                    (except-closure-hidden-fn kb view-context true))
    (and *unscoped-own* (sx/variable? view-context)) (own-hidden-fn kb)
    (= :withdrawn tax/*search*) (withdrawn-fn kb view-context)
    :else (reader-hidden-fn kb view-context)))

(defn excepted?
  "Is the sentex at `handle` hidden from `view-context` (`hidden-fn`)?  The one-shot form,
  for a caller with a single handle to ask about."
  [kb handle view-context]
  (boolean (when-let [hidden? (hidden-fn kb view-context)] (hidden? handle))))

(defn excepted-in-network?
  "Is `handle` hidden from `view-context` by the excepts alone
  (`except-closure-hidden-fn`)?  What a placement reads, a firing's and a nogood's: the
  stored `except`s and the network, and no `defeat`."
  [kb handle view-context]
  (boolean (when-let [hid (except-closure-hidden-fn kb view-context)] (hid handle))))

(defn without-excepted
  "Drop the `[handle …]` matches whose handle is hidden at `view-context` (`hidden-fn`),
  and answer the **identical seq** when it is empty or hides nothing, which is almost
  every read of almost every KB.  `hidden-fn` is read only for a non-empty answer, so a
  probe that matches nothing builds no reader state."
  [kb view-context matches]
  (if-let [hidden? (when (seq matches) (hidden-fn kb view-context))]
    (remove #(hidden? (first %)) matches)
    matches))

(caches/register-derived
 {:id :X5 :label "Except write counts" :kind :counter :keyed-by :global :reads [:T2]
  :holds-content? false
  :retired-by {:stored :G :removed :G :respelled :G :cleared :G}
  :computed :write :imaged? false :value (fn [kb] @(observe/except-writes (:clock kb)))
  :note "every value open over the KB's store shares these counts (`observe/store-counts`), and a fork reads its base's too.  `:frames` counts the rules and frame-functor facts entering or leaving the index, `:leaving` the facts leaving it, and `:fs` holds the functors of the last 256 facts stored.  No writer filters them by its forced-monotonic sets, since the values sharing them hold different ones.  `note-stored!` writes them at each choke point, and `note-rewritten` after a write that bypasses them.  `frame-inputs` and the held `yielding-reads?` compare them"})
