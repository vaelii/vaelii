;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.existence
  "The existence checks: the existence-bounded classification of a predicate, a value's
  existence factors, the time meet, and the read filter that hides a stored positive
  membership where the reader's time misses the value's existence.  The read filter stores
  nothing, relabels nothing and places no defeat.  See docs/time.md."
  (:require [vaelii.impl.datetime :as dt]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.point-order :as po]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

;; ---- the existence-bounded classification --------------------------------

(defn stores-below?
  "Does the store hold a positive fact whose functor is `f` or a predicate below it?  One
  count read per predicate, up to the first that holds one.  The read is unscoped: a
  presence check answers for every context, and the derivation behind it reads scoped."
  [kb f]
  (let [idx (:index kb)]
    (boolean (some #(reads/stores-any? idx %) (tax/specs-global (reasoning/taxonomy kb) f)))))

(defn existence-marks-stored?
  "Can a predicate be non-eternal: does the store hold a membership in
  `time_invariant_relation` or a type below it, an `existenceBoundedInArg`, or a
  `time_varying_relation`?  Given `arity`, the first two read the mark a relation of that
  many arguments uses; `time_varying_relation` applies to any arity.  One count read per
  predicate of the mark and the types below it, stopping at the first that holds one: one
  count on the shipped KB, three on a KB whose taxonomy names only the three marks."
  ([kb] (or (stores-below? kb 'time_invariant_relation)
            (stores-below? kb 'existenceBoundedInArg)
            (stores-below? kb 'time_varying_relation)))
  ([kb arity]
   (or (stores-below? kb (if (= 1 arity) 'time_invariant_relation 'existenceBoundedInArg))
       (stores-below? kb 'time_varying_relation))))

(defn existence-checked?
  "Can the existence checks apply to `sentence` in `context`: is it a positive literal
  stated outside CxUniverse, and does the store hold the mark its arity reads
  (`existence-marks-stored?`)?  The presence check in front of the existence defeat and
  the time-slice inference; a KB storing no mark reads a few counts and stops there."
  [kb sentence context]
  (boolean (and (seq? sentence) (symbol? (first sentence)) (not (sx/negation? sentence))
                (not (tax/root-context? context))
                (existence-marks-stored? kb (count (nm/args sentence))))))

(defn existence-bounded-positions
  "The argument positions of `pred` whose argument's existence bounds a tuple of it, read
  from `context`.  A unary predicate answers `#{1}` when it is `time_invariant_relation`
  (directly or through `genl`), is not `eternal_predicate`, and is disjoint from
  `sempiternal`.  Its bound is the member's `timeOf`.  Any other relation answers the
  positions `(existenceBoundedInArg pred n)` declares.  Empty when neither holds, and for
  a predicate that is not a symbol.  Every mark is read through the contexts `context`
  sees, so a mark stated in a context it does not see bounds none of its tuples.
  `cached?` false fills no literal-cache entry, for a caller reading inside a write."
  ([kb pred context] (existence-bounded-positions kb pred context true))
  ([kb pred context cached?]
   (when (symbol? pred)
     (if (seq (doall (res/matches-visible kb (list 'unary_predicate pred) context cached?)))
       (if (and (seq (doall (res/matches-visible kb (list 'time_invariant_relation pred) context cached?)))
                (not (seq (doall (res/matches-visible kb (list 'eternal_predicate pred) context cached?))))
                (tax/disjoint? (reasoning/taxonomy kb) pred 'sempiternal context))
         #{1}
         #{})
       (into #{}
             (keep (fn [[_ b]] (let [n (get b '?n)] (when (integer? n) n))))
             (res/matches-visible kb (list 'existenceBoundedInArg pred '?n) context cached?))))))

;; ---- a value's existence factors -----------------------------------------

(defn existence-bound-facts
  "`[handle kind term]` of each believed fact bounding the existence of `value` visible
  from `context`: `:start` for a `startDate` (a `birthDate` through its `genl` edge), `:end`
  for an `endDate`, and `:time` for a `timeOf`, `term` ground.  Only a premise states a
  `timeOf`: the rule that a time is its own time concludes one for a value that is itself
  a time, and that conclusion bounds no existence.  `cached?` false fills no literal-cache
  entry.  The read existence check (`existence-visible?`) and `checks/existence-violation`
  both read this."
  ([kb value context] (existence-bound-facts kb value context true))
  ([kb value context cached?]
   (let [tms  (reasoning/tms kb)
         read (fn [pred kind premise?]
                (for [[h b] (res/matches-visible kb (list pred value '?t) context cached?)
                      :let  [t (get b '?t)]
                      :when (and (sx/ground-term? t) (or (not premise?) (jtms/premise? tms h)))]
                  [h kind t]))]
     (vec (concat (read 'startDate :start false) (read 'endDate :end false)
                  (read 'timeOf :time true))))))

(defn existence-factors
  "The times bounding `k`'s existence read from `context` (`existence-bound-facts`), in
  content order: each stated `timeOf`, an `(IntervalAfterFn (StartFn s))` from each start
  and an `(IntervalBeforeFn (EndFn e))` to each end.  A start bounds at its term's start
  and an end at its term's end.  The read existence check (`existence-visible?`) and
  `checks/existence-violation` both read this."
  [kb k context]
  (->> (existence-bound-facts kb k context)
       (map (fn [[_ kind t]]
              (case kind
                :start (list 'IntervalAfterFn (list 'StartFn t))
                :end   (list 'IntervalBeforeFn (list 'EndFn t))
                :time  t)))
       (remove #{'Forever})
       distinct
       (nm/sort-by-content-key identity)))

;; ---- the time meet -------------------------------------------------------

(defn- part-terms
  "The stated parts of the time `t` visible from `context`, as ground terms other than
  `t` itself, in content order.  A piece of an intermittent time is stated with `partOf`
  or its sub-relation `subtimeOf`.  Only a premise is a piece: a `partOf` the relation's
  transitivity or a rule derives is a part of a piece, not the piece."
  [kb t context]
  (let [tms (reasoning/tms kb)]
    (->> (res/matches-visible kb (list 'partOf '?p t) context)
         (filter (fn [[h _]] (jtms/premise? tms h)))
         (keep #(get (nth % 1) '?p))
         (filter sx/ground-term?)
         (remove #{t})
         distinct
         (nm/sort-by-content-key identity))))

(defn- intermittent-time?
  "Is `t` believed an `intermittent_time` visible from `context`?"
  [kb t context]
  (and (symbol? t)
       (pos? (reads/stored-count-with-functor (:index kb) 'intermittent_time))
       (seq (res/matches-visible kb (list 'intermittent_time t) context))))

(defn- at-or-before?
  "Does the point order show the node `p` before `q` (`strict?`) or at or before it
  (`po/path`), reading the facts `context` sees?"
  [kb strict? p q context]
  (binding [po/*context* context]
    (some? (po/path kb strict? p q))))

(defn- time-within?
  "Do the start and end points of the time `a` lie inside a reading of the time `b`
  under `subintervalOf`?  Reads the bounds `context` sees."
  [kb a b context]
  (boolean
   (some (fn [[as ae]]
           (some (fn [[bs be]]
                   (and (not= as ae) (not= bs be)
                        (at-or-before? kb false bs as context)
                        (at-or-before? kb false ae be context)))
                 (po/readings b)))
         (po/readings a))))

(defn- time-before?
  "Does every moment of a reading of the time `a` lie before a reading of the time `b`
  starts?  An extent ends at or before the start, a moment strictly before it.  Reads the
  bounds `context` sees."
  [kb a b context]
  (boolean
   (some (fn [[as ae]]
           (some (fn [[bs _]] (at-or-before? kb (= as ae) ae bs context)) (po/readings b)))
         (po/readings a))))

(defn- intersect-times
  "The meet of the times `a` and `b` read from `context`.  It is the narrower when one
  lies within the other, nil when the calendar or the point order shows that they share
  no time, else `(TimeIntersectionFn a b)` in content order.  The narrower term is a
  piece the producer orders against the slices; a meet of two overlapping pieces is not."
  [kb a b context]
  (cond
    (= 'Forever a) b
    (= 'Forever b) a
    (= a b) a
    (or (dt/disjoint? a b) (time-before? kb a b context) (time-before? kb b a context)) nil
    :else
    (let [ab (time-within? kb a b context)
          ba (time-within? kb b a context)]
      (cond
        (and ab ba) (first (nm/sort-by-content-key identity [a b]))
        ab a
        ba b
        :else (apply list 'TimeIntersectionFn (nm/sort-by-content-key identity [a b]))))))

(defn meet-pieces
  "The unbroken pieces of the meet of the times `factors`, read from `context`: the
  pairwise meet of the factors' pieces (`intersect-times`), with no piece where two share
  no time.  A `TimeIntersectionFn` factor gives the meet of its arguments' pieces.  An
  `intermittent_time` gives its stated parts (`part-terms`), each decomposed in turn, or
  itself when it states none.  Any other time is one piece.  `[Forever]` for no factor.
  No piece means the factors share no moment.  The result placement, `existence-visible?`
  and `checks/existence-violation` read this."
  [kb factors context]
  (letfn [(pieces [t]
            (cond
              (and (seq? t) (= 'TimeIntersectionFn (first t))) (meet (rest t))
              (intermittent-time? kb t context)
              (if-let [parts (seq (part-terms kb t context))]
                (vec (distinct (mapcat pieces parts)))
                [t])
              :else [t]))
          (meet [ts]
            (reduce (fn [acc t]
                      (vec (distinct (for [a acc, b (pieces t)
                                           :let  [m (intersect-times kb a b context)]
                                           :when m]
                                       m))))
                    ['Forever] ts))]
    (po/with-memo (meet factors))))

;; ---- the read check ------------------------------------------------------

(defn existence-visible?
  "Do the reader's `times` overlap the existence factors of `value` visible from `reader`?
  A read of a positive membership `(T value)` at `reader` is answered only where this
  holds.  `times` is `provers/cx-time-of`'s answer for the reader, or `res/read-times` for
  a read copy.  No visible bound is no restriction (`Forever`).  Overlap is a non-empty
  `meet-pieces` of the reader's times and the factors, the meet the placement reads.  The
  four-argument arity takes the factors `existence-factors` answered.  Each arity binds the
  existence filter off so its own reads do not re-enter it."
  ([kb value reader times]
   (binding [res/*existence-filter* false]
     (existence-visible? kb value reader times (existence-factors kb value reader))))
  ([kb value reader times factors]
   (binding [res/*existence-filter* false]
     (if-not (sx/ground-term? value)
       true
       (or (empty? factors)
           (boolean (seq (meet-pieces kb (concat times factors) reader))))))))

(defn read-filter
  "A filter for `res/matches-visible`'s existence check, attached to a read copy by
  `res/with-existence-filter`.  The returned fn takes `[kb view-context]` and answers a
  predicate over matches.  The classification, the reader's times, each value's factors
  and its visibility are cached per view context for the read.  A match whose predicate
  has no existence-bounded position pays the positive-fact test and one cached positions
  lookup; a bounded value pays one `meet-pieces` per distinct value per read, 70
  `:predicate-extent` reads on the shipped KB.  Each check binds the filter off so its
  own reads do not re-enter it."
  []
  (let [reader-times (volatile! {})
        positions    (volatile! {})
        factors      (volatile! {})
        visible      (volatile! {})]
    (fn [kb view-context]
      (let [times-of (fn []
                       (if-some [ts (get @reader-times view-context)]
                         ts
                         (let [ts (res/read-times kb view-context view-context)]
                           (vswap! reader-times assoc view-context ts)
                           ts)))
            pos-of   (fn [pred]
                       (if-some [ps (get @positions [view-context pred])]
                         ps
                         (let [ps (existence-bounded-positions kb pred view-context)]
                           (vswap! positions assoc [view-context pred] ps)
                           ps)))
            fac-of   (fn [value]
                       (if-some [fs (get @factors [view-context value])]
                         fs
                         (let [fs (existence-factors kb value view-context)]
                           (vswap! factors assoc [view-context value] fs)
                           fs)))
            vis-of   (fn [value]
                       (if-some [b (get @visible [view-context value])]
                         b
                         (let [b (existence-visible? kb value view-context
                                                     (times-of) (fac-of value))]
                           (vswap! visible assoc [view-context value] b)
                           b)))]
        (fn [[_ _ stored]]
          (binding [res/*existence-filter* false]
            (if-not (sx/positive-fact? stored)
              true
              (let [s    (:sentence stored)
                    pred (when (seq? s) (first s))
                    ps   (if (symbol? pred) (pos-of pred) #{})]
                (if (empty? ps)
                  true
                  (let [args (rest s)]
                    (every? (fn [n]
                              (let [v (nth args (dec n) nil)]
                                (or (nil? v)
                                    (sx/variable? v)
                                    (vis-of v))))
                            (sort ps))))))))))))
