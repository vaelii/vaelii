;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.time-extents
  "A persistent index of literal times by their bounds: which held times contain a given
  one, and which lie in it, each found without visiting the rest.  A literal time carries
  its bounds in its own term (`bounds`); a named interval, whose bounds are facts, is not
  held, so no answer names one.  The tree and its walks: docs/taxonomy.md, \"The index of
  literal times\"."
  (:require [vaelii.impl.datetime :as dt]))

(def ^:private unbounded-start [Long/MIN_VALUE 0 0 0 0 0 0 0])
(def ^:private unbounded-end   [Long/MAX_VALUE 0 0 0 0 0 0 0])

(defn- edge
  "The seven-field moment `m` as a bound: `after` is 1 for the end of the moment itself,
  which lies past `m` and before every later moment, and 0 otherwise."
  [m after]
  (conj (vec m) after))

(defn bounds
  "`[frame start end]` of the literal time `t`, or nil when `t` is not one.  `frame` is
  `:local` for a time in no zone and `:utc` for an absolute one, which have no order
  between them.  A bound is comparable with every other of its frame."
  [t]
  (or (when-let [m (dt/instant-fields t)] [:local (edge m 0) (edge m 1)])
      (when-let [[s e] (dt/extent t)] [:local (edge s 0) (edge e 0)])
      (when-let [[s e] (dt/utc-extent t)] [:utc (edge s 0) (edge e 0)])
      (when (and (sequential? t) (= 2 (count t)))
        (when-let [[bounded _] (get dt/open-functions (first t))]
          (when-let [m (dt/instant-fields (second t))]
            (if (= :start bounded)
              [:local (edge m 0) unbounded-end]
              [:local unbounded-start (edge m 0)]))))))

(defn open-start? "Has the time of `bounds` `b` no start?" [b] (= unbounded-start (nth b 1)))
(defn open-end?   "Has the time of `bounds` `b` no end?" [b] (= unbounded-end (nth b 2)))
(defn open?       "Is either side of the time of `bounds` `b` unbounded?" [b] (or (open-start? b) (open-end? b)))

(def ^:dynamic *visits*
  "nil, or a volatile count of the nodes the walks of `containing` and `contained` enter."
  nil)

(defn- at-most? [a b] (<= (compare a b) 0))

(defn- height [t] (long (:height t 0)))

(defn- node
  "Node `n` over the trees `left` and `right`, whose heights differ by at most two."
  [{:keys [end] :as n} left right]
  (let [ends (fn [k] (keep k [left right]))]
    (assoc n :left left :right right
           :height   (inc (max (height left) (height right)))
           :least    (reduce (fn [a b] (if (at-most? a b) a b)) end (ends :least))
           :greatest (reduce (fn [a b] (if (at-most? a b) b a)) end (ends :greatest)))))

(defn- balanced
  "`node`, turned so the heights of its branches differ by at most one."
  [n left right]
  (let [tilt (- (height left) (height right))]
    (cond
      (< 1 tilt)
      (let [{l :left r :right} left]
        (if (<= (height r) (height l))
          (node left l (node n r right))
          (node r (node left l (:left r)) (node n (:right r) right))))

      (< tilt -1)
      (let [{l :left r :right} right]
        (if (<= (height l) (height r))
          (node right (node n left l) r)
          (node l (node n left (:left l)) (node right (:right l) r))))

      :else (node n left right))))

(defn- order
  "By start, and of two at one start the longer first, so a node comes after every node
  that contains it."
  [a b]
  (compare [(:start a) (:end b)] [(:start b) (:end a)]))

(defn- without-first
  "`[first rest]`: the first node of tree `t` and the tree of the others."
  [t]
  (if (nil? (:left t))
    [t (:right t)]
    (let [[f l] (without-first (:left t))] [f (balanced t l (:right t))])))

(defn- without-root [t]
  (cond (nil? (:left t))  (:right t)
        (nil? (:right t)) (:left t)
        :else             (let [[f r] (without-first (:right t))] (balanced f (:left t) r))))

(defn- alter-at
  "Tree `t` with the members at the bounds of `n` changed by `f`, a node with none left
  taken out."
  [t n f]
  (if (nil? t)
    (let [ks (f #{})] (when (seq ks) (node (assoc n :members ks) nil nil)))
    (let [c (order n t)]
      (cond
        (zero? c) (let [ks (f (:members t))]
                    (if (seq ks) (assoc t :members ks) (without-root t)))
        (neg? c)  (balanced t (alter-at (:left t) n f) (:right t))
        :else     (balanced t (:left t) (alter-at (:right t) n f))))))

(defn- change [index t f]
  (if-let [[frame start end] (bounds t)]
    (let [tree (alter-at (get index frame) {:start start :end end} f)]
      (if tree (assoc index frame tree) (dissoc index frame)))
    index))

(defn add
  "`index` (nil when empty) with `k` held at the literal time `t`; `index` for any other
  time."
  [index k t]
  (change index t #(conj % k)))

(defn remove-at
  "`index` without `k` at the literal time `t`."
  [index k t]
  (change index t #(disj % k)))

(defn- walk
  "Every member of tree `t` whose node `hit?` accepts, entering a branch that `enter?`
  accepts, the left one and the right one each only when its test on the parent holds."
  [t enter? left? right? hit?]
  (loop [acc (transient []) todo (list t)]
    (if-let [[n & more] (seq todo)]
      (if (and n (enter? n))
        (do (when *visits* (vswap! *visits* inc))
            (recur (if (hit? n) (reduce conj! acc (:members n)) acc)
                   (cond-> more
                     (right? n) (conj (:right n))
                     (left? n)  (conj (:left n)))))
        (recur acc more))
      (persistent! acc))))

(defn containing
  "The members of `index` whose time contains the literal time `t`, those at the bounds of
  `t` among them; nil when `t` is not literal."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (walk (get index frame)
          #(at-most? end (:greatest %))
          (constantly true)
          #(at-most? (:start %) start)
          #(and (at-most? (:start %) start) (at-most? end (:end %))))))

(defn contained
  "The members of `index` whose time lies in the literal time `t`, those at the bounds of
  `t` among them; nil when `t` is not literal."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (walk (get index frame)
          #(at-most? (:least %) end)
          #(at-most? start (:start %))
          (constantly true)
          #(and (at-most? start (:start %)) (at-most? (:end %) end)))))

(defn same
  "The members of `index` at the bounds of the literal time `t`."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (loop [n (get index frame)]
      (when n
        (let [c (order {:start start :end end} n)]
          (cond (zero? c) (:members n) (neg? c) (recur (:left n)) :else (recur (:right n))))))))

(defn in?
  "Does the literal time `a` lie in the literal time `b`, or at its bounds?"
  [a b]
  (let [[fa sa ea] (bounds a) [fb sb eb] (bounds b)]
    (and (some? fa) (= fa fb) (at-most? sb sa) (at-most? ea eb))))

(defn nearest-around
  "The members of `index` whose time contains the literal time `t`, at other bounds, with no
  other such time inside theirs.  One walk from the latest start back, leaving out every
  branch with no end between that of `t` and the earliest found.  With `closed?`, a time
  with an unbounded side is passed over and covers nothing."
  [index t closed?]
  (when-let [[frame start end] (bounds t)]
    (let [out  (volatile! (transient []))
          best (volatile! (if closed? unbounded-end nil))
          go   (fn go [n]
                 (when (and n (at-most? end (:greatest n))
                            (or (nil? @best) (neg? (compare (:least n) @best))))
                   (when *visits* (vswap! *visits* inc))
                   (when (at-most? (:start n) start) (go (:right n)))
                   (when (and (at-most? (:start n) start) (at-most? end (:end n))
                              (or (nil? @best) (neg? (compare (:end n) @best)))
                              (not (and closed? (= unbounded-start (:start n))))
                              (not (and (= start (:start n)) (= end (:end n)))))
                     (vreset! best (:end n))
                     (vswap! out #(reduce conj! % (:members n))))
                   (when-not (and closed? (= unbounded-start (:start n))) (go (:left n)))))]
      (go (get index frame))
      (persistent! @out))))

(defn nearest-within
  "`nearest-around` the other way: the members whose time lies in `t`, at other bounds, with
  no other such time around theirs."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (let [out  (volatile! (transient []))
          best (volatile! nil)
          go   (fn go [n]
                 (when (and n (at-most? (:least n) end)
                            (or (nil? @best) (pos? (compare (:greatest n) @best))))
                   (when *visits* (vswap! *visits* inc))
                   (when (at-most? start (:start n)) (go (:left n)))
                   (when (and (at-most? start (:start n)) (at-most? (:end n) end)
                              (or (nil? @best) (pos? (compare (:end n) @best)))
                              (not (and (= start (:start n)) (= end (:end n)))))
                     (vreset! best (:end n))
                     (vswap! out #(reduce conj! % (:members n))))
                   (go (:right n))))]
      (go (get index frame))
      (persistent! @out))))
