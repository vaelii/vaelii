;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.slice-steps-test
  "The context reads answer alike whether the containment of two literal times is a stored
  `genlCx` edge or is read from the index of literal times.  Two copies of one taxonomy are
  compared: one reads the index, and the other holds an edge in place of each step the
  index answers and no order."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.context-nat :as cn]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- iso [y m d h] (format "%04d-%02d-%02dT%02d:00:00" y m d h))

(defn- random-time [^java.util.Random r]
  (let [n #(+ (long %1) (.nextInt r (int (- (long %2) (long %1)))))
        y (n 1999 2002) m (n 1 4) d (n 1 4) h (n 0 4)
        i (list 'InstantFn y m d h 0 0)]
    (case (int (n 0 7))
      0 (list 'YearFn y)
      1 (list 'MonthFn y m)
      2 (list 'DayFn y m d)
      3 i
      4 (list 'IntervalAfterFn i)
      5 (list 'IntervalBeforeFn i)
      (list 'DatetimeRangeFn (iso y m d h) (iso (+ y (n 1 3)) (n 1 5) (n 1 5) h)))))

(defn- steps
  "The pairs of slices the index of `tax` puts one inside the other."
  [tax]
  (for [a (tax/slices tax), b (tax/slices-around tax a)] [a b]))

(defn- stored-only
  "A copy of `tax` that orders no slice from the index, and holds a `genlCx` edge for each
  step the index answered, supported by the map that names its lower end."
  [tax]
  (let [copy (tax/detached-copy tax)]
    (doseq [[a b] (vec (steps tax))]
      (tax/add-genlCx copy a b (first (first (tax/step-supporters tax a b))) 'CxUniverse))
    (doto copy (swap! #(-> % (assoc :slice-orders {}) (update-in [:genlCx :gen] inc))))))

(defn- reads
  "Every answer compared, by name: whole-set reads, reads of each of `cs`, of each pair of
  `ps` and of each move of `es`."
  [t cs ps es]
  (let [per  (fn [f] (into {} (map (juxt identity #(f t %))) cs))
        pair (fn [f] (into {} (map (fn [[a b :as p]] [p (f t a b)])) ps))
        pass (tax/pass-reach t es)]
    {:contexts     (tax/contexts t)
     :up           (per tax/context-up)
     :up-global    (per tax/context-up-global)
     :down         (per tax/context-down)
     :down-global  (per tax/context-down-global)
     :parents      (per tax/context-parents-global)
     :children     (per tax/context-children-global)
     :min-parents  (per tax/min-context-parents)
     :max-children (per tax/max-context-children)
     :specificity  (per tax/context-specificity)
     :seen-below   (per tax/context-seen)
     :sees         (pair tax/sees?)
     :sees-global  (pair tax/genlCx?-global)
     :reaches      (pair tax/genlCx-stored?-global)
     :meets        (pair #(tax/maximal-common-descendant-contexts %1 [%2 %3]))
     :common       (pair #(tax/common-descendants %1 [%2 %3]))
     :seen-with    (per #(tax/contexts-seen-with-global %1 %2 cs))
     :meet-closure (tax/meet-closure t (take 7 cs))
     :down-union   (tax/context-down-union t (take 3 cs))
     :below-root   (tax/context-down-union t ['CxUniverse])
     :moves        (into {} (for [[a b :as e] es
                                  :let [m (tax/context-move t a b nil (constantly true))]]
                              [e (-> (select-keys m [:raw :moved :shown :up])
                                     (assoc :under @(:under m) :seen @(:seen m) :below @(:below m)
                                            :gained-below @(:gained-below m) :gains @(:gains m)
                                            :displaced @(:displaced m)))]))
     :pass         (into {} (for [e es] [e [((:under-of pass) e) ((:seen-of pass) e) ((:below-of pass) e)]]))}))

(defn- differing [a b]
  (into {} (for [[k va] a
                 :let [vb (get b k)]
                 :when (not= va vb)]
             [k (if (map? va)
                  (take 2 (for [[x y] va :when (not= y (get vb x))] [x :stored y :index (get vb x)]))
                  [:stored va :index vb])])))

(defn- unsupported
  "The pairs of `ps` where `t`'s witness for the reach is not what `sees?` calls for: one
  exactly where the reader sees the context, of stored facts alone, each naming a slice,
  ordering slices or stating a `genlCx` edge.  Asked with and without a class read, and
  through `reach-supports`."
  [kb t ps]
  (let [heads '#{natFormula contextArgSubrelation genlCx}
        fact? (fn [[h c]] (and (integer? h) (contains? heads (first (:sentence (v/sentex kb h))))
                               (= c (:context (v/sentex kb h)))))
        cls   (constantly :monotonic)]
    (into []
          (for [[a b] ps
                :when (not= b 'CxUniverse)
                :let  [sees? (tax/sees? t a b)
                       paths [(tax/reach-support t :genlCx a b a)
                              (tax/reach-support t :genlCx a b a cls)]
                       every-path (tax/reach-supports t :genlCx a b a cls)]
                :when (not (and (every? #(= sees? (some? %)) paths)
                                (= sees? (boolean (seq every-path)))
                                (every? #(every? fact? %) (concat paths every-path))))]
            [a b sees? paths]))))

(tu/deftest-kb the-reads-agree-with-and-without-the-stored-containments
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  ;; few stated edges leave slices no edge touches, and an `except` has each reader walk
  ;; the edges it sees
  (doseq [[seed tries except?] (for [seed (range 8)] [seed (if (even? seed) 14 5) (< 3 seed)])]
    (tu/with-terms [Rain CxTmpA CxTmpB CxTmpC CxTmpD CxTmpE CxTmpF]
      (let [cxfn   (symbol (str (gensym "CxTmpStep") "Fn"))
            _      (doseq [s [(list 'result cxfn 'context)
                              (list 'contextArgSubrelation cxfn 2 'subintervalOf)
                              (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
                     (v/assert kb s 'CxUniverse))
            r      (java.util.Random. (long seed))
            pick   (fn [xs] (nth xs (.nextInt r (count xs))))
            times  (distinct (repeatedly 14 #(random-time r)))
            slices (mapv #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %)))) times)
            plain  [CxTmpA CxTmpB CxTmpC CxTmpD CxTmpE CxTmpF]
            all    (into slices plain)
            ;; stated edges into, out of and between the slices; one that closes a cycle is refused
            stated (into #{} (keep (fn [_]
                                     (let [a (pick all) b (pick all)]
                                       (when (and (not= a b)
                                                  (try (v/assert kb (list 'genlCx a b) 'CxUniverse)
                                                       (catch clojure.lang.ExceptionInfo _ nil)))
                                         [a b]))))
                         (range tries))
            hidden (when except?
                     (let [[a b] (first stated)
                           h (v/handle-of kb (list 'genlCx a b) 'CxUniverse)]
                       (v/assert kb (list 'except (list 'sentexHandle h)) (pick slices))))
            t      (reasoning/taxonomy kb)
            n      (count (steps t))
            cs     (conj all 'CxUniverse 'CxMonad)
            ps     (for [x cs, y cs :when (not= x y)] [x y])
            es     (vec (take 6 stated))
            before (reads (stored-only t) cs ps es)
            b      (tax/detached-copy t)]
        (testing (str "seed " seed)
          (is (< 10 n) "the index answers for enough steps to mean something")
          (is (< 1 (count stated)) "some edges are stated")
          (is (= except? (some? hidden) (boolean (@#'tax/relation-filter-active? @t :genlCx))))
          (is (= {} (differing before (reads b cs ps es))))
          (is (= [] (take 3 (unsupported kb b ps))) "every step has stored facts to rest on"))
        (when hidden (v/retract! kb hidden))))))

(tu/deftest-kb a-declaration-that-is-overruled-or-excepted-orders-no-slice
  ;; A placed defeat takes the order from the index.  An `except` leaves it there, for the
  ;; readers it does not reach.
  (tu/with-terms [CxTmpOrderedFn CxTmpReader]
    (let [t      (reasoning/taxonomy kb)
          s      (list 'contextArgSubrelation CxTmpOrderedFn 2 'subintervalOf)
          orders #(get-in @t [:slice-orders CxTmpOrderedFn])
          no     (v/assert kb (list 'not s) 'CxUniverse {:strength :monotonic})
          h      (v/assert kb s 'CxUniverse)
          slice  #(:context (v/sentex kb (v/assert kb '(weather Rain) (list CxTmpOrderedFn 'CxMonad %))))
          [a b]  (map slice '[(MonthFn 2000 5) (YearFn 2000)])]
      (is (= [false nil] [(v/believed? kb h) (orders)]) "overruled as it is stored")
      (v/retract! kb no)
      (is (= [true #{[2 'subintervalOf]}] [(v/believed? kb h) (orders)]) "in force once nothing overrules it")
      (let [ex (v/assert kb (list 'except (list 'sentexHandle h)) 'CxUniverse)]
        (is (= [false #{[2 'subintervalOf]}] [(v/sees? kb a b) (orders)]) "excepted")
        (v/retract! kb ex)
        (is (= [true #{[2 'subintervalOf]}] [(v/sees? kb a b) (orders)]) "and back"))
      (v/assert kb (list 'genlCx CxTmpReader a) 'CxUniverse)
      (let [ex (v/assert kb (list 'except (list 'sentexHandle h)) CxTmpReader)]
        (is (= [false true] [(v/sees? kb CxTmpReader b) (v/sees? kb a b)])
            "the reader that sees the except loses the step, and the one that does not keeps it")
        (v/retract! kb ex)
        (is (v/sees? kb CxTmpReader b))))))

(tu/deftest-kb a-loop-that-an-order-closes-turns-its-containments-off
  ;; `outer -> bridge -> inner` is stated while nothing orders the two slices; then an order
  ;; arrives, or one that was overruled comes back (Syne, Ari).  A stated edge straight from
  ;; outer to inner is the shortest such loop.
  (doseq [how [:declared-last :released], direct? [false true]]
    (tu/with-terms [Rain CxTmpBridge]
      (let [cxfn  (symbol (str (gensym "CxTmpLoop") "Fn"))
            _     (doseq [s ['(unreifiable_function YearFn) '(unreifiable_function MonthFn)
                             (list 'result cxfn 'context)]]
                    (v/assert kb s 'CxUniverse))
            order (list 'contextArgSubrelation cxfn 2 'subintervalOf)
            no    (when (= how :released) (v/assert kb (list 'not order) 'CxUniverse {:strength :monotonic}))
            _     (when no (v/assert kb order 'CxUniverse))
            slice #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %))))
            outer (slice '(YearFn 2000))
            mid   (slice '(DatetimeRangeFn "2000-02-01T00:00:00" "2000-08-01T00:00:00"))
            inner (slice '(MonthFn 2000 5))
            low   (slice '(DatetimeRangeFn "2000-05-02T00:00:00" "2000-05-09T00:00:00"))
            path  (if direct? [[outer inner]] [[outer CxTmpBridge] [CxTmpBridge inner]])
            hs    (mapv (fn [[a b]] (v/assert kb (list 'genlCx a b) 'CxUniverse)) path)
            _     (if no (v/retract! kb no) (v/assert kb order 'CxUniverse))
            tax   (reasoning/taxonomy kb)
            state (fn [] [(tax/sees? tax outer inner) (tax/sees? tax inner outer)
                          (tax/sees? tax inner mid) (tax/sees? tax mid outer)])]
        (testing [how :direct direct?]
          (is (= [true false false false] (state)) "the stated path stands and every containment in the loop is off")
          (is (every? (tax/context-up-global tax low) [inner mid outer])
              "a slice inside the loop's own steps over the ones that are off")
          (v/retract! kb (first hs))
          (is (= [false true true true] (state)) "with the path broken they are back on"))))))

(tu/deftest-kb slices-at-equal-bounds-are-one-context-and-no-loop
  ;; Two slices at one extent, ordered both ways by monotonic facts, are merged, so no pair
  ;; is left to see each other.  A stated edge from either name holds for both, and the
  ;; edge that would lead back is refused (Janus).
  (tu/with-terms [Rain CxTmpThird]
    (let [cxfn  (symbol (str (gensym "CxTmpEqual") "Fn"))
          _     (doseq [s ['(unreifiable_function YearFn) (list 'result cxfn 'context)
                           (list 'contextArgSubrelation cxfn 2 'subintervalOf)]]
                  (v/assert kb s 'CxUniverse))
          slice #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %))))
          a     (slice '(YearFn 2000))
          b     (slice '(DatetimeRangeFn "2000-01-01T00:00:00" "2000-12-31T23:59:59"))
          home  #(or (kb/context-home kb %) %)]
      (is (= (home a) (home b)) "the two names are one context")
      (v/assert kb (list 'genlCx b CxTmpThird) 'CxUniverse)
      (is (v/sees? kb (home a) CxTmpThird))
      (is (= {} (:slice-loops @(reasoning/taxonomy kb))))
      (is (= ::refused (try (v/assert kb (list 'genlCx CxTmpThird (home a)) 'CxUniverse)
                            (catch clojure.lang.ExceptionInfo _ ::refused)))
          "the edge that would close a loop through it is refused")
      (is (v/sees? kb (home a) CxTmpThird)))))

(defn- random-slices!
  "Store a fact in each of 12 slices of a fresh function at random times of `r`, both orders
  declared, and a stated `subtimeOf` between two of them.  Returns `[function slices]`."
  [kb rain ^java.util.Random r]
  (let [cxfn  (symbol (str (gensym "CxTmpPair") "Fn"))
        times (vec (distinct (repeatedly 12 #(random-time r))))
        pick  #(nth times (.nextInt r (count times)))]
    (doseq [s [(list 'result cxfn 'context) (list 'contextArgSubrelation cxfn 2 'subintervalOf)
               (list 'contextArgSubrelation cxfn 2 'subtimeOf) (list 'subtimeOf (pick) (pick))]]
      (v/assert kb s 'CxUniverse))
    [cxfn (mapv #(:context (v/sentex kb (v/assert kb (list 'weather rain) (list cxfn 'CxMonad %)))) times)]))

(tu/deftest-kb the-bounds-settle-a-pair-as-its-routes-do
  (tu/with-terms [Rain]
    (let [told (for [seed (range 6)
                     :let [[cxfn _] (random-slices! kb Rain (java.util.Random. (long seed)))
                           decls    (#'cn/declarations-by-position kb cxfn)
                           settled  (#'cn/pair-settler kb decls)
                           nats     (doall (#'cn/context-nats-of kb cxfn))]
                     a nats, b nats :when (not= a b)
                     :let [routes (#'cn/pair-routes kb decls (second a) (second b))
                           want   (cond (empty? routes) :none
                                        (#'cn/indexed-pair? kb (first a) (first b) routes) :indexed)]]
                 [(settled a b) want (second a) (second b)])
          told (doall told)]
      (is (= [] (take 3 (filter (fn [[got want]] (and got (not= got want))) told))))
      (is (every? #(< 20 (long %)) (map (frequencies (map first told)) [:indexed :none])) "it settles both kinds"))))

(tu/deftest-kb a-new-slice-gives-its-readers-what-the-whole-walk-says
  (tu/with-terms [Rain]
    (let [rows (for [seed (range 12)
                     :let [[_ ks] (random-slices! kb Rain (java.util.Random. (long seed)))]
                     k     (distinct ks)
                     :let [copy   (tax/detached-copy (reasoning/taxonomy kb))
                           e      (first (get-in @copy [:slices k]))
                           h      (first (first (tax/step-supporters copy k k)))]
                     :when e
                     :let [_      (tax/take-slice-moves! copy)
                           _      (tax/del-extent! copy k e h)
                           _      (tax/take-slice-moves! copy)
                           _      (tax/add-extent copy k e h 'CxUniverse)
                           steps  (tax/take-slice-moves! copy)
                           batch  (tax/move-batch kb (:edges steps) :test steps)
                           t      @copy]
                     [a b :as edge] (:edges steps)
                     :let [under (set (tax/context-down-global copy a))
                           up    (conj (set (tax/context-up-global copy b)) b)
                           quick (#'tax/arrival-gains t under up edge batch)
                           whole (#'tax/walked-gains t under up edge batch (:usable? batch))]
                     :when quick]
                 [(= (:groups quick) (:groups whole)) (= (:seen quick) (:seen whole))
                  (every? (:displaced quick) (:displaced whole)) edge (count (:displaced whole))])
          rows (doall rows)]
      (is (= [] (take 3 (remove #(= [true true true] (take 3 %)) rows))))
      (is (< 100 (count rows)) "enough moves take the short way to mean something")
      (is (some #(pos? (long (peek %))) rows) "and some displace a placement"))))

(defn- work-of-the-last-of
  "The routes built and the contexts walked by the write that adds the last of `n` nested
  slices, the widest last when `inward?` is false."
  [kb rain n inward?]
  (let [cxfn  (symbol (str (gensym "CxTmpCost") "Fn"))
        put!  (fn [i] (v/assert kb (list 'weather rain)
                                (list cxfn 'CxMonad (list 'IntervalAfterFn (list 'InstantFn (+ 2000 (if inward? i (- n i))) 1 1 0 0 0)))))
        work  (atom {:routes 0 :walked 0})
        count! (fn [k v size] (let [f @v] [v (fn [& xs] (let [r (apply f xs)] (swap! work update k + (size r)) r))]))]
    (doseq [s [(list 'result cxfn 'context) (list 'contextArgSubrelation cxfn 2 'subintervalOf)]]
      (v/assert kb s 'CxUniverse))
    (run! put! (range (dec n)))
    (with-redefs-fn (into {} [(count! :routes #'cn/pair-routes (constantly 1)) (count! :walked #'graph/reach-all count)
                              (count! :walked #'tax/neighbours count)])
      #(put! (dec n)))
    @work))

(tu/deftest-kb a-slice-costs-in-proportion-to-the-slices-it-nests-with
  (doseq [inward? [true false]]
    (tu/with-terms [Rain]
      (let [small (work-of-the-last-of kb Rain 30 inward?)
            large (work-of-the-last-of kb Rain 60 inward?)]
        (testing (str "narrowest last: " inward? " " small " " large)
          (is (= [0 0] (map :routes [small large])) "the bounds settle every pair")
          (is (<= 30 (:walked large) (* 5/2 (long (:walked small)))) "twice the slices, about twice the walking"))))))
