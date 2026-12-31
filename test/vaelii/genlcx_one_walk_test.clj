;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.genlcx-one-walk-test
  "One walk up from a context answers every moved `genlCx` edge out of the context after
  the first (`tax/start-exits`, `tax/reached-besides`), as a walk per edge does.

  `walk-besides` is the reference: it walks once for each skipped edge.  The named graphs
  hold one shape each, and the random graphs hold cycles, hidden edges and refused edges.
  The stores compare `tax/context-move` with and without a batch, under `except`s and
  denials.  Wrong readings of the labels are asserted to disagree on the random graphs."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.core :as v]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.special :as special]
            [vaelii.impl.taxonomy :as tax])
  (:import [java.util Random]))

(def ^:private M {:strength :monotonic})

;; ---- the reference -----------------------------------------------------

(defn- walk-besides
  "The contexts `c` reaches over the graph `fwd` with the edge `[c super]` skipped, less the
  edges `admit?` refuses, or `#{c}` when the walk comes back to `c`."
  [fwd c super admit?]
  (let [up (fn [n] (cond-> (into #{} (filter #(and (not= [c super] [n %]) (admit? n %))) (fwd n))
                     (not (#{'CxUniverse 'CxNothing} n)) (conj 'CxUniverse)))]
    (loop [acc #{c}, todo (vec (up c))]
      (if-let [n (peek todo)]
        (cond (= n c)  #{c}
              (acc n)  (recur acc (pop todo))
              :else    (recur (conj acc n) (into (pop todo) (up n))))
        acc))))

(defn- exits
  "`tax/start-exits` from `c` over the graph `fwd`, unscoped and with no edge refused."
  [fwd c]
  (#'tax/start-exits {:genlCx {:fwd fwd}} nil c (constantly true)))

(defn- besides
  "What the one walk from `c` answers for the skipped edge `[c super]`."
  [fwd c super]
  (#'tax/reached-besides (exits fwd c) c super))

(defn- agrees?
  "Does the one walk from `c` answer `want`, a map from skipped parent to the contexts
  left, and does the reference answer the same?"
  [fwd c want]
  (= want
     (into {} (map (fn [p] [p (besides fwd c p)])) (keys want))
     (into {} (map (fn [p] [p (walk-besides fwd c p (constantly true))])) (keys want))))

;; ---- the named graphs --------------------------------------------------

(deftest a-diamond-keeps-its-top-when-one-side-is-skipped
  (is (agrees? '{CxR #{CxA CxB} CxA #{CxD} CxB #{CxD}} 'CxR
               '{CxA #{CxR CxB CxD CxUniverse}
                 CxB #{CxR CxA CxD CxUniverse}})))

(deftest a-cycle-back-from-a-descendant-answers-the-start-alone
  ;; the route back starts through CxA, so skipping CxA's edge breaks the cycle
  (is (agrees? '{CxR #{CxA CxB} CxA #{CxC} CxC #{CxR}} 'CxR
               '{CxA #{CxR CxB CxUniverse}
                 CxB #{CxR}})))

(deftest a-parent-another-parent-reaches-survives-its-own-edge
  (is (agrees? '{CxR #{CxV CxW} CxV #{CxW} CxW #{CxV}} 'CxR
               '{CxV #{CxR CxV CxW CxUniverse}
                 CxW #{CxR CxV CxW CxUniverse}})))

(deftest a-cycle-through-the-start-by-two-parents-always-comes-back
  (is (agrees? '{CxR #{CxA CxB} CxA #{CxR} CxB #{CxR}} 'CxR
               '{CxA #{CxR} CxB #{CxR}}))
  (testing "an edge from the start to itself comes back unless it is the one skipped"
    (is (agrees? '{CxR #{CxR CxA}} 'CxR
                 '{CxR #{CxR CxA CxUniverse}
                   CxA #{CxR}}))))

(deftest a-parent-named-twice-is-one-edge
  ;; the forward map holds a set of parents, so two sentexes stating one edge are one
  ;; entry; an edge stated to CxUniverse is the one parallel of the implicit edge
  (is (agrees? '{CxR #{CxA CxUniverse}} 'CxR
               '{CxUniverse #{CxR CxA CxUniverse}
                 CxA        #{CxR CxUniverse}}))
  (is (= (besides '{CxR [CxA CxA CxB]} 'CxR 'CxA) (besides '{CxR #{CxA CxB}} 'CxR 'CxA)))
  (testing "an edge the graph does not hold removes nothing"
    (is (agrees? '{CxR #{CxA}} 'CxR '{CxZ #{CxR CxA CxUniverse}}))))

(deftest the-implicit-edge-is-never-the-one-skipped
  (is (agrees? '{CxR #{CxUniverse CxA} CxUniverse #{CxT}} 'CxR
               '{CxUniverse #{CxR CxA CxT CxUniverse}
                 CxA        #{CxR CxT CxUniverse}}))
  (testing "CxUniverse as the start has no implicit edge, and each context leads back"
    (is (agrees? '{CxUniverse #{CxA CxB}} 'CxUniverse
                 '{CxA #{CxUniverse} CxB #{CxUniverse}}))
    (is (agrees? '{CxUniverse #{CxA}} 'CxUniverse '{CxA #{CxUniverse}}))))

(deftest a-label-does-not-travel-back-through-the-start
  ;; CxB is reached by the skipped edge only: the route CxA, CxR, CxB takes that edge too
  (let [fwd '{CxR #{CxA CxB} CxA #{CxR}}]
    (is (= '{CxA #{CxA} CxB #{CxB}} (:only (exits fwd 'CxR))))
    (is (not (contains? (besides fwd 'CxR 'CxB) 'CxB)))
    (is (agrees? fwd 'CxR '{CxB #{CxR} CxA #{CxR CxB CxUniverse}}))))

(deftest a-second-route-that-misses-the-start-keeps-the-context
  ;; CxB has two labels beside a cycle through the start, so no skipped edge removes CxB
  ;; from the contexts reached.  The cycle still answers `#{CxR}`, as a walk per edge does.
  (let [fwd '{CxR #{CxA CxB} CxA #{CxR CxB}}
        {:keys [all only back]} (exits fwd 'CxR)]
    (is (= '#{CxR CxA CxB CxUniverse} all))
    (is (= '{CxA #{CxA}} only) "CxB is in no bucket")
    (is (= 'CxA back))
    (is (agrees? fwd 'CxR '{CxB #{CxR}})))
  (testing "with no route back to the start, the context stays in the answer"
    (is (agrees? '{CxR #{CxA CxB} CxA #{CxB}} 'CxR
                 '{CxB #{CxR CxA CxB CxUniverse}}))))

(deftest a-detour-runs-one-way
  (doseq [fwd '[{CxR #{CxA CxB} CxA #{CxR CxB}}
                {CxR #{CxA CxB} CxA #{CxB}}]]
    (is (agrees? fwd 'CxR '{CxA #{CxR CxB CxUniverse}}) (str fwd))))

(deftest a-second-label-reaches-the-contexts-above
  ;; CxB's parent CxC is labeled when CxB is first expanded.  Each naming of the four
  ;; contexts gives the sets another order, so CxB is expanded before CxA in some of them
  (let [pool   '[CxA CxB CxC CxD CxE CxF CxG]
        orders (for [r pool, a pool, b pool, c pool
                     :when (distinct? r a b c)
                     :let [apart  {r #{a b} b #{c}}
                           detour (assoc apart a #{b})]]
                 (do (is (agrees? apart r {b #{r a 'CxUniverse}}) (str apart))
                     (is (agrees? detour r {b #{r a b c 'CxUniverse}}) (str detour))
                     (= b (first (filter #{a b} (conj #{a b} 'CxUniverse))))))]
    (is (= #{true false} (set orders)) "both orders of the start's parents occur")))

;; ---- random graphs -----------------------------------------------------

(def ^:private graph-seed 20261230)

(defn- random-graph
  "A graph over up to eight contexts, CxUniverse and CxNothing among them, as
  `{:fwd :hidden :refused}`: the edges a scope hides and those the predicate refuses."
  [^Random rnd]
  (let [nodes '[CxUniverse CxA CxB CxC CxD CxE CxF CxNothing]
        k     (+ 3 (.nextInt rnd 6))
        pick  #(nodes (.nextInt rnd k))
        edges (into #{} (repeatedly (+ 2 (.nextInt rnd 14)) (fn [] [(pick) (pick)])))
        some-of (fn [] (if (.nextBoolean rnd)
                         #{}
                         (into #{} (filter (fn [_] (zero? (.nextInt rnd 5)))) (sort edges))))]
    {:fwd     (reduce (fn [m [a b]] (update m a (fnil conj #{}) b)) {} edges)
     :hidden  (some-of)
     :refused (some-of)}))

(defn- disagreements
  "The `[graph start parent]` of 3000 seeded graphs on which `read-exits`, given
  `start-exits`' answer, the start and the skipped parent, differs from the reference."
  [read-exits]
  (let [rnd (Random. graph-seed)]
    (vec (for [_ (range 3000)
               :let [{:keys [fwd hidden refused] :as g} (random-graph rnd)
                     edges (for [[a bs] fwd, b bs] [a b])
                     t     {:genlCx {:fwd fwd
                                     :edge-ctxs (into {} (map (fn [e] [e (if (hidden e) '#{CxFar} '#{CxNear})])) edges)}}]
               scope ['#{CxNear} nil]
               c     (keys fwd)
               :let [admit? (fn [a b] (not (or (refused [a b]) (and scope (hidden [a b])))))
                     walked (#'tax/start-exits t scope c (fn [a b] (not (refused [a b]))))]
               p     (conj (fwd c) 'CxZ)
               :when (not= (read-exits walked c p) (walk-besides fwd c p admit?))]
           [g c p]))))

(deftest random-graphs-answer-as-a-walk-per-edge
  (is (= [] (take 3 (disagreements @#'tax/reached-besides))) (str "seed " graph-seed))
  (testing "a reading that ignores the route back to the start disagrees"
    (is (seq (disagreements (fn [walked c p] (#'tax/reached-besides (dissoc walked :back) c p))))))
  (testing "a reading that drops the skipped parent alone, or keeps every context, disagrees"
    (is (seq (disagreements (fn [walked c p] (#'tax/reached-besides (assoc walked :only {p #{p}}) c p)))))
    (is (seq (disagreements (fn [walked c p] (#'tax/reached-besides (assoc walked :only {}) c p)))))))

;; ---- stores ------------------------------------------------------------

(defonce ^:private space-counter (atom 0))

(defn- with-store
  "`f` over a fresh memory KB on a space of its own."
  [f]
  (let [space [::one-walk (swap! space-counter inc)]
        kb    (v/open-kb {:backend :memory :space space :recover? false})]
    (try (f kb)
         (finally (try (v/close! kb)
                       (finally (mem/drop-record-space! space) (mem/drop-index-space! space)))))))

(defn- link! [kb [a b]] (v/assert kb (list 'genlCx a b) 'CxUniverse M))

(defn- counted-walks
  "`(f)` and how many walks from a moved edge's lower end it took, `[answer walks]`: walks
  shared by a batch and walks for one skipped edge together."
  [f]
  (let [n     (atom 0)
        count-of (fn [g] (fn [& args] (swap! n inc) (apply g args)))]
    (with-redefs-fn {#'tax/start-exits (count-of @#'tax/start-exits)
                     #'tax/up-besides  (count-of @#'tax/up-besides)}
      #(let [x (f)] [x @n]))))

(defn- move
  "The contexts the move of `edge` shows or hides, `off` its batch or a set of edges."
  [kb edge off]
  (select-keys (#'special/context-move* kb (#'special/move-except-contexts kb) (first edge) (second edge) off nil)
               [:raw :moved :shown :hidden :readers]))

(defn- moves-alike
  "Asserts that the moves of `edges` read with one batch are those read with none.  Each
  edge is read twice, since the first edge out of a start takes no labeled walk."
  [kb edges label]
  (let [batch (tax/move-batch kb edges :test)]
    (doseq [e (concat edges edges)]
      (is (= (move kb e (set edges)) (move kb e batch)) (str label " " e)))))

(deftest a-link-that-settles-between-two-walks-is-seen
  (with-store
    (fn [kb]
      (let [edges '[[CxR CxA] [CxR CxB]]]
        (run! #(link! kb %) edges)
        (let [batch (tax/move-batch kb edges :test)]
          (is (= '[#{CxA} #{CxB} #{CxB}]
                 (mapv #(:raw (move kb % batch)) '[[CxR CxA] [CxR CxB] [CxR CxB]])))
          (let [h (link! kb '[CxA CxB])]
            (is (= [#{} #{}] (repeatedly 2 #(:raw (move kb '[CxR CxB] batch)))) "CxA leads to CxB now")
            (v/retract! kb h)
            (is (= '[#{CxB} #{CxB}] (repeatedly 2 #(:raw (move kb '[CxR CxB] batch)))))))))))

(deftest a-denial-is-seen-before-the-clock-moves
  ;; the batch reads a clock of its own that no write moves, so only the check for a genlCx
  ;; body stored in both polarities can retire the held walk
  (with-store
    (fn [kb]
      (let [edges '[[CxR CxA] [CxR CxB]]]
        (run! #(link! kb %) (conj edges '[CxA CxB]))
        (let [batch (assoc (tax/move-batch kb edges :test) :clock (observe/new-clock))
              raw   #(:raw (move kb '[CxR CxB] batch))]
          (is (= [#{} #{} #{}] (repeatedly 3 raw)))
          (let [h (v/assert kb '(not (genlCx CxA CxB)) 'CxElsewhere)]
            (is (= '#{CxB} (raw) (:raw (move kb '[CxR CxB] (set edges)))))
            (v/retract! kb h)
            (is (= #{} (raw)))))))))

(deftest a-held-walk-serves-one-graph-generation-and-clock
  (with-store
    (fn [kb]
      (let [fwd   '{CxR #{CxA CxB}}
            t     {:genlCx {:fwd fwd :gen 1}}
            batch (tax/move-batch kb '[[CxR CxA] [CxR CxB]] :test)
            ok?   (:usable? batch)
            walks (fn [t batch edge usable?]
                    (second (counted-walks #(#'tax/batch-besides t batch nil edge usable?))))]
        (is (= [1 1 0 0] (mapv #(walks t batch % ok?) '[[CxR CxA] [CxR CxB] [CxR CxA] [CxR CxB]]))
            "the first edge walks, the second labels a walk, and the rest read the labels")
        (testing "another start walks, and both starts stay held"
          (is (= [1 1 0 0] (mapv #(walks t batch % ok?) '[[CxA CxD] [CxA CxE] [CxA CxD] [CxR CxB]]))))
        (testing "a different predicate, another batch and no batch walk"
          (is (= 1 (walks t batch '[CxR CxA] (fn [_ _] true))))
          (is (= 1 (walks t (tax/move-batch kb [] :test) '[CxR CxA] ok?)))
          (is (= 1 (walks t nil '[CxR CxA] ok?))))
        (testing "a new clock value, generation or forward map walks again"
          (observe/note-change (:clock kb))
          (is (= [1 1 0] (mapv #(walks t batch % ok?) '[[CxR CxA] [CxR CxB] [CxR CxA]])))
          (is (= 1 (walks (assoc-in t [:genlCx :gen] 2) batch '[CxR CxA] ok?)))
          (is (= 1 (walks (assoc-in t [:genlCx :fwd] (assoc fwd 'CxA '#{CxB})) batch '[CxR CxA] ok?))))
        (testing "past the limit the latest start alone is held"
          (with-redefs-fn {#'tax/move-ancestor-limit 1}
            #(is (= [1 1 0 1 1 0 1] (mapv (fn [e] (walks t batch e ok?))
                                          '[[CxR CxA] [CxR CxB] [CxR CxA]
                                            [CxA CxD] [CxA CxE] [CxA CxD] [CxR CxA]])))))))))

;; `held-weight` is `[starts terms]` for what the batch holds: a start asked once weighs one
;; term, and a labeled start weighs the contexts it reaches
(defn- held-weight [batch]
  (let [[held weight] @(peek @(:exits batch))]
    [(set (map second (keys held))) weight]))

(deftest starts-asked-once-are-bounded-with-the-walks
  (with-store
    (fn [kb]
      (let [t     {:genlCx {:fwd '{CxR #{CxA CxB} CxS #{CxA} CxT #{CxA}} :gen 1}}
            ask!  (fn [batch edge] (#'tax/batch-besides t batch nil edge (:usable? batch)))
            held  (fn [limit edges]
                    (with-redefs-fn {#'tax/move-ancestor-limit limit}
                      #(let [batch (tax/move-batch kb edges :test)]
                         (run! (partial ask! batch) edges)
                         (held-weight batch))))]
        (is (= '[#{CxS} 1] (held 1 '[[CxR CxA] [CxS CxA]])))
        (is (= '[#{CxT} 1] (held 1 '[[CxR CxA] [CxS CxA] [CxT CxA]]))
            "past the limit the latest start alone is held")
        (is (= '[#{CxR CxS CxT} 3] (held 3 '[[CxR CxA] [CxS CxA] [CxT CxA]])))
        (testing "a start whose marker was replaced walks for one edge again"
          (let [batch (tax/move-batch kb [] :test)
                kinds (atom [])
                noted (fn [kind g] (fn [& args] (swap! kinds conj kind) (apply g args)))]
            (with-redefs-fn {#'tax/move-ancestor-limit 1
                             #'tax/start-exits (noted :labels @#'tax/start-exits)
                             #'tax/up-besides  (noted :one-edge @#'tax/up-besides)}
              #(run! (partial ask! batch) '[[CxR CxA] [CxS CxA] [CxR CxB]]))
            (is (= [:one-edge :one-edge :one-edge] @kinds))))
        (testing "a labeled walk takes the place of its start's marker"
          ;; CxR reaches CxR, CxA, CxB and CxUniverse
          (is (= '[#{CxR} 4] (held 9 '[[CxR CxA] [CxR CxB]])))
          (is (= '[#{CxR CxS} 5] (held 5 '[[CxS CxA] [CxR CxA] [CxR CxB]]))))))))

(deftest each-hidden-edge-moves-alike-with-and-without-a-batch
  (let [edges '[[CxR CxA] [CxR CxB] [CxA CxD] [CxB CxD] [CxD CxE] [CxLow CxR]]]
    (doseq [target edges
            how    [:except-at-start :except-below :denial :retract]]
      (with-store
        (fn [kb]
          (let [hs (into {} (map (fn [e] [e (link! kb e)])) edges)]
            (moves-alike kb edges [target :none])
            (case how
              :except-at-start (v/assert kb (list 'except (v/sentex-handle (hs target))) 'CxR M)
              :except-below    (v/assert kb (list 'except (v/sentex-handle (hs target))) 'CxLow M)
              :denial          (v/assert kb (list 'not (cons 'genlCx target)) 'CxElsewhere)
              :retract         (v/retract! kb (hs target)))
            (moves-alike kb edges [target how])))))))

(deftest a-scoped-walk-reads-the-readers-own-edges
  ;; CxLow does not see (genlCx CxA CxD), so CxR's edge to CxB is CxLow's only route to CxD
  ;; and CxR keeps a second one
  (with-store
    (fn [kb]
      (let [edges '[[CxR CxA] [CxR CxB]]
            _     (run! #(link! kb %) (into '[[CxLow CxR] [CxB CxD]] edges))
            h     (link! kb '[CxA CxD])
            batch (do (v/assert kb (list 'except (v/sentex-handle h)) 'CxLow M)
                      (tax/move-batch kb edges :test))
            m     (last (repeatedly 3 #(move kb '[CxR CxB] batch)))]
        (is (= '#{CxB} (:raw m)))
        (is (= '#{CxB CxD} (:moved m)))
        (is (= 2 (count (:readers m))))))))

(deftest random-excepted-stores-move-alike
  (doseq [seed (range 40)]
    (with-store
      (fn [kb]
        (let [rnd   (Random. seed)
              nodes '[CxA CxB CxC CxD CxE CxF CxG]
              edges (vec (sort (into #{} (repeatedly 12 (fn [] (let [i (.nextInt rnd 6)]
                                                                 [(nodes i) (nodes (+ i 1 (.nextInt rnd (- 6 i))))]))))))
              hs    (mapv #(link! kb %) edges)]
          (dotimes [_ (.nextInt rnd 4)]
            (v/assert kb (list 'except (v/sentex-handle (hs (.nextInt rnd (count hs)))))
                      (nodes (.nextInt rnd 7)) M))
          (when (zero? (.nextInt rnd 4))
            (v/assert kb (list 'not (cons 'genlCx (edges (.nextInt rnd (count edges))))) 'CxElsewhere))
          (moves-alike kb edges (str "seed " seed)))))))

(deftest a-new-slice-walks-alike-however-many-edges-it-has
  ;; each earlier slice sees the one before it, and the new slice names every one of them.
  ;; The new slice is its own only reader.  With an `except` of an edge above, the move
  ;; reads that reader twice, unscoped (`:raw`) and in its own scope, so two scopes.
  ;; Each scope takes the first edge's walk and one labeled walk
  (let [slice  #(symbol (str "CxSlice" %))
        walked (fn [n excepted?]
                 (with-store
                   (fn [kb]
                     (let [h (link! kb '[CxBase CxSide])]
                       (dotimes [i n] (link! kb [(slice i) (if (zero? i) 'CxBase (slice (dec i)))]))
                       (when excepted? (v/assert kb (list 'except (v/sentex-handle h)) (slice 0) M))
                       (second (counted-walks
                                (fn []
                                  (v/edit! kb {:add (mapv (fn [i] [(list 'genlCx 'CxNew (slice i)) 'CxUniverse M])
                                                          (range n))}))))))))]
    (doseq [[excepted? most] [[false 2] [true 4]]
            :let [counts (mapv #(walked % excepted?) [3 12 30])]]
      (is (apply = counts) (str "excepted " excepted? ": " counts))
      (is (= most (first counts))))))
