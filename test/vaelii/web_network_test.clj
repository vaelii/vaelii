;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.web-network-test
  "The /signs page — its sign network — exercised as a pure request -> response with no
  live server.

  What the page is for is what these check: that the drawing and the table say what the
  reading leaves each quantity, which the stored facts alone do not."
  (:require [clojure.string :as str]
            [clojure.test :refer [is use-fixtures]]
            [vaelii.browser.svg :as svg]
            [vaelii.browser.web :as web]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(defn- GET
  ([kb uri] (GET kb uri nil))
  ([kb uri qs]
   ((web/app kb) (cond-> {:request-method :get :uri uri}
                   qs (assoc :query-string qs)))))

(defn- story
  "Assert `facts` monotonic in the fresh context `ctx` under CxWell, and answer `ctx`."
  [kb ctx facts]
  (v/assert kb (list 'genlCx ctx 'CxWell) 'CxUniverse {:strength :monotonic})
  (doseq [f facts] (v/assert kb f ctx {:strength :monotonic}))
  ctx)

;; ---- the sign network ------------------------------------------------------

(defn- svg-of
  "The concept graph's `<svg>` element of the page's body."
  [r]
  (re-find #"(?s)<svg[^>]*class=\"kb-graph\".*?</svg>" (:body r)))

(defn- signs-drawn
  "The /signs page over `ctx`, and the scenes `svg/scene` drew answering it."
  [kb ctx]
  (let [seen (atom [])
        orig svg/scene
        r    (with-redefs [svg/scene (fn [s] (swap! seen conj s) (orig s))]
               (GET kb "/signs" (str "ctx=" (java.net.URLEncoder/encode (pr-str ctx) "UTF-8"))))]
    [r @seen]))

(defn- bath
  "docs/sign.md's bath: a stated tap and drain, their sum, the sum as the level's rate, and
  the tap the larger."
  [tap drain net level]
  [(list 'signOf tap 'SignPositive) (list 'signOf drain 'SignNegative)
   (list 'qualitativeSum tap drain net) (list 'derivativeOf net level)
   (list 'greaterInMagnitudeThan tap drain)])

(defn- node-lines
  "Each node of `scene` by term, as its label's lines after the first and its class."
  [scene]
  (into {} (for [n (:nodes scene)] [(:term n) [(vec (rest (:lines n))) (:class n)]])))

(tu/deftest-kb the-sign-page-draws-each-quantity-with-what-the-reading-leaves-it
  (tu/with-terms [Tap Drain NetFlow Level CxTub]
    (story kb CxTub (bath Tap Drain NetFlow Level))
    (is (not (v/ask? kb (list 'signOf NetFlow 'SignPositive) CxTub))
        "the :sign reasoner is not registered, and the page reads the reading anyway")
    (let [[r [scene]] (signs-drawn kb CxTub)
          sum         (list 'qualitativeSum Tap Drain NetFlow)]
      (is (= 200 (:status r)))
      (is (str/starts-with? (:aria-label scene) "sign network over "))
      (is (= {Tap     [["sign + (stated)"] "g-stated"] Drain [["sign − (stated)"] "g-stated"]
              NetFlow [["sign +"] "g-derived"]         Level [["trend +"] "g-derived"]
              sum     [[] "g-rule"]}
             (node-lines scene)))
      (is (= #{[Tap sum nil] [Drain sum nil] [sum NetFlow nil] [NetFlow Level "derivativeOf"]
               [Tap Drain "greaterInMagnitudeThan"]}
             (set (map (juxt :from :to :label) (:edges scene)))))
      (is (= [] (svg/faults scene)))
      (is (empty? (:frames scene)) "a consistent reading has no frame")
      (is (< (str/index-of (:body r) "kb-graph-fig") (str/index-of (:body r) "stats-table"))
          "the table of quantities follows the drawing"))))

(tu/deftest-kb an-inconsistent-reading-is-framed-and-dashes-each-quantity-it-emptied
  (tu/with-terms [Tap Drain NetFlow Level CxTubClash]
    (story kb CxTubClash (conj (bath Tap Drain NetFlow Level) (list 'signOf NetFlow 'SignNegative)))
    (let [[r [scene]] (signs-drawn kb CxTubClash)
          lines       (node-lines scene)]
      (is (= [["sign ∅ (stated −)"] "g-stated g-unsat"] (lines NetFlow)))
      (is (= [["trend ∅"] "g-derived g-unsat"] (lines Level)))
      (is (= [["sign + (stated)"] "g-stated"] (lines Tap)) "a quantity the clash leaves keeps its set")
      (is (re-find #"inconsistent" (:body r)))
      (is (= [["inconsistent: no sign goal is answered in this context"
               "dashed: a quantity whose possible signs the reading emptied"]]
             (map :lines (:frames scene))))
      (is (re-find #"inconsistent: no sign goal" (svg-of r)) "the SVG cut from the page carries it")
      (is (= [] (svg/faults scene))))))

(tu/deftest-kb the-sign-drawing-is-the-same-bytes-whatever-the-assertion-order
  (tu/with-terms [Tap Drain NetFlow Level CxTubOne CxTubTwo]
    (let [facts (bath Tap Drain NetFlow Level)
          fig   (fn [ctx] (some-> (:body (first (signs-drawn kb ctx)))
                                  (->> (re-find #"(?s)<figure class=\"kb-graph-fig\">.*?</figure>"))
                                  (str/replace (str ctx) "CX")
                                  ;; an operator links to its stored sentex, whose handle is
                                  ;; the record's identity and not its content
                                  (str/replace #"/sentex/\d+" "/sentex/N")))]
      (story kb CxTubOne facts)
      (story kb CxTubTwo (reverse facts))
      (is (some? (fig CxTubOne)))
      (is (= (fig CxTubOne) (fig CxTubTwo))))))

(tu/deftest-kb no-sign-drawing-of-the-handbook-sessions-has-an-overlap-or-a-crossing
  ;; one row per sign network the signs chapter draws.  The first two are the bath beside a
  ;; second sum whose middle term is ordered against both addends, with and without the
  ;; bath's comparison.  The rest are a stated net sign the inputs contradict, a rate per
  ;; quantity, the outflow made a second rate of the level, and a product of rates
  (let [sums  (fn [[a b c _ e f g h]]
                [(list 'signOf a 'SignPositive) (list 'signOf b 'SignNegative)
                 (list 'qualitativeSum a b c) (list 'greaterInMagnitudeThan a b)
                 (list 'signOf e 'SignPositive) (list 'signOf g 'SignNegative)
                 (list 'greaterInMagnitudeThan e f) (list 'greaterInMagnitudeThan f g)
                 (list 'qualitativeSum e g h)])
        rates (fn [[a b c d e f g h i]]
                (into (bath a b c d)
                      [(list 'derivativeOf e f) (list 'trendOf f 'SignNegative)
                       (list 'qualitativeSum g h i) (list 'signOf i 'SignPositive)
                       (list 'signOf g 'SignNegative)]))
        heat  (fn [trend [a b c d e f g h i j]]
                [(list 'derivativeOf b c) (list 'derivativeOf d e) (list 'signOf a 'SignPositive)
                 (list 'qualitativeProduct a b d) (list 'trendOf c trend)
                 (list 'derivativeOf g h) (list 'derivativeOf i j) (list 'signOf f 'SignPositive)
                 (list 'qualitativeProduct f g i) (list 'trendOf j 'SignPositive)])]
    (doseq [[nm facts]
            [["two sums" sums]
             ["two sums, one unordered" (fn [qs] (remove #(= (list 'greaterInMagnitudeThan (qs 0) (qs 1)) %)
                                                         (sums qs)))]
             ["a stated net sign" (fn [[a b c]]
                                    [(list 'signOf a 'SignPositive) (list 'signOf b 'SignNegative)
                                     (list 'qualitativeSum a b c) (list 'signOf c 'SignPositive)
                                     (list 'greaterInMagnitudeThan b a)])]
             ["rates" rates]
             ["rates, the outflow one more" (fn [qs] (conj (rates qs) (list 'derivativeOf (qs 1) (qs 3))))]
             ["a product of rates" (partial heat 'SignPositive)]
             ["a product of steady rates" (partial heat 'SignZero)]]]
      (tu/with-terms [Inflow1 Outflow1 NetFlow1 Level1 FlowA FlowB FlowC FlowAC HeatRate1 Heat1
                      CxSigns]
        (story kb CxSigns (facts [Inflow1 Outflow1 NetFlow1 Level1 FlowA FlowB FlowC FlowAC
                                  HeatRate1 Heat1]))
        (let [[r scenes] (signs-drawn kb CxSigns)]
          (is (= 200 (:status r)) nm)
          (is (= 1 (count scenes)) nm)
          (is (= [] (mapcat svg/faults scenes)) nm))))))

(tu/deftest-kb the-sign-page-reads-a-time-slice-at-the-context-its-expression-names
  (tu/with-terms [Inflow Outflow NetFlow Level Bathing Filling Draining CxTubTime]
    (doseq [s [(list 'subintervalOf Filling Bathing) (list 'subintervalOf Draining Bathing)
               (list 'meets Filling Draining)]]
      (v/assert kb s 'CxUniverse {:strength :monotonic}))
    (v/assert kb (list 'genlCx CxTubTime 'CxWell) 'CxUniverse {:strength :monotonic})
    (doseq [s (butlast (bath Inflow Outflow NetFlow Level))]
      (v/assert kb s (list 'CxTimeFn CxTubTime Bathing) {:strength :monotonic}))
    (v/assert kb (list 'greaterInMagnitudeThan Inflow Outflow) (list 'CxTimeFn CxTubTime Filling)
              {:strength :monotonic})
    (v/assert kb (list 'greaterInMagnitudeThan Outflow Inflow) (list 'CxTimeFn CxTubTime Draining)
              {:strength :monotonic})
    (doseq [[slice level] [[Filling [["trend +"] "g-derived"]] [Draining [["trend −"] "g-derived"]]
                           [Bathing [["trend unread"] "g-out"]]]]
      (let [[r [scene]] (signs-drawn kb (list 'CxTimeFn CxTubTime slice))]
        (is (= 200 (:status r)))
        (is (= level ((node-lines scene) Level)) (str slice))
        (is (= [] (svg/faults scene)) (str slice))))))

(tu/deftest-kb the-sign-page-refuses-a-context-it-cannot-read
  (doseq [^String raw ["42" "?x" "(foo Bar)" "(" "[CxWell]" "CxEverything"]]
    (is (= 400 (:status (GET kb "/signs" (str "ctx=" (java.net.URLEncoder/encode raw "UTF-8")))))
        raw)))

(tu/deftest-kb the-sign-page-lists-the-vocabulary-without-a-context
  (let [b (:body (GET kb "/signs"))]
    (doseq [p ["signOf" "trendOf" "derivativeOf" "qualitativeSum" "qualitativeDifference"
               "qualitativeProduct" "greaterInMagnitudeThan"]]
      (is (str/includes? b p) p))))

(tu/deftest-kb the-sign-drawing-runs-left-to-right-when-asked
  (tu/with-terms [Tap Drain NetFlow Level CxTubLR]
    (story kb CxTubLR (bath Tap Drain NetFlow Level))
    (let [seen  (atom [])
          orig  svg/scene
          qs    (str "ctx=" (java.net.URLEncoder/encode (pr-str CxTubLR) "UTF-8") "&orient=lr")
          r     (with-redefs [svg/scene (fn [s] (swap! seen conj s) (orig s))]
                  (GET kb "/signs" qs))
          scene (first @seen)]
      (is (= 200 (:status r)))
      (is (some? scene))
      (is (= [] (svg/faults scene)))
      (is (re-find #"orient=td" (:body r)))
      (is (re-find #"<figure class=\"kb-graph-fig\"><a [^>]*class=\"kb-graph-orient\"" (:body r))
          "the switch draws inside the figure, over the drawing"))))
