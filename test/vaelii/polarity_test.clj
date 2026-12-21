;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.polarity-test
  "Exercise test-profile wiring with no KB. Actual verdict fixtures live separately."
  (:require [clojure.test :as t]
            [vaelii.core :as v]
            [vaelii.polarity :as p]))

(defn- reports [f]
  (let [events (atom [])]
    (binding [t/report #(swap! events conj (:type %))]
      (f))
    @events))

(t/deftest flip-refuses-an-unrecognized-verdict
  (t/is (thrown? IllegalArgumentException (p/opposite-polarity :timed-out))))

(t/deftest missing-double-negative-detected
  ;; A failure is the requested signal. Capture it, not a deliberately red test.
  (let [read-side (fn [& _] [{}])
        read-bool (constantly true)
        reason (fn [_ g _ & _]
                 (if (= g '(p A))
                   {:verdict :contradiction :for [{}] :against [{}]}
                   {:verdict :true :for [{}]}))]
    (with-redefs [v/argue reason v/ask read-side v/query read-side
                  v/ask? read-bool v/query? read-bool]
      (t/is (= [:fail :fail :fail :fail :fail :pass]
               (reports
                (fn []
                  (let [r (v/argue nil '(p A) 'Cx)]
                    (v/ask nil '(p A) 'Cx)
                    (v/query nil '(p A) 'Cx)
                    (v/ask? nil '(p A) 'Cx)
                    (v/query? nil '(p A) 'Cx)
                    (t/is (= :contradiction (:verdict r)))))))))))

(t/deftest preserve-context-and-depth
  (let [called (atom [])]
    (with-redefs [v/query? (constantly false)
                  v/argue (fn [_ g c opts]
                            (swap! called conj [g c opts p/*test-opposite-polarity?*])
                            {:verdict :unknown})]
      (binding [v/*query-options* {:max-depth 3}]
        (v/query? nil '(p A) 'Cx)
        (v/query? nil '(p A) 'Cx {:max-depth 1})
        (v/query? nil '(p ?x) 'Cx)
        (v/query? nil '(p A))
        (v/query? nil '(p A) '?ctx)
        (doseq [mode '[CxEverything CxInference CxNothing]]
          (v/query? nil '(p A) mode))
        (v/query? nil '[(p ?x)] 'Cx)
        (v/query? nil '[(p A) (q B)] 'Cx)
        (v/query? nil '(p A) 'Cx {:max-ms 1})
        (binding [p/*test-opposite-polarity?* false]
          (v/query? nil '(p A) 'Cx)))
      (t/is (= [['(not (p A)) 'Cx {:max-depth 3} false]
                ['(not (p A)) 'Cx {:max-depth 1} false]]
               @called)))))

(defn- verdict
  "A test helper defined outside deftest must still get the opposite probe."
  [goal]
  (:verdict (v/argue nil goal 'Cx)))

(t/deftest negative-first-removes-the-outer-not
  (let [asked (atom [])]
    (with-redefs [v/argue (fn [_ g _ & _]
                            (swap! asked conj g)
                            {:verdict (if (= g '(p A)) :true :false)})]
      (t/is (= :false (verdict '(not (p A)))))
      (t/is (= ['(not (p A)) '(p A)] @asked)))))

(t/deftest singleton-queries-retain-their-shape
  (let [calls (atom [])
        note (fn [op answer]
               (fn [_ g _ _] (swap! calls conj [op g]) answer))]
    (with-redefs [v/query (note :query [])
                  v/query? (note :query? false)
                  v/argue (note :argue {:verdict :unknown})]
      (v/query nil '[(p A)] 'Cx {:max-depth 1})
      (v/query? nil '[(p A)] 'Cx {:max-depth 1})
      (t/is (= [[:query '[(p A)]] [:query '[(not (p A))]] [:argue '(not (p A))]
                [:query? '[(p A)]] [:query? '[(not (p A))]] [:argue '(not (p A))]]
               @calls)))))

(t/deftest a-lazy-refusal-reaches-the-caller-before-the-probe
  (let [asked (atom [])
        refusal (ex-info "unreadable answer" {:option :solve})]
    (with-redefs [v/ask (fn [_ goal & _]
                          (swap! asked conj goal)
                          (lazy-seq (throw refusal)))]
      (t/is (identical? refusal
                        (try (doall (v/ask nil '(p A) 'Cx))
                             (catch clojure.lang.ExceptionInfo e e))))
      (t/is (= ['(p A)] @asked)))))
