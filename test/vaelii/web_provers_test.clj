;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.web-provers-test
  "The /provers page: every prover registered on the KB, in registry order, with the
  predicates it claims, the sources it reads, its cost and completeness, and its origin."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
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

(tu/deftest-kb the-page-lists-every-registered-prover
  (let [r (:body (GET kb "/provers"))]
    (is (= 200 (:status (GET kb "/provers"))))
    (testing "every built-in is named"
      (is (str/includes? r "TransitivityProver"))
      (is (str/includes? r "FactProver"))
      (is (str/includes? r "ArgTypeProver")))
    (testing "the count line names the registry size"
      (is (str/includes? r (str (count (v/provers kb)) " registered here"))))
    (testing "the menubar reaches the page"
      (is (re-find #"(?s)<nav class=\"menubar\">.*href=\"/provers\"" r)))
    (testing "the reads column names its protocol"
      (is (str/includes? r "support reads")))
    (testing "the Network page and its link are gone"
      (is (not (str/includes? r "href=\"/network\"")))
      (is (= 404 (:status (GET kb "/network")))))))

(tu/deftest-kb the-page-shows-what-each-prover-claims-and-reads
  (let [r (:body (GET kb "/provers"))]
    (testing "a prover's claimed functors are in its row, linked to their term pages"
      (is (re-find #"TransitivityProver[\s\S]{0,600}genl" r))
      (is (str/includes? r "href=\"/term?q=genl\"")))
    (testing "a prover claiming no functor says what it reads instead"
      (is (str/includes? r "a stored declaration, a taxonomy property")))
    (testing "a supporting prover names the sources it reads"
      (is (re-find #"QuantityProver[\s\S]{0,900}dimensionOf" r)))))

(tu/deftest-kb the-page-counts-the-registry-by-cost-and-completeness
  (let [r (:body (GET kb "/provers"))]
    (is (str/includes? r "By cost:"))
    (is (str/includes? r "0 search"))
    (is (str/includes? r "By completeness:"))))

(tu/deftest-kb the-page-plans-a-goal
  (let [qs (str "q=" (java.net.URLEncoder/encode "(genl dog ?x)" "UTF-8") "&ctx=CxWell")
        r  (GET kb "/provers" qs)]
    (is (= 200 (:status r)))
    (is (str/includes? (:body r) "How it would be answered"))
    (is (re-find #"TransitivityProver[\s\S]{0,600}runs" (:body r)))))

(tu/deftest-kb a-readable-goal-that-is-not-a-sentence-gets-guidance
  (let [r (GET kb "/provers" "q=42")]
    (is (= 200 (:status r)))
    (is (str/includes? (:body r) "Not a goal"))))

(tu/deftest-kb the-page-shows-a-prover-registered-on-this-kb
  (let [pv     (:provers kb)
        before @pv]
    (try
      (v/add-evaluatable kb 'sumOf (fn [a b] (+ a b)) {:result :first})
      (let [r (:body (GET kb "/provers"))]
        (is (str/includes? r "sumOf"))
        (is (str/includes? r "evaluatable"))
        (is (str/includes? r "arity 2"))
        (is (str/includes? r "binds first"))
        (is (str/includes? r (str (inc (count before)) " registered here")))
        (is (str/includes? r "this KB")))
      (finally
        (reset! pv before)))))
