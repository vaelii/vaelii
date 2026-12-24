;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.backing-prover-test
  "A prover whose answers come from a source the KB does not store.  The tests cover the
  `BackingProver` protocol, the `:backed` shadowing channel, the refusal of closed-world
  negation over a backed predicate, and the boundary that keeps a federated answer out of
  stored belief."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.types.prover :as prover-types]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- variable? [x] (and (symbol? x) (str/starts-with? (name x) "?")))

(defn- unify-args
  "Bindings unifying the argument pattern `pattern` with the ground tuple `tuple`, or nil."
  [pattern tuple]
  (when (= (count pattern) (count tuple))
    (reduce (fn [b [p t]]
              (cond
                (variable? p) (if (contains? b p) (when (= (get b p) t) b) (assoc b p t))
                (= p t)       b
                :else         (reduced nil)))
            {} (map vector pattern tuple))))

(defrecord CompleteStub [pred answer]
  prover-types/Prover
  (applicable?  [_ _ goal _] (and (sequential? goal) (= pred (first goal))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve        [_ _ goal _]
    (keep #(unify-args (rest goal) %) [answer])))

(defrecord BackingStub [backed rows]
  prover-types/Prover
  (applicable?  [_ _ goal _] (and (sequential? goal) (contains? backed (first goal))))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost         [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve        [_ _ goal _]
    (distinct (keep #(unify-args (rest goal) %) (get rows (first goal)))))
  prover-types/BackingProver
  (backs? [_ _ pred _] (contains? backed pred)))

(defrecord ScopedBackingStub [backed rows contexts]
  prover-types/Prover
  (applicable?  [_ _ goal ctx] (and (sequential? goal) (contains? backed (first goal))
                                    (contains? contexts ctx)))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost         [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve        [_ _ goal _]
    (distinct (keep #(unify-args (rest goal) %) (get rows (first goal)))))
  prover-types/BackingProver
  (backs? [_ _ pred ctx] (and (contains? backed pred) (contains? contexts ctx))))

(defrecord ContextBackingStub [backed rows contexts]
  prover-types/Prover
  (applicable?  [_ _ goal ctx] (and (sequential? goal) (contains? backed (first goal))
                                    (contains? contexts ctx)))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost         [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve        [_ _ goal _]
    (distinct (keep #(unify-args (rest goal) %) (get rows (first goal)))))
  prover-types/BackingProver
  (backs? [_ _ pred ctx] (and (contains? backed pred) (contains? contexts ctx)))
  prover-types/BackingContexts
  (backed-contexts [_] contexts))

(defrecord DeadlineProbe [pred seen]
  prover-types/Prover
  (applicable?  [_ _ goal _] (and (sequential? goal) (= pred (first goal))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 50)
  (solve        [_ _ _ _] (reset! seen (v/remaining-ms)) [{}]))

(tu/deftest-kb a-backing-prover-opens-the-backed-channel-and-stops-a-sole-prover
  (let [p  (tu/tmp-pred "hasFlag")
        a  (tu/tmp-ind "TmpA")
        b  (tu/tmp-ind "TmpB")
        c  (tu/tmp-ind "TmpC")
        goal (list p a '?y)]
    (v/add-prover kb (->CompleteStub p [a b]))
    (testing "without a backing prover, the complete prover runs alone and answers only b"
      (is (empty? (provers/shadowing-channels kb goal 'CxUniverse)))
      (is (some? (provers/sole-prover kb (provers/applicable-provers kb (provers/registry kb)
                                                                     goal 'CxUniverse)
                                      goal 'CxUniverse)))
      (is (= #{b} (set (map #(get % '?y) (v/ask kb goal 'CxUniverse))))))
    (v/add-prover kb (->BackingStub #{p} {p [[a c]]}))
    (testing "the backing prover opens :backed and no prover runs alone"
      (is (contains? (provers/shadowing-channels kb goal 'CxUniverse) :backed))
      (is (nil? (provers/sole-prover kb (provers/applicable-provers kb (provers/registry kb)
                                                                    goal 'CxUniverse)
                                     goal 'CxUniverse))))
    (testing "the union carries both the complete prover's answer and the backing prover's"
      (is (= #{b c} (set (map #(get % '?y) (v/ask kb goal 'CxUniverse))))))
    (testing "an unbacked predicate opens no :backed channel"
      (is (not (contains? (provers/shadowing-channels
                           kb (list (tu/tmp-pred "otherRel") a '?y) 'CxUniverse)
                          :backed))))))

(tu/deftest-kb a-closed-extent-grant-is-refused-on-a-backed-predicate
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")]
    (v/add-prover kb (->BackingStub #{p} {p [[a true]]}))
    (testing "assert refuses the grant by name"
      (is (= :backed-closed-world
             (try (v/assert kb (list 'closed_extent_predicate p) 'CxUniverse)
                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
    (testing "check predicts the same refusal"
      (is (= :backed-closed-world
             (:type (first (v/check kb (list 'closed_extent_predicate p) 'CxUniverse))))))
    (testing "the per-argument and binary spellings are refused the same way"
      (doseq [grant [(list 'closedExtentForArg p 1 a) (list 'closedExtentForArg1 p a)]]
        (is (= :backed-closed-world
               (:type (first (v/check kb grant 'CxUniverse)))))))
    (testing "without the backing prover the same grant asserts"
      (let [p2 (tu/tmp-pred "hasOtherFlag")]
        (is (some? (v/assert kb (list 'closed_extent_predicate p2) 'CxUniverse)))))))

(tu/deftest-kb a-stored-grant-stops-answering-when-its-predicate-becomes-backed
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")
        d (tu/tmp-ind "TmpD")]
    (v/assert kb (list 'closed_extent_predicate p) 'CxUniverse)
    (testing "the closed extent answers the negative before the prover is registered"
      (is (true? (v/ask? kb (list 'not (list p d)) 'CxUniverse))))
    (v/add-prover kb (->BackingStub #{p} {p [[a true]]}))
    (testing "the grant no longer answers over the backed predicate"
      (is (false? (v/ask? kb (list 'not (list p d)) 'CxUniverse))))))

(tu/deftest-kb unknown-over-a-backed-predicate-refuses
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")
        r (tu/tmp-pred "otherRel")]
    (testing "without a backing prover, unknown answers as usual"
      (is (true? (v/ask? kb (list 'unknown (list p a)) 'CxUniverse))))
    (v/add-prover kb (->BackingStub #{p} {p [[a true]]}))
    (testing "unknown over the backed predicate refuses"
      (is (= :backed-closed-world
             (try (v/ask kb (list 'unknown (list p a)) 'CxUniverse)
                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
    (testing "a backed predicate nested in a conjunction or a negation refuses too"
      (doseq [body [(list 'and (list p a) (list r a))
                    (list 'not (list p a))]]
        (is (= :backed-closed-world
               (try (v/ask kb (list 'unknown body) 'CxUniverse)
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))))
    (testing "unknown over a body with no backed predicate still answers"
      (is (true? (v/ask? kb (list 'unknown (list r a)) 'CxUniverse))))))

(tu/deftest-kb a-backing-prover-is-not-a-forward-antecedent
  (let [p (tu/tmp-pred "hasFlag")
        q (tu/tmp-pred "isFlagged")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")]
    (v/add-prover kb (->BackingStub #{p} {p [[a b]]}))
    (v/assert kb (list 'implies (list p a b) (list q a)) 'CxUniverse)
    (v/forward-chain kb)
    (testing "the backing prover answers the query"
      (is (true? (v/ask? kb (list p a b) 'CxUniverse))))
    (testing "but the forward rule does not fire on it, so nothing is stored"
      (is (false? (v/ask? kb (list q a) 'CxUniverse)))
      (is (empty? (v/sentexes-matching kb (list q a) 'CxUniverse))))))

(tu/deftest-kb a-backing-contexts-prover-is-asked-by-the-wildcard-read
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        cx (tu/tmp-ctx "SourceOnly")
        goal (list p a '?y)
        scoped (->ScopedBackingStub #{p} {p [[a b]]} #{cx})]
    (testing "a backing prover that names no context is missed by the wildcard read"
      (v/add-prover kb scoped)
      (is (empty? (v/ask kb goal)))
      (v/remove-prover kb scoped))
    (testing "a BackingContexts prover's source-only context joins the joint read"
      (v/add-prover kb (->ContextBackingStub #{p} {p [[a b]]} #{cx}))
      (is (contains? (provers/ingredient-contexts kb goal) cx))
      (is (= #{b} (set (map #(get % '?y) (v/ask kb goal)))))
      (is (true? (v/ask? kb goal)))
      (is (= #{b} (set (map #(get % '?y) (v/ask kb goal 'CxInference))))))))

(tu/deftest-kb a-registered-prover-can-be-removed
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        goal (list p a '?y)
        stub (->ScopedBackingStub #{p} {p [[a b]]} #{'CxUniverse})
        before (count (v/registered-provers kb))]
    (v/add-prover kb stub)
    (testing "registered-provers returns the value add-prover registered"
      (is (some #(identical? stub %) (v/registered-provers kb)))
      (is (= (inc before) (count (v/registered-provers kb)))))
    (testing "a removed prover no longer answers"
      (is (true? (v/ask? kb goal 'CxUniverse)))
      (v/remove-prover kb stub)
      (is (= before (count (v/registered-provers kb))))
      (is (false? (v/ask? kb goal 'CxUniverse))))
    (testing "removing a prover that is not registered leaves the registry unchanged"
      (is (= before (count (v/registered-provers (v/remove-prover kb stub))))))))

(tu/deftest-kb max-cost-refuses-when-a-backing-prover-is-excluded
  (let [p (tu/tmp-pred "hasFlag")
        q (tu/tmp-pred "isFlagged")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        goal (list p a '?y)]
    (v/add-prover kb (->ScopedBackingStub #{p} {p [[a b]]} #{'CxUniverse}))
    (v/assert kb (list q a b) 'CxUniverse)
    (testing "a ceiling that excludes the backing prover refuses the goal"
      (is (= :backed-excluded
             (try (v/ask-within kb goal 'CxUniverse {:max-cost :lookup})
                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))
    (testing "the ceiling at the prover's tier answers"
      (let [r (v/ask-within kb goal 'CxUniverse {:max-cost :search})]
        (is (= :complete (:status r)))
        (is (= [{'?y b}] (:results r)))))
    (testing "an unbacked goal is answered under the same ceiling"
      (is (= :complete (:status (v/ask-within kb (list q a b) 'CxUniverse {:max-cost :lookup})))))))

(tu/deftest-kb remaining-ms-reads-the-budget-deadline
  (let [p (tu/tmp-pred "hasFlag")
        a (tu/tmp-ind "TmpA")
        seen (atom :unset)]
    (is (nil? (v/remaining-ms)))
    (v/add-prover kb (->DeadlineProbe p seen))
    (let [r (v/ask-within kb (list p a) 'CxUniverse {:max-ms 5000})]
      (is (= :complete (:status r)))
      (is (number? @seen))
      (is (<= 0 @seen 5000)))))
