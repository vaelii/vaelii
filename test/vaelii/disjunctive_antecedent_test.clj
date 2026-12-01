;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.disjunctive-antecedent-test
  "`or` in a rule antecedent (docs/canonicalization.md, \"Polycanonicalization\"): the
  expansion gives the beliefs, retractions and handles a hand-written set of rules gives,
  and the positions `or` cannot go are refused."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.rules :as rules]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- fed-if-dog-or-cat
  "The rule the file is named for, as the author writes it."
  [dog cat fed]
  (list 'set/forwardRule (list 'implies (list 'or (list dog '?p) (list cat '?p)) (list fed '?p))))

(defn- problem-of
  "The refusal `assert` throws for `sentence`, as `[type message]` — or `:accepted`."
  [kb sentence context]
  (try (v/assert kb sentence context) :accepted
       (catch clojure.lang.ExceptionInfo e
         [(:type (ex-data e)) (.getMessage e)])))

;; ---- 1. both disjuncts fire ---------------------------------------------

(tu/deftest-kb a-pet-is-fed-if-it-is-a-dog-or-a-cat
  (tu/with-terms [dog cat fed Muffet Tibbles Gerald CxPets]
    (let [hs (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)]
      (testing "one written rule, two stored rules, and the vector says so"
        (is (vector? hs))
        (is (= 2 (count hs)))
        (is (= 2 (count (distinct hs)))))
      (v/assert kb (list dog Muffet)  CxPets)
      (v/assert kb (list cat Tibbles) CxPets)
      (v/assert kb (list dog Gerald)  CxPets)
      (testing "the dog disjunct fires"
        (is (v/ask? kb (list fed Muffet) CxPets)))
      (testing "the cat disjunct fires"
        (is (v/ask? kb (list fed Tibbles) CxPets)))
      (testing "and nothing else does"
        (is (not (v/ask? kb (list fed Tibbles) 'CxUniverse)))))))

;; ---- 2. one alternative's fact retracted leaves the other's conclusion ---

(tu/deftest-kb retracting-the-fact-behind-one-disjunct-leaves-the-other-conclusion
  (tu/with-terms [dog cat fed Muffet Tibbles CxPets]
    (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)
    (v/assert kb (list dog Muffet)  CxPets)
    (v/assert kb (list cat Tibbles) CxPets)
    (v/retract! kb (v/handle-of kb (list dog Muffet) CxPets))
    (testing "the conclusion that rested on the retracted datum is gone"
      (is (not (v/ask? kb (list fed Muffet) CxPets))))
    (testing "the other alternative's conclusion stands"
      (is (v/ask? kb (list fed Tibbles) CxPets)))))

;; ---- 3. retracting the rule sweeps every conclusion ----------------------

(tu/deftest-kb retracting-one-handle-retracts-one-alternative-and-all-of-them-the-rule
  (tu/with-terms [dog cat fed Muffet Tibbles CxPets]
    (let [hs (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)]
      (v/assert kb (list dog Muffet)  CxPets)
      (v/assert kb (list cat Tibbles) CxPets)
      (v/retract! kb (first hs))
      (testing "one handle retracted sweeps that alternative's conclusions only"
        (is (= #{false true}
               #{(v/ask? kb (list fed Muffet) CxPets)
                 (v/ask? kb (list fed Tibbles) CxPets)})))
      (v/retract! kb (second hs))
      (testing "every handle retracted sweeps them all"
        (is (not (v/ask? kb (list fed Muffet) CxPets)))
        (is (not (v/ask? kb (list fed Tibbles) CxPets)))))))

;; ---- 4. an equivalent single rule dedups to one of the handles -----------

(tu/deftest-kb an-individually-asserted-twin-dedups-to-the-expanded-rule
  (tu/with-terms [dog cat fed CxPets]
    (let [hs   (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)
          twin (v/assert kb (list 'implies (list dog '?d) (list fed '?d)) CxPets {:direction :forward})]
      (testing "the twin is one of the handles the disjunctive rule already stored"
        (is (integer? twin))
        (is (contains? (set hs) twin)))
      (testing "and no third rule was created — the two handles are still the two"
        (is (= (set hs)
               #{(v/handle-of kb (list 'implies (list dog '?x) (list fed '?x)) CxPets)
                 (v/handle-of kb (list 'implies (list cat '?x) (list fed '?x)) CxPets)}))))))

;; ---- 5. order independence ----------------------------------------------

(tu/deftest-kb the-disjuncts-canonicalize-to-the-same-two-handles-in-either-order
  (tu/with-terms [dog cat fed Muffet Tibbles CxPets]
    (let [forward  (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)
          backward (v/assert kb (list 'implies
                                      (list 'or (list cat '?q) (list dog '?q))
                                      (list fed '?q))
                             CxPets {:direction :forward})]
      (testing "the reversed spelling is the same two rules"
        (is (= (set forward) (set backward))))
      (testing "and the facts reach the same beliefs asserted after the rule"
        (v/assert kb (list dog Muffet)  CxPets)
        (v/assert kb (list cat Tibbles) CxPets)
        (is (v/ask? kb (list fed Muffet)  CxPets))
        (is (v/ask? kb (list fed Tibbles) CxPets))))))

(tu/deftest-kb the-facts-may-arrive-before-the-rule
  (tu/with-terms [dog cat fed Muffet Tibbles CxPets]
    (v/assert kb (list dog Muffet)  CxPets)
    (v/assert kb (list cat Tibbles) CxPets)
    (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)
    (testing "a rule asserted after its data joins over what is already stored"
      (is (v/ask? kb (list fed Muffet)  CxPets))
      (is (v/ask? kb (list fed Tibbles) CxPets)))))

;; ---- 6. why names the alternative that fired ----------------------------
;; DECISION: the expansion is what is stored, so it is what the justification names.
;; An explanation quoting the disjunctive rule as written would be quoting a sentence no
;; handle holds, and the reader could not retract what it named.

(tu/deftest-kb why-shows-the-expanded-rule-that-fired
  (tu/with-terms [dog cat fed Muffet CxPets]
    (v/assert kb (fed-if-dog-or-cat dog cat fed) CxPets)
    (v/assert kb (list dog Muffet) CxPets)
    (let [tree  (tu/why-root kb (v/handle-of kb (list fed Muffet) CxPets))
          rules (into #{} (map :rule) (:support tree))]
      (testing "the rule named is the dog alternative, with no or left in it"
        (is (= #{(list 'implies (list dog '?p) (list fed '?p))} rules)))
      (testing "and the datum it rests on is the dog fact"
        (is (= [(list dog Muffet)]
               (mapv :sentence (:because (first (:support tree))))))))))

;; ---- 7. an exceptWhen excepts every alternative --------------------------

(tu/deftest-kb an-exception-on-a-disjunctive-default-rule-blocks-both-branches
  (tu/with-terms [dog cat fed sick Muffet Tibbles Gerald CxPets]
    (let [metas (v/assert kb (list 'exceptWhen (list sick '?p)
                                   (list 'set/defaultRule
                                         (list 'set/forwardRule (fed-if-dog-or-cat dog cat fed))))
                          CxPets)]
      (testing "one exception meta-sentex per alternative"
        (is (vector? metas))
        (is (= 2 (count (distinct metas)))))
      (v/assert kb (list dog Muffet)  CxPets)
      (v/assert kb (list cat Tibbles) CxPets)
      (v/assert kb (list dog Gerald)  CxPets)
      (v/assert kb (list sick Muffet)  CxPets)
      (v/assert kb (list sick Tibbles) CxPets)
      (testing "the dog branch is excepted"
        (is (not (v/ask? kb (list fed Muffet) CxPets))))
      (testing "the cat branch is excepted too"
        (is (not (v/ask? kb (list fed Tibbles) CxPets))))
      (testing "and the unexcepted binding still concludes, so nothing passed vacuously"
        (is (v/ask? kb (list fed Gerald) CxPets))))))

;; ---- 8. the width cap ----------------------------------------------------

(tu/deftest-kb a-rule-over-the-alternative-cap-is-refused-with-its-count
  (tu/with-terms [a b c d e f g h i j fed CxPets]
    (let [pair (fn [x y] (list 'or (list x '?p) (list y '?p)))
          wide (list 'implies
                     (list 'and (pair a b) (pair c d) (pair e f) (pair g h) (pair i j))
                     (list fed '?p))
          [ty msg] (problem-of kb wide CxPets)]
      (testing "refused under its own type"
        (is (= :disjunction-too-wide ty)))
      (testing "and the message names the count and the cap"
        (is (re-find #"expands to 32" msg))
        (is (re-find #"cap of 16" msg)))
      (testing "and the expansion returns the rule unexpanded"
        (is (= [wide] (rules/expand-rule wide)))))
    (testing "sixteen alternatives is under the cap and stores sixteen rules"
      (let [pair (fn [x y] (list 'or (list x '?p) (list y '?p)))
            ok   (list 'implies
                       (list 'and (pair a b) (pair c d) (pair e f) (pair g h))
                       (list fed '?p))]
        (is (= 16 (count (v/assert kb ok CxPets))))))))

;; ---- 9. a disjunctive conclusion is a choice, not a derivation -----------

(tu/deftest-kb or-in-a-consequent-is-refused-pointing-at-assumptionRule
  (tu/with-terms [dog fed watered CxPets]
    (let [[ty msg] (problem-of kb (list 'implies (list dog '?p)
                                        (list 'or (list fed '?p) (list watered '?p)))
                               CxPets)]
      (is (= :not-well-formed ty))
      (testing "the message names the home a disjunctive head has"
        (is (re-find #"set/assumptionRule" msg))
        (is (re-find #"docs/solving\.md" msg))))
    (testing "and a bare disjunction is not one assertable sentence either"
      (let [[ty msg] (problem-of kb (list 'or (list dog 'Rex) (list fed 'Rex)) CxPets)]
        (is (= :not-well-formed ty))
        (is (re-find #"set/assumptionRule" msg))))
    (testing "`check` predicts both without storing anything"
      (is (= [:not-well-formed]
             (mapv :type (v/check kb (list 'implies (list dog '?p)
                                           (list 'or (list fed '?p) (list watered '?p)))
                                  CxPets)))))))

;; ---- 10. range restriction is asked per alternative ---------------------

(tu/deftest-kb a-disjunct-that-does-not-bind-the-consequent-is-refused-by-name
  (tu/with-terms [dog cat fed CxPets]
    (let [[ty msg] (problem-of kb (list 'implies
                                        (list 'or (list dog '?p) (list cat '?q))
                                        (list fed '?p))
                               CxPets)]
      (is (= :not-range-restricted ty))
      (testing "the message names the unbound variable and the disjunct that took it"
        (is (re-find #"consequent variable \?p" msg))
        (is (re-find (re-pattern (str "\\(" (name cat) " \\?q\\)")) msg))))
    (testing "and nothing was stored — the whole rule is refused, not half of it"
      (is (empty? (v/sentexes-matching kb (list 'implies (list dog '?x) (list fed '?x))
                                       CxPets))))))

;; ---- 11. distribution, and the product with a conjunctive consequent -----
;; DECISION: the two polycanonicalizations compose.  `(implies (and (or A B) D) C)`
;; distributes to two rules, and a rule that disjoins its antecedent *and* conjoins its
;; consequent stores the product.

(tu/deftest-kb a-disjunct-beside-a-conjunct-distributes
  (tu/with-terms [dog cat hungry fed Muffet Tibbles Gerald CxPets]
    (v/assert kb (list 'implies
                       (list 'and (list 'or (list dog '?p) (list cat '?p))
                             (list hungry '?p))
                       (list fed '?p))
              CxPets {:direction :forward})
    (v/assert kb (list dog Muffet)     CxPets)
    (v/assert kb (list hungry Muffet)  CxPets)
    (v/assert kb (list cat Tibbles)    CxPets)
    (v/assert kb (list hungry Tibbles) CxPets)
    (v/assert kb (list dog Gerald)     CxPets)
    (testing "each alternative keeps the conjunct beside it"
      (is (v/ask? kb (list fed Muffet)  CxPets))
      (is (v/ask? kb (list fed Tibbles) CxPets)))
    (testing "and the conjunct is still required"
      (is (not (v/ask? kb (list fed Gerald) CxPets))))))

(tu/deftest-kb a-disjunctive-antecedent-and-a-conjunctive-consequent-store-the-product
  (tu/with-terms [dog cat fed happy Muffet CxPets]
    (let [hs (v/assert kb (list 'implies
                                (list 'or (list dog '?p) (list cat '?p))
                                (list 'and (list fed '?p) (list happy '?p)))
                       CxPets {:direction :forward})]
      (testing "two alternatives times two conjuncts is four rules"
        (is (= 4 (count (distinct hs)))))
      (v/assert kb (list dog Muffet) CxPets)
      (is (v/ask? kb (list fed Muffet)   CxPets))
      (is (v/ask? kb (list happy Muffet) CxPets)))))

(tu/deftest-kb an-or-with-one-disjunct-is-the-disjunct
  (tu/with-terms [dog fed Muffet CxPets]
    (let [h (v/assert kb (list 'implies (list 'or (list dog '?p)) (list fed '?p)) CxPets {:direction :forward})]
      (testing "one alternative is one rule, and the handle is not wrapped in a vector"
        (is (integer? h)))
      (testing "and it is the same rule the bare spelling stores"
        (is (= h (v/assert kb (list 'implies (list dog '?p) (list fed '?p)) CxPets {:direction :forward}))))
      (v/assert kb (list dog Muffet) CxPets)
      (is (v/ask? kb (list fed Muffet) CxPets)))))

(tu/deftest-kb an-empty-or-is-refused
  (tu/with-terms [fed CxPets]
    (let [[ty msg] (problem-of kb (list 'implies (list 'or) (list fed '?p)) CxPets)]
      (is (= :not-well-formed ty))
      (is (re-find #"at least one alternative" msg)))))

;; ---- 12. the positions a closed query body cannot union -----------------

(tu/deftest-kb or-inside-a-closed-query-body-is-refused-with-its-rewrite
  (tu/with-terms [dog cat fed CxPets]
    (testing "unknown — De Morgan gives two antecedents"
      (let [[ty msg] (problem-of kb (list 'implies
                                          (list 'unknown (list 'or (list dog '?p)
                                                               (list cat '?p)))
                                          (list fed '?p))
                                 CxPets)]
        (is (= :not-well-formed ty))
        (is (re-find #"neither A nor B is derivable" msg))))
    (testing "not — the same rewrite one frame out"
      (let [[ty msg] (problem-of kb (list 'implies
                                          (list 'and (list dog '?p)
                                                (list 'not (list 'or (list cat '?p)
                                                                 (list dog '?p))))
                                          (list fed '?p))
                                 CxPets)]
        (is (= :not-well-formed ty))
        (is (re-find #"or cannot stand under not" msg))))
    (testing "an exceptWhen query — one exceptWhen per alternative, block-if-any"
      (let [[ty msg] (problem-of kb (list 'exceptWhen
                                          (list 'or (list dog '?p) (list cat '?p))
                                          (list 'implies (list dog '?p) (list fed '?p)))
                                 CxPets)]
        (is (= :not-well-formed ty))
        (is (re-find #"one exceptWhen per alternative" msg))))))

(tu/deftest-kb a-disjunction-under-not-is-refused-as-a-fact
  (tu/with-terms [dog cat Muffet CxPets]
    (let [neither (list 'not (list 'or (list dog Muffet) (list cat Muffet)))]
      (doseq [s [neither
                 (list 'not neither)
                 (list 'ist CxPets neither)
                 (list 'set/defaultRule neither)]]
        (testing (pr-str s)
          (let [p        (problem-of kb s CxPets)
                [ty msg] (if (vector? p) p [p])]
            (is (= :not-well-formed ty))
            (is (re-find #"assert each negation as its own fact" (str msg))))
          (is (= [:not-well-formed] (mapv :type (v/check kb s CxPets)))))))))

;; Each row gets its own temporaries, so no two rows share a predicate a stratification
;; or range check could read across.
(tu/deftest-kb an-or-in-an-argument-slot-is-a-term-in-every-rule-position
  (doseq [[row rule]
          [["a positive antecedent"
            (fn [dog fed likes A B]
              (list 'implies (list 'and (list dog '?p) (list likes '?p (list 'or A B)))
                    (list fed '?p)))]
           ["a negated antecedent"
            (fn [dog fed likes A B]
              (list 'implies (list 'and (list dog '?p)
                                   (list 'not (list likes '?p (list 'or A B))))
                    (list fed '?p)))]
           ["an unknown body"
            (fn [dog fed likes A B]
              (list 'implies (list 'and (list dog '?p)
                                   (list 'unknown (list likes '?p (list 'or A B))))
                    (list fed '?p)))]
           ["a thereExists body"
            (fn [dog fed likes A B]
              (list 'implies (list 'and (list dog '?p)
                                   (list 'thereExists '?q (list likes '?q (list 'or A B))))
                    (list fed '?p)))]
           ["an aggregate body"
            (fn [dog fed likes A B]
              (list 'implies (list 'and (list dog '?p)
                                   (list 'agg/count '?n '?q (list likes '?q (list 'or A B))))
                    (list fed '?p)))]
           ["a consequent"
            (fn [dog _fed likes A B]
              (list 'implies (list dog '?p) (list likes '?p (list 'or A B))))]
           ["a negated consequent"
            (fn [dog _fed likes A B]
              (list 'implies (list dog '?p) (list 'not (list likes '?p (list 'or A B)))))]
           ["an exceptWhen query"
            (fn [dog fed likes A B]
              (list 'exceptWhen (list likes '?p (list 'or A B))
                    (list 'implies (list dog '?p) (list fed '?p))))]
           ["a generated rule's negated antecedent"
            (fn [dog fed likes A B]
              (list 'implies (list dog '?p)
                    (list 'implies (list 'and (list fed '?q)
                                         (list 'not (list likes '?q (list 'or A B))))
                          (list likes '?p '?q))))]
           ["a generated rule's consequent"
            (fn [dog fed likes A _B]
              (list 'implies (list dog '?p)
                    (list 'implies (list fed '?q) (list likes '?q (list 'or '?p A)))))]]]
    (tu/with-terms [dog fed likes Rex Tom CxPets]
      (let [s (rule dog fed likes Rex Tom)]
        (testing row
          (is (empty? (v/check kb s CxPets)))
          (is (= :accepted (problem-of kb s CxPets))))))))

;; ---- 13. a goal is refused rather than expanded -------------------------

(tu/deftest-kb a-disjunctive-goal-is-refused-at-every-read-entry-point
  (tu/with-terms [dog cat Muffet CxPets]
    (let [goal (list 'or (list dog Muffet) (list cat Muffet))]
      (doseq [[entry-point f] [["ask"   #(v/ask kb goal CxPets)]
                               ["prove" #(v/prove kb goal CxPets)]
                               ["query" #(v/query kb goal CxPets)]
                               ["matching" #(v/sentexes-matching kb goal CxPets)]]]
        (testing entry-point
          (let [^clojure.lang.ExceptionInfo e
                (try (f) nil (catch clojure.lang.ExceptionInfo ex ex))]
            (is (some? e) (str entry-point " accepted a disjunctive goal"))
            (is (= :shape (:type (ex-data e))))
            (is (re-find #"or cannot stand in a goal" (.getMessage e))))))
      (testing "a conjunct that disjoins is refused too"
        (let [e (try (v/prove kb [(list dog Muffet) goal] CxPets) nil
                     (catch clojure.lang.ExceptionInfo ex ex))]
          (is (= :shape (:type (ex-data e)))))))))
