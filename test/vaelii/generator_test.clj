;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.generator-test
  "Rule generators: a rule whose consequent is a rule, whose firing generates that rule
  with its holes filled (docs/generators.md).

  The scoping rule is the thing to test, because nothing in the spelling announces it.
  A variable the generator's antecedents also mention is a **hole** — bound by the join,
  ground in the mint.  Every other variable in the generated rule is the generated rule's
  own and must survive as a variable, or the mint is a rule that matches one tuple
  instead of a pattern.  Half these tests are about that one distinction.

  The other half is what a mint *is*: derived content, justified by the firing, so it
  leaves the way any conclusion leaves.  That only works because both chainers ask
  belief of a rule before using it, so `retracting-the-fill-retracts-the-rule` and
  `retracting-an-outer-fill-unwinds-the-whole-chain` are as much tests of
  `res/rule-believed?` as of the generator."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.rules :as vr]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/empty-kb))

(defn- rule-sentexes
  "The stored rules in `ctx`, as sentexes — a rule is the sentex with an `:antecedent`."
  [kb ctx]
  (filter :antecedent (v/sentexes-in-context kb ctx)))

(defn- generated-rules
  "The rules in `ctx` that conclude a fact — every stored rule but the generators."
  [kb ctx]
  (remove vr/generator-sentex? (rule-sentexes kb ctx)))

(defn- generators
  "The stored rules in `ctx` that conclude a rule, at any nesting depth."
  [kb ctx]
  (filter vr/generator-sentex? (rule-sentexes kb ctx)))

;; ---- the shape works ------------------------------------------------------

(tu/deftest-kb a-generator-stores-one-rule-per-firing
  (tu/with-terms [plan_verb outcomeEmotion planOf feels succeededAt failedAt Joy Regret]
    (v/assert kb (list 'implies
                       (list 'and (list plan_verb '?outcome)
                             (list outcomeEmotion '?outcome '?emotion))
                       (list 'implies
                             (list 'and (list planOf '?a '?p) (list '?outcome '?a '?p))
                             (list feels '?a '?emotion)))
              'CxUniverse)
    (v/assert kb (list plan_verb succeededAt) 'CxUniverse)
    (v/assert kb (list plan_verb failedAt) 'CxUniverse)
    (v/assert kb (list outcomeEmotion succeededAt Joy) 'CxUniverse)
    (v/assert kb (list outcomeEmotion failedAt Regret) 'CxUniverse)
    (testing "one generated rule per fill, and no more"
      (is (= 2 (count (generated-rules kb 'CxUniverse)))))
    (testing "the hole is ground in the mint and the generated rule keeps its own variables"
      (let [s (v/sentence-of (first (filter #(some #{succeededAt}
                                                   (vr/antecedent-keys (:antecedent %)))
                                            (generated-rules kb 'CxUniverse))))]
        (is (some? s) "a rule was generated for succeededAt")
        ;; the generated rule's own `?a` / `?p` survive as variables — canonically
        ;; renumbered, but variables
        (is (every? #(re-matches #"\?var\d+" (str %))
                    (filter #(and (symbol? %) (.startsWith (str %) "?"))
                            (tree-seq sequential? seq s)))
            "no generated variable was frozen into a constant")))))

(tu/deftest-kb a-generator-mints-one-rule-from-a-commuting-pair
  (tu/with-terms [commutingP anteQ anteT conclR Whole First Second Witness]
    (v/assert kb (list 'commutativeInArgAndRest commutingP 2) 'CxUniverse)
    (v/assert kb (list 'implies
                       (list commutingP Whole '?a '?b)
                       (list 'implies
                             (list 'and (list anteQ '?a '?x)
                                   (list anteT '?b '?x))
                             (list conclR '?a '?b)))
              'CxUniverse)
    (testing "the two spellings of the pair are one stored sentence"
      (is (= (v/assert kb (list commutingP Whole First Second) 'CxUniverse)
             (v/assert kb (list commutingP Whole Second First) 'CxUniverse))))
    (let [[lo hi] (sort nm/compare-form [First Second])]
      (testing "the two arrangements of the pair mint one rule"
        (is (= 1 (count (generated-rules kb 'CxUniverse)))))
      (v/assert kb (list anteQ lo Witness) 'CxUniverse)
      (v/assert kb (list anteT hi Witness) 'CxUniverse)
      (testing "the minted rule reads the pair in content order and draws its conclusion"
        (is (v/ask? kb (list conclR lo hi) 'CxUniverse))
        (is (not (v/ask? kb (list conclR hi lo) 'CxUniverse)))))))

(tu/deftest-kb a-generator-mints-one-rule-from-a-symmetric-pair
  (tu/with-terms [symmetricP anteQ anteT conclR First Second Witness]
    (v/assert kb (list 'symmetric symmetricP) 'CxUniverse)
    (v/assert kb (list 'implies
                       (list symmetricP '?a '?b)
                       (list 'implies
                             (list 'and (list anteQ '?a '?x)
                                   (list anteT '?b '?x))
                             (list conclR '?a '?b)))
              'CxUniverse)
    (testing "the two spellings of the pair are one stored sentence"
      (is (= (v/assert kb (list symmetricP First Second) 'CxUniverse)
             (v/assert kb (list symmetricP Second First) 'CxUniverse))))
    (let [[lo hi] (sort nm/compare-form [First Second])]
      (testing "the two arrangements of the pair mint one rule"
        (is (= 1 (count (generated-rules kb 'CxUniverse)))))
      (v/assert kb (list anteQ lo Witness) 'CxUniverse)
      (v/assert kb (list anteT hi Witness) 'CxUniverse)
      (testing "the minted rule reads the pair in content order and draws its conclusion"
        (is (v/ask? kb (list conclR lo hi) 'CxUniverse))
        (is (not (v/ask? kb (list conclR hi lo) 'CxUniverse)))))))

(tu/deftest-kb a-generated-rule-draws-conclusions
  (tu/with-terms [plan_verb outcomeEmotion planOf feels succeededAt Joy Tom Plan]
    (v/assert kb (list 'implies
                       (list 'and (list plan_verb '?outcome)
                             (list outcomeEmotion '?outcome '?emotion))
                       (list 'implies
                             (list 'and (list planOf '?a '?p) (list '?outcome '?a '?p))
                             (list feels '?a '?emotion)))
              'CxUniverse)
    (v/assert kb (list plan_verb succeededAt) 'CxUniverse)
    (v/assert kb (list outcomeEmotion succeededAt Joy) 'CxUniverse)
    (v/assert kb (list planOf Tom Plan) 'CxUniverse)
    (v/assert kb (list succeededAt Tom Plan) 'CxUniverse)
    (is (= #{Joy} (into #{} (map '?e) (v/ask kb (list feels Tom '?e) 'CxUniverse))))))

(tu/deftest-kb both-arrival-orders-agree
  ;; order independence, the first invariant: whether the generator or the facts it
  ;; ranges over arrive first cannot change what the KB believes.  A generator needs no
  ;; retroactive sweep of its own for this — it is an ordinary rule, and a newly
  ;; asserted rule is a datum that joins over what is already stored.
  ;;
  ;; Two disjoint term sets in the one KB rather than two KBs: the temporaries are
  ;; gensym'd, so neither order can see the other's vocabulary.
  (let [run (fn [generator-first?]
              (tu/with-terms [marker pairing subject feels src Joy Tom Plan]
                (let [gen   #(v/assert kb (list 'implies
                                                (list 'and (list marker '?o)
                                                      (list pairing '?o '?e))
                                                (list 'implies
                                                      (list 'and (list subject '?a '?p)
                                                            (list '?o '?a '?p))
                                                      (list feels '?a '?e)))
                                       'CxUniverse)
                      facts #(do (v/assert kb (list marker src) 'CxUniverse)
                                 (v/assert kb (list pairing src Joy) 'CxUniverse)
                                 (v/assert kb (list subject Tom Plan) 'CxUniverse)
                                 (v/assert kb (list src Tom Plan) 'CxUniverse))]
                  (if generator-first? (do (gen) (facts)) (do (facts) (gen)))
                  {:derived (into #{} (map '?e) (v/ask kb (list feels Tom '?e)
                                                       'CxUniverse))
                   :joy     Joy})))
        a   (run true)
        b   (run false)]
    (is (= #{(:joy a)} (:derived a)) "generator first derives the conclusion")
    (is (= #{(:joy b)} (:derived b)) "facts first derives it too")))

(tu/deftest-kb the-wrapper-on-the-generated-rule-sets-its-direction
  ;; the answer to "how do I say the generated rule is a default / backward one": the
  ;; wrapper rides inside the consequent, where substitution never touches it
  (tu/with-terms [marker src dst thing]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'set/defaultRule
                             (list 'implies (list '?p '?x) (list dst '?x))))
              'CxUniverse)
    (v/assert kb (list marker src) 'CxUniverse)
    (let [minted (first (generated-rules kb 'CxUniverse))]
      (is (some? minted) "a rule was generated")
      (is (:defeasible minted) "the generated rule carries the defaultRule the template set")
      ;; No direction wrapper on the generated rule, so it takes the mint default: forward
      ;; (forward + backward).  A set/backwardRule / set/forwardOnlyRule inside the
      ;; consequent would set it otherwise.
      (is (= #{:forward :backward} (:engines minted))))))

;; ---- a mint is derived content -------------------------------------------

(tu/deftest-kb retracting-the-fill-retracts-the-rule
  (tu/with-terms [marker src dst Fido]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x) (list dst '?x)))
              'CxUniverse)
    (let [fill (v/assert kb (list marker src) 'CxUniverse)]
      (v/assert kb (list src Fido) 'CxUniverse)
      (testing "the generated rule fired"
        (is (seq (v/sentexes-matching kb (list dst Fido) 'CxUniverse))))
      (let [minted (:id (first (generated-rules kb 'CxUniverse)))]
        (is (some? minted))
        (v/retract! kb fill)
        (testing "the mint is no longer believed"
          (is (not (v/believed? kb minted))))
        (testing "and neither is what it concluded"
          (is (empty? (v/sentexes-matching kb (list dst Fido) 'CxUniverse))))))))

(tu/deftest-kb a-defeated-fill-hides-the-generated-rule-and-its-conclusions
  ;; The fill is a default a monotonic denial defeats, and the generated rule's own
  ;; antecedent is monotonic, so the conclusion rests on the fill only through its rule.
  ;; The defeat hides the fill without taking it OUT in the network, so the conclusion is
  ;; hidden only when the rule's class caps it (docs/nmtms.md, "Strength propagates from
  ;; the antecedents").
  (doseq [generator-first? [true false]]
    (tu/with-terms [marker src dst Fido]
      (let [gen  #(v/assert kb (list 'implies (list marker '?p) (list 'implies (list '?p '?x) (list dst '?x)))
                            'CxUniverse {:strength :monotonic})
            fill #(v/assert kb (list marker src) 'CxUniverse)
            fact #(v/assert kb (list src Fido) 'CxUniverse {:strength :monotonic})]
        (if generator-first? (do (gen) (fill) (fact)) (do (fact) (fill) (gen)))
        (let [c      (v/handle-of kb (list dst Fido) 'CxUniverse)
              minted (some #(when (= (list dst '?var0) (:consequent %)) (:id %))
                           (generated-rules kb 'CxUniverse))]
          (is (and c minted (v/believed? kb c) (v/believed? kb minted)) generator-first?)
          (v/assert kb (list 'not (list marker src)) 'CxUniverse {:strength :monotonic})
          (is (= [false false] [(v/believed? kb minted) (v/believed? kb c)]) generator-first?))))))

(tu/deftest-kb a-disbelieved-rule-does-not-fire
  ;; the belief filter on its own, with no generator in sight: this is the property
  ;; `res/rule-believed?` adds, and a mint is only retractable because it holds
  (tu/with-terms [marker src dst Fido Rex]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x) (list dst '?x)))
              'CxUniverse)
    (let [fill (v/assert kb (list marker src) 'CxUniverse)]
      (v/assert kb (list src Fido) 'CxUniverse)
      (v/retract! kb fill)
      (testing "a fact arriving after the mint lost its support draws nothing"
        (v/assert kb (list src Rex) 'CxUniverse)
        (v/forward-chain kb)
        (is (empty? (v/sentexes-matching kb (list dst Rex) 'CxUniverse)))))))

(tu/deftest-kb one-rule-generated-two-ways-is-one-handle
  ;; dedup is the ordinary sentex dedup, so it adds no work: two fills that substitute
  ;; to the same rule share a handle and collect a justification each
  (tu/with-terms [markerA markerB src dst]
    (doseq [m [markerA markerB]]
      (v/assert kb (list 'implies (list m '?p)
                         (list 'implies (list '?p '?x) (list dst '?x)))
                'CxUniverse))
    (v/assert kb (list markerA src) 'CxUniverse)
    (v/assert kb (list markerB src) 'CxUniverse)
    (is (= 1 (count (generated-rules kb 'CxUniverse)))
        "the two generators generated one rule, not two")
    (let [h (:id (first (generated-rules kb 'CxUniverse)))]
      (is (<= 2 (count (v/supporting-justifications kb h)))
          "and it rests on both firings"))))

;; ---- what is refused ------------------------------------------------------

(defn- refusal
  "The `:type` `assert` throws for `sentence`, or `:accepted`."
  [kb sentence]
  (try (v/assert kb sentence 'CxUniverse) :accepted
       (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))

(tu/deftest-kb a-level-that-fills-nothing-new-is-refused
  ;; The per-level form of `a-generator-sharing-no-variable-is-refused`, and under
  ;; nesting it is a mistake the *outer* fill creates: `?x` is a hole of the first
  ;; level, so it is already ground when the second level is stored, and that level
  ;; generates the same rule at every firing.  Saying so at the sentence is what keeps it
  ;; out of the ledger, one mint at a time.
  (tu/with-terms [aa bb cc dd]
    (is (= :not-range-restricted
           (refusal kb (list 'implies (list aa '?x)
                             (list 'implies (list bb '?x)
                                   (list 'implies (list cc '?x) (list dd '?x)))))))))

(tu/deftest-kb a-generator-is-forward-only
  (tu/with-terms [marker dst]
    (is (= :not-indexable
           (refusal kb (list 'set/backwardRule
                             (list 'implies (list marker '?p)
                                   (list 'implies (list '?p '?x) (list dst '?x)))))))))

(tu/deftest-kb a-generator-sharing-no-variable-is-refused
  ;; it would generate the same rule at every firing, which is a rule the author could
  ;; have written
  (tu/with-terms [marker src dst]
    (is (= :not-range-restricted
           (refusal kb (list 'implies (list marker '?p)
                             (list 'implies (list src '?x) (list dst '?x))))))))

(tu/deftest-kb the-generated-rule-owes-its-own-range-restriction
  (tu/with-terms [marker dst]
    (is (= :not-range-restricted
           (refusal kb (list 'implies (list marker '?p)
                             (list 'implies (list '?p '?x) (list dst '?x '?loose))))))))

(tu/deftest-kb a-hole-may-stand-in-functor-position-but-a-non-hole-may-not
  (tu/with-terms [marker dst]
    (testing "a hole in functor position is what a generator is for"
      (is (= :accepted
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list '?p '?x) (list dst '?x)))))))
    (testing "a variable functor beside the hole binds to nothing, so it is unindexable"
      ;; `?p` is a hole and fine; `?q` is not and never will be, so every mint this
      ;; generator could produce is a rule the index cannot key
      (is (= :not-indexable
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list 'and (list '?p '?x) (list '?q '?x))
                                     (list dst '?x)))))))
    (testing "and with no hole at all the sharper complaint comes first"
      (is (= :not-range-restricted
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list '?q '?x) (list dst '?x)))))))))

(tu/deftest-kb an-exceptWhen-on-the-generated-rule-is-refused
  ;; it would be dropped in silence — a firing has no way to split an exception into
  ;; the meta-sentex that carries it — and a guard that vanishes is worse than one
  ;; refused
  (tu/with-terms [marker src dst blocked Fido]
    (is (= :not-well-formed
           (refusal kb (list 'implies (list marker '?p)
                             (list 'exceptWhen (list blocked '?x)
                                   (list 'implies (list '?p '?x) (list dst '?x)))))))
    (testing "but an exceptWhen on the generator says when not to generate, and holds"
      (is (= :accepted
             (refusal kb (list 'exceptWhen (list blocked '?p)
                               (list 'implies (list marker '?p)
                                     (list 'implies (list '?p '?x) (list dst '?x)))))))
      (v/assert kb (list blocked src) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list marker src) 'CxUniverse)
      (let [gs (generated-rules kb 'CxUniverse)]
        (is (= 1 (count gs)))
        (is (some? (v/handle-of kb (list 'defeat (list 'sentexHandle (:id (first gs)))) 'CxUniverse))
            "the blocked fill is stored with a guard defeat"))
      (v/assert kb (list src Fido) 'CxUniverse)
      (is (empty? (v/sentexes-matching kb (list dst Fido) 'CxUniverse))))))

(tu/deftest-kb a-default-blocker-of-a-generator-stores-the-generated-rule-hidden
  ;; The generated rule is stored with a guard defeat resting on the
  ;; blocker, so neither it nor what it concludes is believed
  (tu/with-terms [marker src dst blocked Fido]
    (v/assert kb (list 'exceptWhen (list blocked '?p)
                       (list 'implies (list marker '?p) (list 'implies (list '?p '?x) (list dst '?x))))
              'CxUniverse)
    (v/assert kb (list blocked src) 'CxUniverse)
    (v/assert kb (list marker src) 'CxUniverse)
    (v/assert kb (list src Fido) 'CxUniverse)
    (let [[r] (generated-rules kb 'CxUniverse)]
      (is (some? r))
      (is (not (v/believed? kb (:id r) 'CxUniverse)))
      (is (empty? (v/sentexes-matching kb (list dst Fido) 'CxUniverse))))))

(tu/deftest-kb a-generated-existential-head-skolemizes-when-the-generated-rule-fires
  ;; the generator's firing does not skolemize; the `exists` inside the generated rule
  ;; skolemizes when that rule fires (docs/generators.md)
  (tu/with-terms [marker src linked Fido]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x)
                             (list 'exists '?y (list linked '?x '?y))))
              'CxUniverse)
    (v/assert kb (list marker src) 'CxUniverse)
    (is (= 1 (count (generated-rules kb 'CxUniverse))))
    (v/assert kb (list src Fido) 'CxUniverse)
    (is (seq (v/sentexes-matching kb (list linked Fido '?y) 'CxUniverse))
        "the generated rule minted its witness")))

(tu/deftest-kb a-generator-cycle-is-refused
  (tu/with-terms [mm nn kk qq]
    (testing "two generators that feed each other"
      (is (= :accepted
             (refusal kb (list 'implies (list mm '?o)
                               (list 'implies (list '?o '?a) (list kk '?a))))))
      (is (= :not-stratified
             (refusal kb (list 'implies (list 'and (list kk '?o) (list nn '?o))
                               (list 'implies (list '?o '?a) (list mm '?a)))))))
    (testing "and a generator that feeds itself"
      (is (= :not-stratified
             (refusal kb (list 'implies (list qq '?o)
                               (list 'implies (list '?o '?a) (list qq '?a))))))))
  (testing "the same pair in the other arrival order, the reader first"
    (tu/with-terms [mm nn kk]
      (is (= :accepted
             (refusal kb (list 'implies (list 'and (list kk '?o) (list nn '?o))
                               (list 'implies (list '?o '?a) (list mm '?a))))))
      (is (= :not-stratified
             (refusal kb (list 'implies (list mm '?o)
                               (list 'implies (list '?o '?a) (list kk '?a))))))))
  (testing "a loop through three generators, refused at the one that closes it"
    (tu/with-terms [aa bb cc]
      (let [gen  (fn [r c] (list 'implies (list r '?o) (list 'implies (list '?o '?x) (list c '?x))))
            _    (is (= [:accepted :accepted] (mapv #(refusal kb %) [(gen aa bb) (gen bb cc)])))
            data (ex-data (try (v/assert kb (gen cc aa) 'CxUniverse)
                               (catch clojure.lang.ExceptionInfo e e)))]
        (is (= :not-stratified (:type data)))
        (is (re-find (re-pattern (str "concludes " aa "; .* reads " aa " .* concluding " bb
                                      "; .* reads " bb " .* concluding " cc
                                      "; this generator reads " cc))
                     (str (:cycle data)))
            "the refusal names the path back in loop order")))))

(tu/deftest-kb a-feed-with-no-path-back-is-accepted
  (doseq [order [identity reverse]]
    (testing "a reader of genl beside a generator concluding genl"
      (tu/with-terms [partitionedBy marker flaggedUnder]
        (is (= [:accepted :accepted]
               (mapv #(refusal kb %)
                     (order [(list 'implies (list partitionedBy '?w '?c)
                                   (list 'implies (list '?c '?p) (list 'genl '?p '?w)))
                             (list 'implies (list 'and (list marker '?c) (list 'genl '?a '?c))
                                   (list 'implies (list '?a '?x) (list flaggedUnder '?x '?c)))]))))))
    (testing "a chain of three"
      (tu/with-terms [aa bb cc dd]
        (is (= [:accepted :accepted :accepted]
               (mapv #(refusal kb %)
                     (order [(list 'implies (list aa '?o) (list 'implies (list '?o '?x) (list bb '?x)))
                             (list 'implies (list bb '?o) (list 'implies (list '?o '?x) (list cc '?x)))
                             (list 'implies (list cc '?o) (list 'implies (list '?o '?x) (list dd '?x)))]))))))))

(defn- lift-generator
  "A generator over an edge between two `generic` inputs, generating the rule that lifts
  the edge to their readings under the function `qualify`: the conclusion is the predicate
  the generator reads, so the functors alone make it a self-feed."
  [generic qualify]
  (list 'implies (list 'and (list generic '?p) (list generic '?g) (list 'genl '?p '?g))
        (list 'implies (list 'genl '?p '?g)
              (list 'genl (list qualify '?p) (list qualify '?g)))))

(tu/deftest-kb a-feed-whose-applications-cannot-satisfy-a-typed-read-closes-no-cycle
  (testing "an application whose result type is disjoint from the type read of its variable feeds nothing"
    (tu/with-terms [generic_kind qualified_kind QualifyFn]
      (is (= :not-stratified (refusal kb (lift-generator generic_kind QualifyFn)))
          "with no result type, the conclusion can be an edge the generator reads")
      (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
      (is (= :not-stratified (refusal kb (lift-generator generic_kind QualifyFn)))
          "a result type not known disjoint from the read type can still meet it")
      (v/assert kb (list 'disjoint qualified_kind generic_kind) 'CxUniverse {:strength :monotonic})
      (is (= :accepted (refusal kb (lift-generator generic_kind QualifyFn)))))))

(tu/deftest-kb one-position-a-typed-read-cannot-satisfy-cuts-the-feed
  (testing "one position a typed read refuses is enough, and a type read of another variable is not"
    (tu/with-terms [generic_kind other_kind qualified_kind QualifyFn]
      (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
      (v/assert kb (list 'disjoint qualified_kind generic_kind) 'CxUniverse {:strength :monotonic})
      (is (= :accepted
             (refusal kb (list 'implies (list 'and (list generic_kind '?p) (list 'genl '?p '?g))
                               (list 'implies (list 'genl '?p '?g)
                                     (list 'genl (list QualifyFn '?p) '?g))))))
      (is (= :not-stratified
             (refusal kb (list 'implies (list 'and (list other_kind '?p) (list generic_kind '?g)
                                              (list 'genl '?p '?g))
                               (list 'implies (list 'genl '?p '?g)
                                     (list 'genl (list QualifyFn '?p) '?g)))))
          "?g is read generic, and the conclusion's second argument is a variable"))))

(tu/deftest-kb a-feed-between-two-generators-is-cut-at-the-readers-typed-read
  (testing "across two generators, the feed is cut where the reader's typed read is"
    (tu/with-terms [generic_kind qualified_kind marker QualifyFn]
      (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
      (v/assert kb (list 'disjoint qualified_kind generic_kind) 'CxUniverse {:strength :monotonic})
      (is (= :accepted
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list '?p '?x) (list 'genl (list QualifyFn '?p) '?x))))))
      (is (= :accepted
             (refusal kb (list 'implies (list 'and (list generic_kind '?q) (list 'genl '?q '?w))
                               (list 'implies (list '?q '?y) (list marker '?y)))))
          "the first generator's edges start at an application no generic input is"))))

(tu/deftest-kb a-type-read-of-the-conclusion-s-own-predicate-cuts-no-feed
  (testing "a conclusion of a typed read's predicate is that read, so it feeds the generator"
    (tu/with-terms [qualified_kind marker trigger QualifyFn]
      (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
      (v/assert kb (list 'disjoint qualified_kind marker) 'CxUniverse {:strength :monotonic})
      (is (= :not-stratified
             (refusal kb (list 'implies (list marker '?y)
                               (list 'implies (list trigger '?x) (list marker (list QualifyFn '?y))))))))))

(tu/deftest-kb a-type-read-above-the-conclusion-s-predicate-cuts-no-feed
  (testing "a conclusion of a predicate below a typed read's predicate arrives as that read too"
    (tu/with-terms [qualified_kind marker sub trigger QualifyFn]
      (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
      (v/assert kb (list 'disjoint qualified_kind marker) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'genl sub marker) 'CxUniverse {:strength :monotonic})
      (is (= :not-stratified
             (refusal kb (list 'implies (list 'and (list sub '?y) (list marker '?y))
                               (list 'implies (list trigger '?x) (list sub (list QualifyFn '?y))))))))))

(tu/deftest-kb a-conclusion-feeds-a-read-of-a-genl-of-its-predicate
  (testing "with no cut at all, a conclusion arrives as a read of each predicate above its own"
    (tu/with-terms [marker sub trigger QualifyFn]
      (v/assert kb (list 'genl sub marker) 'CxUniverse {:strength :monotonic})
      (is (= :not-stratified
             (refusal kb (list 'implies (list marker '?y)
                               (list 'implies (list trigger '?x) (list sub (list QualifyFn '?y))))))))))

(tu/deftest-kb a-conclusion-feeds-a-read-across-a-swap-edge
  (testing "under genlInverse or inverse, a conclusion arrives with its first two arguments exchanged"
    (doseq [edge ['genlInverse 'inverse]]
      (tu/with-terms [marker sub trigger QualifyFn]
        (v/assert kb (list edge sub marker) 'CxUniverse {:strength :monotonic})
        (is (= :not-stratified
               (refusal kb (list 'implies (list marker '?x '?y)
                                 (list 'implies (list trigger '?z)
                                       (list sub (list QualifyFn '?y) '?x)))))
            (str edge))))))

(tu/deftest-kb a-swap-edge-feeds-only-a-binary-read
  (testing "a swapped match needs a binary pattern and a binary fact, so a ternary pair never meets"
    (tu/with-terms [marker3 sub3 trigger QualifyFn]
      (v/assert kb (list 'inverse sub3 marker3) 'CxUniverse {:strength :monotonic})
      (is (= :accepted
             (refusal kb (list 'implies (list marker3 '?x '?y '?z)
                               (list 'implies (list trigger '?w)
                                     (list sub3 '?x '?y (list QualifyFn '?z))))))))))

(tu/deftest-kb a-forward-rule-carries-a-conclusion-to-a-read-it-reaches
  (let [gen (fn [marker sub trigger QualifyFn]
              (list 'implies (list marker '?y)
                    (list 'implies (list trigger '?x) (list sub (list QualifyFn '?y)))))]
    (doseq [[label edge]
            [["genl" (fn [sub marker] (list 'genl sub marker))]
             ["a forward rule"
              (fn [sub marker]
                (list 'set/forwardRule (list 'implies (list sub '?x) (list marker '?x))))]]]
      (testing label
        (tu/with-terms [marker sub trigger QualifyFn]
          (v/assert kb (edge sub marker) 'CxUniverse {:strength :monotonic})
          (is (= :not-stratified (refusal kb (gen marker sub trigger QualifyFn)))))))))

(tu/deftest-kb a-forward-rule-feed-is-refused-in-either-arrival-order
  (let [rule (fn [sub marker]
               (list 'set/forwardRule (list 'implies (list sub '?x) (list marker '?x))))
        gen  (fn [marker sub trigger QualifyFn]
               (list 'implies (list marker '?y)
                     (list 'implies (list trigger '?x) (list sub (list QualifyFn '?y)))))]
    (testing "the forward rule arrives first"
      (tu/with-terms [marker sub trigger QualifyFn]
        (v/assert kb (rule sub marker) 'CxUniverse {:strength :monotonic})
        (is (= :not-stratified (refusal kb (gen marker sub trigger QualifyFn))))))
    (testing "the generator arrives first, so the rule closes the cycle and the next arrival refuses"
      (tu/with-terms [marker sub trigger QualifyFn]
        (is (= :accepted (refusal kb (gen marker sub trigger QualifyFn))))
        (v/assert kb (rule sub marker) 'CxUniverse {:strength :monotonic})
        (is (= [:not-stratified]
               (mapv :type (v/check kb (gen marker sub trigger QualifyFn) 'CxUniverse))))
        (is (= :not-stratified (refusal kb (gen marker sub trigger QualifyFn))))))))

(tu/deftest-kb a-generator-cycle-is-refused-whichever-frontier-pattern-the-walk-expands-first
  (let [gen   (fn [p r marker typed_kind]
                (list 'implies
                      (list 'and (list r '?y) (list typed_kind '?y))
                      (list 'implies (list marker '?y) (list p '?y))))
        setup (fn [p q r FirstFn SecondFn A B qualified_kind typed_kind order]
                (let [cut  (list 'set/forwardRule
                                 (list 'implies (list p '?x) (list q (list FirstFn A))))
                      feed (list 'set/forwardRule
                                 (list 'implies (list p '?x) (list q (list SecondFn B))))
                      h    (list 'set/forwardRule
                                 (list 'implies (list q '?y) (list r '?y)))]
                  (v/assert kb (list 'result FirstFn qualified_kind) 'CxUniverse)
                  (doseq [s (order [cut feed h])]
                    (v/assert kb s 'CxUniverse {:strength :monotonic}))
                  (v/assert kb (list 'disjoint qualified_kind typed_kind)
                            'CxUniverse {:strength :monotonic})))]
    (doseq [[label order] [["the rule whose application is cut arrives first"
                            (fn [[cut feed h]] [cut feed h])]
                           ["the rule whose application feeds arrives first"
                            (fn [[cut feed h]] [feed cut h])]]]
      (testing label
        (tu/with-terms [p q r marker typed_kind qualified_kind FirstFn SecondFn A B]
          (setup p q r FirstFn SecondFn A B qualified_kind typed_kind order)
          (is (= :not-stratified (refusal kb (gen p r marker typed_kind)))))))))

(tu/deftest-kb a-separation-cut-reads-the-swapped-arguments
  (testing "the cut applies at the position the application arrives in, not where it is written"
    (doseq [[written expected] [[:second :not-stratified] [:first :accepted]]]
      (tu/with-terms [marker sub trigger QualifyFn qualified_kind generic_kind]
        (let [app   (list QualifyFn '?y)
              concl (if (= :first written) (list sub app '?x) (list sub '?x app))]
          (v/assert kb (list 'genlInverse sub marker) 'CxUniverse {:strength :monotonic})
          (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
          (v/assert kb (list 'disjoint qualified_kind generic_kind) 'CxUniverse {:strength :monotonic})
          (is (= expected
                 (refusal kb (list 'implies (list 'and (list marker '?x '?y) (list generic_kind '?y))
                                   (list 'implies (list trigger '?z) concl))))
              (str "application written " written)))))))

(tu/deftest-kb a-generator-looping-through-a-symmetric-mirror-is-refused
  (doseq [facts-first? [true false]]
    (testing (str "the pair asserted " (if facts-first? "before" "after") " the refusal")
      (tu/with-terms [sub generic_kind qualified_kind trigger QualifyFn First Second]
        (let [facts (fn []
                      (v/assert kb (list sub First Second) 'CxUniverse {:strength :monotonic})
                      (v/assert kb (list sub Second First) 'CxUniverse {:strength :monotonic}))
              gen   (list 'implies (list 'and (list sub '?x '?y) (list generic_kind '?y))
                          (list 'implies (list trigger '?z)
                                (list sub '?y (list QualifyFn '?x))))]
          (v/assert kb (list 'symmetric sub) 'CxUniverse {:strength :monotonic})
          (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
          (v/assert kb (list 'disjoint qualified_kind generic_kind) 'CxUniverse {:strength :monotonic})
          (when facts-first? (facts))
          (is (= :not-stratified (refusal kb gen)))
          (when-not facts-first? (facts))
          (is (= 1 (count (v/sentexes-matching kb (list sub First Second) 'CxUniverse)))
              "the two spellings are one stored sentence")
          (is (empty? (generated-rules kb 'CxUniverse))))))))

(tu/deftest-kb only-a-separation-every-reader-reads-at-monotonic-cuts-a-feed
  (testing "a default separation, or one stated below CxUniverse, can be overridden or unseen by a reader"
    (doseq [[strength context] [[:default 'CxUniverse] [:monotonic :below]]]
      (tu/with-terms [generic_kind qualified_kind QualifyFn CxBelow]
        (v/assert kb (list 'genlCx CxBelow 'CxUniverse) 'CxUniverse {:strength :monotonic})
        (v/assert kb (list 'result QualifyFn qualified_kind) 'CxUniverse)
        (v/assert kb (list 'disjoint qualified_kind generic_kind)
                  (if (= :below context) CxBelow context) {:strength strength})
        (is (= :not-stratified (refusal kb (lift-generator generic_kind QualifyFn)))
            (str strength " in " context))))))

(tu/deftest-kb a-partition-route-cuts-a-feed-only-when-every-reader-reads-it
  (testing "every climb monotonic, no exception and the result at CxUniverse cut; each weakening restores the feed, each case alone"
    (doseq [weaken [nil :default-climb :exception-below :result-below]]
      (tu/with-terms [whole part_a part_b generic_kind qualified_kind QualifyFn CxBelow]
        (let [mono #(v/assert kb %1 %2 {:strength :monotonic})]
          (mono (list 'genlCx CxBelow 'CxUniverse) 'CxUniverse)
          (mono (list 'partition whole part_a part_b) 'CxUniverse)
          (if (= :default-climb weaken)
            (v/assert kb (list 'genl qualified_kind part_a) 'CxUniverse {:strength :default})
            (mono (list 'genl qualified_kind part_a) 'CxUniverse))
          (mono (list 'genl generic_kind part_b) 'CxUniverse)
          (mono (list 'result QualifyFn qualified_kind)
                (if (= :result-below weaken) CxBelow 'CxUniverse))
          (when (= :exception-below weaken)
            (v/assert kb (list 'siblingDisjointException part_a part_b) CxBelow))
          (let [gen (lift-generator generic_kind QualifyFn)]
            (is (= (if weaken :not-stratified :accepted) (refusal kb gen))
                (str (or weaken "no weakening")))
            (when-not weaken
              (let [h (v/handle-of kb gen 'CxUniverse)]
                (is (some? h) "the accepted generator is stored, to be retracted")
                (v/retract! kb h)))))))))

(tu/deftest-kb the-cycle-check-sees-a-wrapped-generator-too
  ;; every generator is filed under the one key `implies`, which means peeling the
  ;; wrapper off the generated rule first — it is the generated rule's, not the
  ;; generator's.  Without the peel this generator files under `set/defaultRule`, the
  ;; cycle check's list of generators misses it, and the cycle below is admitted.
  (tu/with-terms [mm nn kk]
    (is (= :accepted
           (refusal kb (list 'implies (list mm '?o)
                             (list 'set/defaultRule
                                   (list 'implies (list '?o '?a) (list kk '?a)))))))
    (is (= :not-stratified
           (refusal kb (list 'implies (list 'and (list kk '?o) (list nn '?o))
                             (list 'implies (list '?o '?a) (list mm '?a))))))))

(tu/deftest-kb check-predicts-assert-on-every-generator-refusal
  ;; the repo's contract, and it matters most at the one entry point that writes two records:
  ;; an editor validating a generator must be told what the firing would refuse
  (tu/with-terms [marker dst aa bb cc dd mid inner]
    (doseq [[label sentence]
            [["a level that fills nothing new"
              (list 'implies (list aa '?x)
                    (list 'implies (list bb '?x)
                          (list 'implies (list cc '?x) (list dd '?x))))]
             ["backward"     (list 'set/backwardRule
                                   (list 'implies (list marker '?p)
                                         (list 'implies (list '?p '?x) (list dst '?x))))]
             ["backward on a middle level"
              (list 'implies (list marker '?p)
                    (list 'set/backwardRule
                          (list 'implies (list '?p '?q)
                                (list 'implies (list '?q '?x) (list dst '?x)))))]
             ["an exceptWhen an inner level carries"
              (list 'implies (list marker '?p)
                    (list 'implies (list '?p '?q)
                          (list 'exceptWhen (list mid '?x)
                                (list 'implies (list '?q '?x) (list dst '?x)))))]
             ["a functor no level binds, three levels in"
              (list 'implies (list marker '?p)
                    (list 'implies (list '?p '?q)
                          (list 'implies (list 'and (list '?q '?x) (list '?zz '?x))
                                (list dst '?x))))]
             ["loose var"    (list 'implies (list marker '?p)
                                   (list 'implies (list '?p '?x) (list dst '?x '?loose)))]
             ["loose var, three levels in"
              (list 'implies (list marker '?p)
                    (list 'implies (list '?p '?q)
                          (list 'implies (list '?q '?x) (list inner '?x '?loose))))]]]
      (testing label
        (let [predicted (v/check kb sentence 'CxUniverse)
              thrown    (refusal kb sentence)]
          (is (seq predicted) "check reports a problem")
          (is (= thrown (:type (first predicted)))
              "and it is the one assert throws"))))))

;; ---- nesting: a generated rule may generate one in turn ------------------------
;; The scoping rule composes, so nothing is capped: a variable belongs to the outermost
;; level whose antecedents mention it, and that level's firing grounds it.  What the
;; extra level buys is a functor: a predicate bound *further out* is concrete before the
;; rule that uses it is stored, so a family of predicates can range over a family of
;; types without the index ever seeing a variable in functor position.

(tu/deftest-kb a-generator-may-generate-a-generator
  ;; the type-level/instance-level bridge, stated once instead of once per pair: the
  ;; outer level fills the two predicates, the middle fills the type, and what is stored
  ;; at the bottom is an ordinary rule over concrete functors
  (tu/with-terms [typeVersion able abilityType bird flying Tweety]
    (v/assert kb (list 'implies (list typeVersion '?ipred '?tpred)
                       (list 'implies (list '?tpred '?type '?ability)
                             (list 'implies (list '?type '?instance)
                                   (list '?ipred '?instance '?ability))))
              'CxUniverse)
    (testing "the pair fact generates a generator, not a rule"
      (v/assert kb (list typeVersion able abilityType) 'CxUniverse)
      (is (= 2 (count (generators kb 'CxUniverse))) "the written one and its mint")
      (is (empty? (generated-rules kb 'CxUniverse)) "and nothing that concludes a fact yet"))
    (testing "the type-level fact generates the rule the mint was for"
      (v/assert kb (list abilityType bird flying) 'CxUniverse)
      (is (= 1 (count (generated-rules kb 'CxUniverse))))
      (is (= bird (first (vr/antecedent-keys
                          (:antecedent (first (generated-rules kb 'CxUniverse))))))
          "keyed on the type, which was a variable two levels up"))
    (testing "and the instance-level conclusion follows"
      (v/assert kb (list bird Tweety) 'CxUniverse)
      (is (= #{flying} (into #{} (map '?c) (v/ask kb (list able Tweety '?c) 'CxUniverse)))))))

(tu/deftest-kb an-outer-level-binds-the-functor-a-middle-one-cannot
  ;; the distinction nesting exists for, in one pair of sentences.  Both write the same
  ;; join; only the nested one stores rules the index can key.
  (tu/with-terms [typeVersion able abilityType]
    (testing "same level: the type is bound by a literal of the rule being stored"
      (is (= :not-indexable
             (refusal kb (list 'implies (list typeVersion '?ipred '?tpred)
                               (list 'implies (list 'and (list '?tpred '?type '?ability)
                                                    (list '?type '?instance))
                                     (list '?ipred '?instance '?ability)))))))
    (testing "a level out: the type is a hole of the middle level, ground before it stores"
      (is (= :accepted
             (refusal kb (list 'implies (list typeVersion '?ipred '?tpred)
                               (list 'implies (list '?tpred '?type '?ability)
                                     (list 'implies (list '?type '?instance)
                                           (list '?ipred '?instance '?ability))))))))))

(tu/deftest-kb nesting-is-not-capped
  ;; three levels, so the middle mint is itself a generator that generates a generator.
  ;; What bounds a generator is the cycle check, not the depth.
  (tu/with-terms [aFor m1 m2 m3 endsAt Zed]
    (v/assert kb (list 'implies (list aFor '?p)
                       (list 'implies (list '?p '?q)
                             (list 'implies (list '?q '?r)
                                   (list 'implies (list '?r '?x) (list endsAt '?x)))))
              'CxUniverse)
    (v/assert kb (list aFor m1) 'CxUniverse)
    (v/assert kb (list m1 m2) 'CxUniverse)
    (v/assert kb (list m2 m3) 'CxUniverse)
    (v/assert kb (list m3 Zed) 'CxUniverse)
    (is (v/ask? kb (list endsAt Zed) 'CxUniverse))
    (is (empty? (v/violations kb)) "every level's mint stood on its own")
    (is (= 3 (count (generators kb 'CxUniverse))) "the written generator and two mints")
    (is (= 1 (count (generated-rules kb 'CxUniverse))) "and one rule at the bottom")))

(tu/deftest-kb retracting-an-outer-fill-unwinds-the-whole-chain
  ;; a mint is derived content at every level, so one relabel takes the chain: the fill
  ;; goes, the generator it generated stops being believed, the rule *that* generated goes
  ;; with it, and so does the conclusion
  (tu/with-terms [typeVersion able abilityType bird flying Tweety]
    (v/assert kb (list 'implies (list typeVersion '?ipred '?tpred)
                       (list 'implies (list '?tpred '?type '?ability)
                             (list 'implies (list '?type '?instance)
                                   (list '?ipred '?instance '?ability))))
              'CxUniverse)
    (let [pair (v/assert kb (list typeVersion able abilityType) 'CxUniverse)]
      (v/assert kb (list abilityType bird flying) 'CxUniverse)
      (v/assert kb (list bird Tweety) 'CxUniverse)
      (is (seq (v/ask kb (list able Tweety '?c) 'CxUniverse)))
      (let [minted (mapv :id (remove #(vr/generator-sentex? %)
                                     (rule-sentexes kb 'CxUniverse)))]
        (v/retract! kb pair)
        (testing "the conclusion goes"
          (is (empty? (v/ask kb (list able Tweety '?c) 'CxUniverse))))
        (testing "and so does every rule the chain minted, at both levels"
          (is (every? #(not (v/believed? kb %)) minted))
          (is (= 1 (count (filter #(v/believed? kb (:id %)) (rule-sentexes kb 'CxUniverse))))
              "only the generator the author wrote is left"))))))

(tu/deftest-kb both-arrival-orders-agree-under-nesting
  ;; order independence again, now over three levels: each level's mint is a datum that
  ;; joins over what is already stored, so no arrival order needs a sweep of its own
  (let [run (fn [reverse?]
              (tu/with-terms [typeVersion able abilityType bird flying Tweety]
                (let [gen   #(v/assert kb (list 'implies (list typeVersion '?ipred '?tpred)
                                                (list 'implies (list '?tpred '?type '?ability)
                                                      (list 'implies (list '?type '?instance)
                                                            (list '?ipred '?instance '?ability))))
                                       'CxUniverse)
                      facts #(do (v/assert kb (list bird Tweety) 'CxUniverse)
                                 (v/assert kb (list abilityType bird flying) 'CxUniverse)
                                 (v/assert kb (list typeVersion able abilityType) 'CxUniverse))]
                  (if reverse? (do (facts) (gen)) (do (gen) (facts)))
                  {:derived (into #{} (map '?c) (v/ask kb (list able Tweety '?c)
                                                       'CxUniverse))
                   :flying  flying})))
        a   (run false)
        b   (run true)]
    (is (= #{(:flying a)} (:derived a)) "generator first derives the conclusion")
    (is (= #{(:flying b)} (:derived b)) "facts first derives it too")))

(tu/deftest-kb a-middle-level-owes-what-a-generator-owes
  ;; every level reaches the store as a rule, and the mint reads the same check list the
  ;; assert entry point does — so a wrapper or a guard the firing could not honour is refused
  ;; at the sentence rather than one mint later
  (tu/with-terms [marker dst blocked]
    (testing "a backward wrapper on a middle level"
      (is (= :not-indexable
             (refusal kb (list 'implies (list marker '?p)
                               (list 'set/backwardRule
                                     (list 'implies (list '?p '?q)
                                           (list 'implies (list '?q '?x) (list dst '?x)))))))))
    (testing "an exceptWhen on an inner level, which no firing can split off"
      (is (= :not-well-formed
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list '?p '?q)
                                     (list 'exceptWhen (list blocked '?x)
                                           (list 'implies (list '?q '?x)
                                                 (list dst '?x)))))))))
    (testing "and the innermost rule still owes its own range restriction"
      (is (= :not-range-restricted
             (refusal kb (list 'implies (list marker '?p)
                               (list 'implies (list '?p '?q)
                                     (list 'implies (list '?q '?x)
                                           (list dst '?x '?loose))))))))))

(tu/deftest-kb a-nested-mint-that-cannot-stand-is-dropped-and-recorded
  ;; the mint entry point under nesting: a fill can make the *middle* rule junk, and the
  ;; firing must record it rather than throw — the fixpoint is halfway through itself
  (tu/with-terms [typeVersion abilityType]
    (v/assert kb (list 'implies (list typeVersion '?ipred '?tpred)
                       (list 'implies (list '?tpred '?type '?ability)
                             (list 'implies (list '?type '?instance)
                                   (list '?ipred '?instance '?ability))))
              'CxUniverse)
    (v/clear-violations! kb)
    ;; a number in the instance-level predicate's place heads a literal no index can key
    (v/assert kb (list typeVersion 7 abilityType) 'CxUniverse)
    (is (empty? (generated-rules kb 'CxUniverse)) "nothing was stored for it")
    (is (= 1 (count (generators kb 'CxUniverse))) "and no generator was minted either")
    (is (seq (v/violations kb)) "the drop is readable")))

(tu/deftest-kb a-cycle-through-a-nested-generator-is-refused
  ;; the cycle check reads the *innermost* conclusion, because that is what reaches the
  ;; fact store — the levels between conclude rules, under a key no fact carries
  (tu/with-terms [mm nn kk pp]
    (testing "a nested generator that feeds itself"
      (is (= :not-stratified
             (refusal kb (list 'implies (list mm '?p)
                               (list 'implies (list '?p '?q)
                                     (list 'implies (list '?q '?x) (list mm '?x))))))))
    (testing "and one whose innermost conclusion a generator feeding it reads"
      (is (= :accepted
             (refusal kb (list 'implies (list nn '?p)
                               (list 'implies (list '?p '?q)
                                     (list 'implies (list '?q '?x) (list kk '?x)))))))
      (is (= :not-stratified
             (refusal kb (list 'implies (list 'and (list kk '?o) (list pp '?o))
                               (list 'implies (list '?o '?a) (list nn '?a)))))))))

;; ---- the mint goes through the same entry point ---------------------------------

(tu/deftest-kb a-mint-that-cannot-stand-is-dropped-and-recorded
  ;; a fill can put a name in functor position that the index cannot key.  The firing
  ;; must not throw — a fixpoint may not abort halfway through itself — so the mint is
  ;; dropped and lands in the violation ledger instead.
  (tu/with-terms [marker dst]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x) (list dst '?x)))
              'CxUniverse)
    (v/clear-violations! kb)
    ;; a fill that is a *number* heads a literal no index can key
    (v/assert kb (list marker 7) 'CxUniverse)
    (testing "nothing was stored for it"
      (is (empty? (generated-rules kb 'CxUniverse))))
    (testing "and the drop is readable"
      (is (seq (v/violations kb))))))

(tu/deftest-kb a-mint-the-naming-check-drops-while-its-guard-holds-is-reported-once-the-guard-lifts
  (tu/with-terms [marker dst blocked]
    (let [relOf (symbol (str (tu/tmp-pred) "Of"))]
      (v/assert kb (list 'implies (list 'and (list marker '?p) (list 'unknown (list blocked '?p)))
                         (list 'implies (list '?p '?x) (list dst '?x)))
                'CxUniverse)
      (v/assert kb (list blocked relOf) 'CxUniverse)
      (v/clear-violations! kb)
      (v/assert kb (list marker relOf) 'CxUniverse)
      (is (empty? (v/violations kb)) "the guard holds, so nothing is reported")
      (v/retract! kb (v/handle-of kb (list blocked relOf) 'CxUniverse))
      (is (= [:naming] (mapv :violation (v/violations kb))) "the re-asked firing reports the drop")
      (is (empty? (generated-rules kb 'CxUniverse))))))

(tu/deftest-kb a-generated-conjunctive-consequent-is-polycanonicalized
  ;; the same split an asserted rule gets: one rule per conjunct, each keyed by its own
  ;; consequent predicate, or `reads/as-stored-rules-by-consequent-in` could not answer
  ;; for either
  (tu/with-terms [marker src dstA dstB]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x)
                             (list 'and (list dstA '?x) (list dstB '?x))))
              'CxUniverse)
    (v/assert kb (list marker src) 'CxUniverse)
    (is (= 2 (count (generated-rules kb 'CxUniverse)))
        "one generated rule per conjunct")
    (is (= #{dstA dstB}
           (into #{} (map #(vr/consequent-key (:consequent %)))
                 (generated-rules kb 'CxUniverse))))))

(tu/deftest-kb a-mint-is-reachable-by-the-index-both-ways
  ;; the whole point of minting rather than interpreting: what gets stored is an
  ;; ordinary rule, so it is keyed by concrete predicates and both engines find it
  (tu/with-terms [marker src dst Fido]
    (v/assert kb (list 'implies (list marker '?p)
                       (list 'implies (list '?p '?x) (list dst '?x)))
              'CxUniverse)
    (v/assert kb (list marker src) 'CxUniverse)
    (let [h (:id (first (generated-rules kb 'CxUniverse)))]
      (testing "posted under the generated antecedent, not under a variable"
        (is (contains? (set (reads/as-stored-rules-by-antecedent-global (:index kb) src)) h)))
      (testing "and under the generated consequent"
        (is (contains? (set (reads/as-stored-rules-by-consequent-global (:index kb) dst)) h))))
    (testing "so a backward goal reaches it too"
      (v/assert kb (list src Fido) 'CxUniverse)
      (is (v/provable? kb (list dst Fido) 'CxUniverse)))))

(tu/deftest-kb asserting-a-generated-rule-gives-it-a-ground-of-its-own
  ;; A generated rule is a *conclusion*: it rests on the generator's justification and
  ;; goes when the generator does.  Asserting the same rule is a second and independent
  ;; ground for it, and the rule entry point marks the premise for it as the fact entry point does —
  ;; so the rule outlives the generator that first generated it, and carries the class
  ;; the assertion stated rather than none.
  (tu/with-terms [marker src dst Fido]
    (let [gh (v/assert kb (list 'implies (list marker '?p)
                                (list 'implies (list '?p '?x) (list dst '?x)))
                       'CxUniverse)]
      (v/assert kb (list marker src) 'CxUniverse)
      (let [sx (first (generated-rules kb 'CxUniverse))]
        (is (some? sx) "the generator generated a rule")
        (is (false? (v/premise? kb (:id sx))) "a conclusion, resting on the generator")
        (let [h (v/assert kb (v/sentence-of sx) 'CxUniverse {:strength :monotonic})]
          (is (= (:id sx) h) "one rule, one handle — the assertion is not a second sentex")
          (is (true? (v/premise? kb h)) "and now a premise in its own right")
          (is (= :monotonic (:strength (v/sentex kb h)))))
        (testing "so retracting the generator leaves the asserted rule standing"
          (v/retract! kb gh)
          (is (v/believed? kb (:id sx)))
          (v/assert kb (list src Fido) 'CxUniverse)
          (is (seq (v/sentexes-matching kb (list dst Fido) 'CxUniverse))
              "and still firing"))))))
