;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.desires-test
  "core.txt's desires: (desires ?agent ?proposition) relates an agent to a proposition
  the agent wants to hold in the real world.  Argument 2 is the proposition, not a
  sentence, so two sentences that express one proposition state one desire.  desires is
  not a modal_predicate, so what an agent believes neither creates nor meets a desire.
  Every agent, lamp and proposition below is a fixture."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.modal :as modal]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private world
  "The context the real world's facts are stated and asked in."
  'CxWell)

(tu/deftest-kb desires-is-declared-over-an-agent-and-a-proposition
  (testing "argument 1 is an agent"
    (is (v/ask? kb '(arg desires 1 agent) 'CxUniverse)))
  (testing "argument 2 is a proposition, and no declaration types it a sentence"
    (is (v/ask? kb '(arg desires 2 proposition) 'CxUniverse))
    (is (not (v/ask? kb '(arg desires 2 sentence) 'CxUniverse))))
  (testing "desires is not a modal_predicate, and the KB states the negation"
    (is (v/ask? kb '(not (modal_predicate desires)) 'CxUniverse))
    (is (not (v/ask? kb '(modal_predicate desires) 'CxUniverse)))))

(tu/deftest-kb two-sentences-that-express-one-proposition-state-one-desire
  ;; AdaExample wants the lamp lit.  Two sentences, over two predicates, express the one
  ;; proposition that the lamp is lit.  The desire is one fact about the proposition.
  (tu/with-terms [lampLit lampIlluminated]
    (let [lit  (list lampLit 'LampExample)
          illu (list lampIlluminated 'LampExample)]
      (v/assert kb '(person AdaExample) world)
      (v/assert kb (list 'expresses lit 'LampIsLitExample) world)
      (v/assert kb (list 'expresses illu 'LampIsLitExample) world)
      (v/assert kb '(desires AdaExample LampIsLitExample) world)
      (testing "AdaExample has one desire, about one proposition"
        (is (= [{'?p 'LampIsLitExample}] (v/ask kb '(desires AdaExample ?p) world))))
      (testing "both sentences express the proposition AdaExample desires"
        (is (= #{lit illu}
               (set (map #(get % '?s) (v/ask kb '(expresses ?s LampIsLitExample) world))))))
      (testing "a desired term is a proposition, with no expresses fact to say so"
        (v/assert kb '(desires AdaExample DoorIsShutExample) world)
        (tu/with-entailing
          (is (v/query? kb '(proposition DoorIsShutExample) world {:max-depth 4})))))))

(tu/deftest-kb believing-a-sentence-creates-no-desire
  ;; AdaExample believes the lamp is lit and states no desire.  A modal desires would
  ;; prove (desires AdaExample S) from S in AdaExample's own context.
  (tu/with-terms [lampLit]
    (let [lit (list lampLit 'LampExample)]
      (v/assert kb lit (modal/context-of-agent 'AdaExample))
      (testing "control: AdaExample believes the sentence"
        (is (v/ask? kb (list 'believes 'AdaExample lit) world)))
      (testing "believing the sentence gives AdaExample no desire"
        (is (not (v/query? kb (list 'desires 'AdaExample lit) world {:max-depth 4})))
        (is (empty? (v/query kb '(desires AdaExample ?p) world {:max-depth 4})))))))

(tu/deftest-kb believing-a-desired-proposition-holds-does-not-meet-the-desire
  ;; AdaExample desires that the lamp is lit and believes that the lamp is lit.  In the
  ;; real world the lamp is not lit, so the desire is not met.  The control states the
  ;; sentence in the real world, and the desire is met there, whatever AdaExample
  ;; believes.
  (tu/with-terms [lampLit]
    (let [lit (list lampLit 'LampExample)]
      (v/assert kb '(person AdaExample) world)
      (v/assert kb (list 'expresses lit 'LampIsLitExample) world)
      (v/assert kb '(desires AdaExample LampIsLitExample) world)
      (v/assert kb lit (modal/context-of-agent 'AdaExample))
      (testing "AdaExample desires the proposition and believes the sentence that expresses it"
        (is (v/ask? kb '(desires AdaExample LampIsLitExample) world))
        (is (v/ask? kb (list 'believes 'AdaExample lit) world)))
      (testing "the sentence does not hold in the real world, so the desire is not met"
        (is (not (v/ask? kb lit world))))
      (testing "control: the sentence stated in the real world meets the desire"
        (v/assert kb lit world)
        (is (v/ask? kb lit world))
        (is (v/ask? kb '(desires AdaExample LampIsLitExample) world))))))

(tu/deftest-kb a-person-and-an-organization-each-desire-and-keep-their-kind
  ;; agent takes tangible and intangible desirers.  A person and an organization each
  ;; desire the lamp lit, and argument 1's type derives neither into the other's kind.
  (v/assert kb '(person AdaExample) world)
  (v/assert kb '(organization ExampleCorp) world)
  (v/assert kb '(desires AdaExample LampIsLitExample) world)
  (v/assert kb '(desires ExampleCorp LampIsLitExample) world)
  (tu/with-entailing
    (testing "both desirers are agents"
      (is (v/query? kb '(agent AdaExample) world {:max-depth 4}))
      (is (v/query? kb '(agent ExampleCorp) world {:max-depth 4})))
    (testing "the person is not derived intangible, and the organization not tangible"
      (is (not (v/query? kb '(intangible AdaExample) world {:max-depth 4})))
      (is (not (v/query? kb '(tangible ExampleCorp) world {:max-depth 4}))))))
