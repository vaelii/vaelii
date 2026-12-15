;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.rejoin-belief-test
  "A rule the KB does not believe does not fire on the **re-join** paths
  (`chain/rejoin-qualitative`, `chain/rejoin-in-full`), as it does not on the trigger
  path.  The rule is minted by a generator and then defeated, so its mint stays stored
  and indexed while OUT; a firing would file an `:arity` dropped-conclusion report,
  which is the observable.  docs/inference.md, \"Full re-joins on an arriving datum\"."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.rules :as vr]
            [vaelii.impl.space :as space]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(defn- generated-rule
  "The one minted rule — a *derived* stored rule, not a premise, not a generator — in
  `ctx`, or nil.  Excluding premises is what keeps this off the marker `defaultRule` the
  generator fires on: that rule concludes a *fact*, so `generator-sentex?` is false of it,
  and it is an asserted premise that sorts ahead of the mint.  Grabbing it instead reads a
  believed premise after the defeat and mistakes it for a still-believed mint — the trap
  `mint_belief_test` exists to tell apart."
  [kb ctx]
  (->> (v/sentexes-in-context kb ctx)
       (filter :antecedent)
       (remove vr/generator-sentex?)
       (remove #(v/premise? kb (:id %)))
       first))

(defn- arity-reports-for
  "The `:arity` dropped-conclusion reports whose dropped sentence is on `pred`."
  [kb pred]
  (filter #(and (= :arity (:violation %))
                (= pred (some-> (:sentence %) first)))
          (v/violations kb)))

;; ---- the preserving re-join ---------------------------------------------

(tu/deftest-kb a-disbelieved-rule-is-not-fired-by-the-preserving-rejoin
  (tu/with-terms [pbigger pseen pmark trig dog cat pom CxRB]
    ;; `pbigger` is preserved along genl, so a rule on it re-joins in full when a genl
    ;; edge moves what it licenses — the preserving path, not the trigger index.  Its
    ;; conclusion `(pseen ?x)` is arity 1; declaring pseen arity 2 makes any firing of it
    ;; a dropped `:arity` report we can see.
    (v/assert kb (list 'transitiveInArgInverse pbigger 1 'genl) CxRB)
    (v/assert kb (list 'transitiveInArgInverse pbigger 2 'genl) CxRB)
    (v/assert kb (list 'arity pseen 2) CxRB)
    (v/assert kb (list 'implies (list pmark '?rel)
                       (list 'implies (list '?rel '?x '?y) (list pseen '?x)))
              CxRB {:direction :forward})
    ;; pmark is a DEFAULT, so defeating it leaves the mint stored and indexed while OUT
    (v/assert kb (list 'set/defaultRule
                       (list 'set/forwardRule (list 'implies (list 'and (list trig '?p)) (list pmark '?p))))
              CxRB)
    (v/assert kb (list trig pbigger) CxRB)
    (is (some? (generated-rule kb CxRB)) "the rule was generated")
    (testing "the mint's support is defeated, then a genl edge moves the preserved predicate"
      (v/assert kb (list 'not (list pmark pbigger)) CxRB {:strength :monotonic})
      ;; `(pbigger pom cat)` becomes entailed by preservation down the new edge — a tuple
      ;; no trigger index connects to the rule, reached only by the preserving re-join.
      (v/assert kb (list pbigger dog cat) CxRB)
      (v/assert kb (list 'genl pom dog) CxRB)
      (is (empty? (arity-reports-for kb pseen))
          "the preserving re-join refuses the rule the trigger path would refuse"))))

;; ---- the qualitative re-join --------------------------------------------

(tu/deftest-kb a-disbelieved-rule-is-not-fired-by-the-qualitative-rejoin
  (tu/with-terms [qseen qmark trig ra rb rc CxRBQ]
    (v/add-prover kb (space/spatial-prover))
    (v/assert kb (list 'genlCx CxRBQ 'CxWell) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'arity qseen 2) CxRBQ)
    ;; a generator that generates `(implies (partOfRegion ?x ?y) (qseen ?x))` — an
    ;; antecedent on a DERIVED spatial relation nothing stores, so the generated rule
    ;; only ever fires through the qualitative re-join over the pairs that moved.
    (v/assert kb (list 'implies (list qmark '?rel)
                       (list 'implies (list '?rel '?x '?y) (list qseen '?x)))
              CxRBQ {:direction :forward})
    (v/assert kb (list 'set/defaultRule
                       (list 'set/forwardRule (list 'implies (list 'and (list trig '?p)) (list qmark '?p))))
              CxRBQ)
    (v/assert kb (list trig 'partOfRegion) CxRBQ)
    (is (some? (generated-rule kb CxRBQ)) "the rule was generated")
    (testing "the mint's support is defeated, then containment moves the calculus"
      (v/assert kb (list 'not (list qmark 'partOfRegion)) CxRBQ {:strength :monotonic})
      ;; entails `(partOfRegion ra rc)` and moves the calculus — the arriving `ntpp`
      ;; fact queues the re-join that finds the tuple no trigger index connects.
      (v/assert kb (list 'nonTangentialProperPart ra rb) CxRBQ {:strength :monotonic})
      (v/assert kb (list 'nonTangentialProperPart rb rc) CxRBQ {:strength :monotonic})
      (is (empty? (arity-reports-for kb qseen))
          "the qualitative re-join refuses the rule the trigger path would refuse"))))
