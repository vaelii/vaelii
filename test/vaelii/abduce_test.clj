;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.abduce-test
  "`abduce`: the abducibility check, the loop, the caps, the record a hypothesis leaves and the
  isolation of the scratch context (docs/abduction.md)."
  (:require [clojure.string :as str]
            [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.abduce :as abduce]
            [vaelii.impl.resolution :as res]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- a-context
  "Hang `ctx` under CxUniverse; a `fresh` KB has no context wiring."
  [kb ctx]
  (v/assert kb (list 'genlCx ctx 'CxUniverse) 'CxUniverse))

(defn- grant [kb pred ctx]
  (v/assert kb (list 'abducible_predicate pred) ctx))

(defn- a-rule [kb antecedents consequent ctx]
  (v/assert kb (list 'implies (cons 'and antecedents) consequent) ctx {:direction :forward}))

(defn- wabd!
  "`ctx` under CxUniverse, `premise` granted, and `(premise ?x)` → `(goal ?x)`."
  [kb goal premise ctx]
  (a-context kb ctx)
  (grant kb premise ctx)
  (a-rule kb [(list premise '?x)] (list goal '?x) ctx))

(defn- sentences [result] (set (map :sentence (:hypotheses result))))

;; ---- the headline --------------------------------------------------------

(tu/deftest-kb the-wabd-shape
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (is (not (v/provable? kb (list wabGoal N) CxTheory)))
    (let [r (v/abduce kb (list wabGoal N) CxTheory)]
      (testing "the one hypothesis that makes the goal follow, in the result's context"
        (is (= #{(list wabPremise N)} (sentences r)))
        (is (= (:context r) (:context (first (:hypotheses r))))))
      (testing "two solutions: the fact chaining stored, and the rule over the hypothesis"
        (is (= [{} {}] (:solutions r))))
      (testing "the scratch context is torn down, so the handle is nil"
        (is (nil? (:handle (first (:hypotheses r)))))
        (is (nil? (v/handle-of kb (list wabPremise N) (:context r))))
        (is (not (v/provable? kb (list wabGoal N) CxTheory)))))))

;; ---- a worked question: why is the cow not in her field? -----------------

;; A cow is located in the field she lives in by default.  A relocation from a place
;; excepts that default for the place, and a rule concludes that the relocated thing is
;; not located there.  CxFarm grants the UFO abduction and does not grant the relocation,
;; so the one explanation CxFarm will assume for the absence is the UFO's.
;;
;; The three tests below share that story and its assertions, and differ only in how the
;; UFO abduction is a relocation.  `alien-abduction-without-genl` states no `genl` edge:
;; the exception and the absence rule name the UFO abduction directly, so it reads
;; whether `abduce` offers a granted predicate's sentence at all.  The other two state
;; `(genl ufoAbductedFrom relocatedFrom)`, at `:monotonic` and at `:default`, and read
;; whether `abduce` offers the granted spec sentence across a `genl` edge of each
;; strength.  The backward search dead-ends on the ungranted relocation sentence; its
;; granted `genl` spec over the same arguments is the candidate, and the dead end is not
;; refused.
(defn- alien-abduction!
  "The cow story in CxFarm, with `edge` nil (the relocation is `ufoAbductedFrom`
  itself), or `:monotonic` or `:default` (the relocation is `relocatedFrom`, and
  `(genl ufoAbductedFrom relocatedFrom)` is stated at that strength), then `abduce`
  of her absence and the assertions every variant shares."
  [kb edge]
  (tu/with-terms [relocatedFrom ufoAbductedFrom Bessie HomeField CxFarm]
    (let [relocation (if edge relocatedFrom ufoAbductedFrom)]
      (a-context kb CxFarm)
      (v/assert kb (list 'cow Bessie) CxFarm)
      (v/assert kb (list 'livesIn Bessie HomeField) CxFarm)
      (v/assert kb (tu/except-rule (list relocation '?x '?place)
                                   [(list 'livesIn '?x '?place)] (list 'locatedIn '?x '?place))
                CxFarm)
      (a-rule kb [(list relocation '?x '?place)] (list 'not (list 'locatedIn '?x '?place)) CxFarm)
      (when edge
        (let [h (v/assert kb (list 'genl ufoAbductedFrom relocatedFrom) CxFarm {:strength edge})]
          (testing "the edge is believed at the strength stated"
            (is (= edge (v/defeat-class kb h))))))
      (grant kb ufoAbductedFrom CxFarm)
      (let [present (list 'locatedIn Bessie HomeField)
            absent  (list 'not present)
            ufo     (list ufoAbductedFrom Bessie HomeField)]
        (testing "the expectation: she is in the field she lives in, and nothing says otherwise"
          (is (v/provable? kb present CxFarm))
          (is (not (v/provable? kb absent CxFarm))))
        (let [r (v/abduce kb absent CxFarm)]
          (testing "why she is not there is that a UFO took her, assumed in the scratch context"
            (is (= #{ufo} (sentences r)))
            (is (= (:context r) (:context (first (:hypotheses r)))))
            (is (seq (:solutions r)))
            (is (empty? (:refused r)))
            (is (= :complete (:status r))))
          (testing "the abduction stays in the scratch context, and the expectation stands"
            (is (nil? (:handle (first (:hypotheses r)))))
            (is (nil? (v/handle-of kb ufo CxFarm)))
            (is (nil? (v/handle-of kb ufo (:context r))))
            (is (not (v/provable? kb absent CxFarm)))
            (is (v/provable? kb present CxFarm))))))))

(tu/deftest-kb alien-abduction-without-genl
  (alien-abduction! kb nil))

(tu/deftest-kb alien-abduction-monotonic-genl
  (alien-abduction! kb :monotonic))

(tu/deftest-kb alien-abduction-default-genl
  (alien-abduction! kb :default))

;; ---- a dead end on an ungranted predicate ---------------------------------

(defn- wab-spec!
  "`ctx` under CxUniverse, `spec` granted, `(genl spec premise)` at `edge`, and
  `(premise ?x)` → `(goal ?x)`."
  [kb goal premise spec edge ctx]
  (a-context kb ctx)
  (grant kb spec ctx)
  (v/assert kb (list 'genl spec premise) ctx {:strength edge})
  (a-rule kb [(list premise '?x)] (list goal '?x) ctx))

(tu/deftest-kb a-dead-end-without-a-granted-genl-spec-stays-refused
  (testing "a genl spec whose predicate is not granted"
    (tu/with-terms [wabGoal wabPremise wabSpec N CxTheory]
      (a-context kb CxTheory)
      (v/assert kb (list 'genl wabSpec wabPremise) CxTheory)
      (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (empty? (:hypotheses r)))
        (is (= [(list wabPremise N)] (:refused r))))))
  (testing "a granted spec whose sentence the abducibility check refuses"
    (tu/with-terms [wabGoal wabPremise wabSpec N CxTheory]
      (wab-spec! kb wabGoal wabPremise wabSpec :monotonic CxTheory)
      (v/assert kb (list 'not (list wabSpec N)) CxTheory {:strength :monotonic})
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (empty? (:hypotheses r)))
        (is (= [(list wabPremise N)] (:refused r))))))
  (testing "a granted spec in a context the asker cannot see"
    (tu/with-terms [wabGoal wabPremise wabSpec N CxTheory CxSibling]
      (a-context kb CxTheory)
      (a-context kb CxSibling)
      (grant kb wabSpec CxSibling)
      (v/assert kb (list 'genl wabSpec wabPremise) CxSibling)
      (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (empty? (:hypotheses r)))
        (is (= [(list wabPremise N)] (:refused r))))
      (v/assert kb (list 'genlCx CxTheory CxSibling) 'CxUniverse)
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (= #{(list wabSpec N)} (sentences r)))
        (is (empty? (:refused r))))))
  (testing "retracting the grant or the genl edge withdraws the proposal"
    (doseq [what [:grant :edge]]
      (tu/with-terms [wabGoal wabPremise wabSpec N CxTheory]
        (wab-spec! kb wabGoal wabPremise wabSpec :monotonic CxTheory)
        (is (= #{(list wabSpec N)} (sentences (v/abduce kb (list wabGoal N) CxTheory))))
        (let [target (case what
                       :grant (list 'abducible_predicate wabSpec)
                       :edge  (list 'genl wabSpec wabPremise))]
          (v/retract! kb (v/handle-of kb target CxTheory)))
        (let [r (v/abduce kb (list wabGoal N) CxTheory)]
          (is (empty? (:hypotheses r)) (name what))
          (is (= [(list wabPremise N)] (:refused r)) (name what)))))))

(tu/deftest-kb a-dead-end-proposes-every-granted-genl-spec-and-a-transitive-one
  (testing "two granted specs over one dead end are both proposed"
    (tu/with-terms [wabGoal wabPremise wabSecond wabSpecA wabSpecB N CxTheory]
      (a-context kb CxTheory)
      (doseq [s [wabSpecA wabSpecB]]
        (grant kb s CxTheory)
        (v/assert kb (list 'genl s wabPremise) CxTheory {:strength :default}))
      (a-rule kb [(list wabPremise '?x) (list wabSecond '?x)] (list wabGoal '?x) CxTheory)
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (= #{(list wabSpecA N) (list wabSpecB N)} (sentences r)))
        (is (empty? (:solutions r)))
        (is (= [(list wabSecond N)] (:refused r)))
        (is (= :complete (:status r))))))
  (testing "a cap of one mints the content-first spec and reports :capped"
    (tu/with-terms [wabGoal wabPremise wabSpecA wabSpecB N CxTheory]
      (a-context kb CxTheory)
      (doseq [s [wabSpecA wabSpecB]]
        (grant kb s CxTheory)
        (v/assert kb (list 'genl s wabPremise) CxTheory))
      (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
      (let [candidates [(list wabSpecA N) (list wabSpecB N)]
            first-spec (first (sort-by pr-str candidates))
            r (v/abduce kb (list wabGoal N) CxTheory {:max-hypotheses 1})]
        (is (= #{first-spec} (sentences r)))
        (is (= :capped (:status r)))
        (is (empty? (:refused r)))
        (is (seq (:solutions r))))))
  (testing "a spec reached through a chain of genl edges is proposed"
    (tu/with-terms [wabGoal wabPremise wabMid wabSpec N CxTheory]
      (a-context kb CxTheory)
      (grant kb wabSpec CxTheory)
      (v/assert kb (list 'genl wabSpec wabMid) CxTheory)
      (v/assert kb (list 'genl wabMid wabPremise) CxTheory)
      (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (= #{(list wabSpec N)} (sentences r)))
        (is (empty? (:refused r)))
        (is (= :complete (:status r)))))))

(tu/deftest-kb a-granted-genl-spec-past-the-depth-cap-is-not-proposed
  (tu/with-terms [wabGoal wabMid wabPremise wabSpec N CxTheory]
    (wab-spec! kb wabMid wabPremise wabSpec :monotonic CxTheory)
    (a-rule kb [(list wabMid '?x)] (list wabGoal '?x) CxTheory)
    ;; the dead end is two rule expansions deep
    (let [r (v/abduce kb (list wabGoal N) CxTheory {:max-depth 1})]
      (is (empty? (:hypotheses r)))
      (is (= [(list wabPremise N)] (:refused r))))
    (let [r (v/abduce kb (list wabGoal N) CxTheory {:max-depth 2})]
      (is (= #{(list wabSpec N)} (sentences r)))
      (is (empty? (:refused r))))))

(defn- alien-spec-reading
  "The content reading of `abduce` for the cow story at `edge` strength over `steps`
  asserted in order, with the step named by `retract` retracted last when given.  The
  caller's `with-terms` symbols keep readings across KBs comparable."
  [relocatedFrom ufoAbductedFrom Bessie HomeField CxFarm edge steps retract]
  (tu/with-neutral-kb [kb tu/fresh]
    (a-context kb CxFarm)
    (let [writes {:lives  #(v/assert kb (list 'livesIn Bessie HomeField) CxFarm)
                  :except #(v/assert kb (tu/except-rule (list relocatedFrom '?x '?place)
                                                        [(list 'livesIn '?x '?place)]
                                                        (list 'locatedIn '?x '?place))
                                     CxFarm)
                  :rule   #(a-rule kb [(list relocatedFrom '?x '?place)]
                                   (list 'not (list 'locatedIn '?x '?place)) CxFarm)
                  :edge   #(v/assert kb (list 'genl ufoAbductedFrom relocatedFrom) CxFarm
                                     {:strength edge})
                  :grant  #(grant kb ufoAbductedFrom CxFarm)}
          hs (into {} (for [k steps] [k ((get writes k))]))]
      (when retract (v/retract! kb (get hs retract)))
      (let [r (v/abduce kb (list 'not (list 'locatedIn Bessie HomeField)) CxFarm)]
        {:sentences (sentences r)
         :solutions (count (:solutions r))
         :refused   (set (:refused r))
         :status    (:status r)}))))

(def ^:private spec-abduction-orders
  (tu/permutations [:lives :except :rule :edge :grant]))

(defn- one-spec-reading?
  "Every order in `orders`, at both edge strengths, yields the expected reading, and
  retracting each premise leaves the reading a KB built without it has."
  [orders]
  (doseq [edge [:monotonic :default]]
    (tu/with-terms [relocatedFrom ufoAbductedFrom Bessie HomeField CxFarm]
      (let [premises [:lives :except :rule :edge :grant]
            expected {:sentences #{(list ufoAbductedFrom Bessie HomeField)}
                      :solutions 2
                      :refused   #{}
                      :status    :complete}
            read     (fn [steps retract]
                       (alien-spec-reading relocatedFrom ufoAbductedFrom Bessie HomeField
                                           CxFarm edge steps retract))]
        (is (= expected (read premises nil)) (name edge))
        (is (= #{expected} (into #{} (map #(read % nil)) orders))
            (str (name edge) " arrival orders"))
        (doseq [p premises]
          (is (= (read (remove #{p} premises) nil) (read premises p))
              (str (name edge) " retracting " (name p))))))))

(tu/deftest-kb ^:slow every-arrival-order-offers-the-granted-genl-spec
  ;; All 120 orders, at both edge strengths.
  (one-spec-reading? spec-abduction-orders))

(tu/deftest-kb sampled-arrival-orders-offer-the-granted-genl-spec
  ;; The sampled twin: every tenth order, at both edge strengths.
  (one-spec-reading? (take-nth 10 spec-abduction-orders)))

;; ---- the abducibility check ----------------------------------------------

(tu/deftest-kb the-abducibility-check-refuses-and-reports-what-it-will-not-assume
  ;; The constraint-only reading, where the cat in a dog-only slot is a refusal; under
  ;; the entailing reading the slot derives `(dog_ N)`, a clash and not a refusal, so the
  ;; abducibility check admits the hypothesis as `assert` admits the sentence.
  (tu/without-entailing
   (doseq [[why setup]
           [["ungranted" (fn [_ _ _ _ _] nil)]
            ["a believed negation denies it"
             (fn [kb p n cx _]
               (grant kb p cx)
               (v/assert kb (list 'not (list p n)) cx {:strength :monotonic}))]
            ["a clash the hypothesis would form: a cat in a dog-only slot"
             (fn [kb p n cx [dog_ cat_]]
               (grant kb p cx)
               (v/assert kb (list 'genl dog_ 'thing) cx)
               (v/assert kb (list 'genl cat_ 'thing) cx)
               (v/assert kb (list 'disjoint dog_ cat_) cx)
               (v/assert kb (list cat_ n) cx)
               (v/assert kb (list 'arg p 1 dog_) cx))]]]
     (tu/with-terms [wabGoal wabPremise N dog_ cat_ CxTheory]
       (a-context kb CxTheory)
       (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
       (setup kb wabPremise N CxTheory [dog_ cat_])
       (let [r (v/abduce kb (list wabGoal N) CxTheory)]
         (is (empty? (:hypotheses r)) why)
         (is (empty? (:solutions r)) why)
         (is (= [(list wabPremise N)] (:refused r)) why)))))
  (testing "assert would refuse it: an argument no naming convention reads"
    (tu/with-terms [wabGoal wabPremise CxTheory]
      (wabd! kb wabGoal wabPremise CxTheory)
      (let [misnamed 'baby_Penguin
            r        (v/abduce kb (list wabGoal misnamed) CxTheory)]
        (is (= :naming (try (v/assert kb (list wabPremise misnamed) CxTheory) nil
                            (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (empty? (:hypotheses r)))
        (is (= [(list wabPremise misnamed)] (:refused r)))))))

(tu/deftest-kb an-open-goal-hypothesizes-nothing
  (tu/with-terms [wabGoal wabPremise CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (let [r (v/abduce kb (list wabGoal '?who) CxTheory)]
      (is (empty? (:hypotheses r)))
      (is (empty? (:solutions r)))
      (testing "the refusal names the open literal the search ran out on — the rule's own
                variable, since the goal's is bound to it"
        (is (= 1 (count (:refused r))))
        (let [[pred arg] (first (:refused r))]
          (is (= wabPremise pred))
          (is (str/starts-with? (name arg) "?")))))))

(tu/deftest-kb the-abducibility-check-reads-grants-and-denials-visible-from-the-asking-context
  (doseq [[what in-sibling before after]
          [["a grant" (fn [kb p _ cx _] (grant kb p cx)) empty? seq]
           ["a denial" (fn [kb p n cx asker]
                         (grant kb p asker)
                         (v/assert kb (list 'not (list p n)) cx {:strength :monotonic}))
            seq empty?]]]
    (tu/with-terms [wabGoal wabPremise N CxTheory CxSibling]
      (a-context kb CxTheory)
      (a-context kb CxSibling)
      (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) CxTheory)
      (in-sibling kb wabPremise N CxSibling CxTheory)
      (is (before (:hypotheses (v/abduce kb (list wabGoal N) CxTheory)))
          (str what " in a context the asker cannot see"))
      (v/assert kb (list 'genlCx CxTheory CxSibling) 'CxUniverse)
      (is (after (:hypotheses (v/abduce kb (list wabGoal N) CxTheory)))
          (str what " once the asker sees its context")))))

(tu/deftest-kb retracting-the-grant-withdraws-the-permission
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (is (seq (:hypotheses (v/abduce kb (list wabGoal N) CxTheory))))
    (v/retract! kb (v/handle-of kb (list 'abducible_predicate wabPremise) CxTheory))
    (is (empty? (:hypotheses (v/abduce kb (list wabGoal N) CxTheory))))))

(tu/deftest-kb the-decision-is-a-predicate-over-a-sentence
  (tu/with-terms [wabPremise N CxTheory]
    (a-context kb CxTheory)
    (is (not (abduce/abducible? kb (list wabPremise N) CxTheory)) "ungranted")
    (grant kb wabPremise CxTheory)
    (is (abduce/abducible? kb (list wabPremise N) CxTheory))
    (is (not (abduce/abducible? kb (list wabPremise '?x) CxTheory)) "open")
    (is (not (abduce/abducible? kb (list 'not (list wabPremise N)) CxTheory))
        "a negation's functor is `not`, which nothing grants")
    (is (not (abduce/abducible? kb N CxTheory)) "not a literal")
    (is (not (abduce/abducible? kb (list (list wabPremise N) N) CxTheory))
        "a compound in functor position names no predicate")))

;; ---- what a hypothesis is ------------------------------------------------

(tu/deftest-kb a-kept-hypothesis-is-an-ordinary-premise-in-the-scratch-context
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (let [r    (v/abduce kb (list wabGoal N) CxTheory {:keep? true})
          actx (:context r)
          h    (:handle (first (:hypotheses r)))
          c    (v/handle-of kb (list wabGoal N) actx)
          e    (v/handle-of kb (list 'genlCx actx CxTheory) 'CxUniverse)]
      (try
        (testing "a believed :default premise, justified by nothing"
          (is (integer? h))
          (is (v/believed? kb h))
          (is (v/premise? kb h))
          (is (= :default (v/defeat-class kb h)))
          (is (true? (:premise? (tu/why-root kb h))))
          (is (empty? (:support (tu/why-root kb h)))))
        (testing "its provenance says it was assumed, and for what"
          (let [pv (v/provenance kb h)]
            (is (true? (:abduced pv)))
            (is (= (list wabGoal N) (:abduced-for pv)))
            (is (= :vaelii.impl.abduce/hypothesis (:creator pv)))))
        (testing "the rule fired over it, placement put the conclusion in the scratch
                  context, and `why` names the hypothesis as its support"
          (is (v/believed? kb c))
          (is (false? (:premise? (tu/why-root kb c))))
          (is (some (fn [s] (some #(= (list wabPremise N) (:sentence %)) (:because s)))
                    (:support (tu/why-root kb c)))))
        (testing "nothing that existed before can see any of it"
          (is (nil? (v/handle-of kb (list wabPremise N) CxTheory)))
          (is (empty? (v/sentexes-matching kb (list wabGoal N) CxTheory))))
        (testing "the edge that makes the scratch context is :monotonic"
          (is (= :monotonic (v/defeat-class kb e))))
        (finally (v/abduce-discard! kb r))))))

(tu/deftest-kb a-monotonic-fact-defeats-a-hypothesis-through-the-ordinary-path
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (let [r (v/abduce kb (list wabGoal N) CxTheory {:keep? true})
          h (:handle (first (:hypotheses r)))
          c (v/handle-of kb (list wabGoal N) (:context r))]
      (try
        (is (v/believed? kb c))
        (let [no (v/assert kb (list 'not (list wabPremise N)) CxTheory
                           {:strength :monotonic})]
          (testing "the hypothesis is defeated, and what it licensed goes out with it"
            (is (= :defeated (:reason (v/why-not kb h))))
            (is (not (v/believed? kb c))))
          (testing "retract the fact and the assumption comes back"
            (v/retract! kb no)
            (is (v/believed? kb h))))
        (finally (v/abduce-discard! kb r))))))

;; ---- isolation and cleanup -----------------------------------------------

(tu/deftest-kb an-ignored-abduction-leaves-the-kb-as-it-found-it
  (doseq [base-default? [false true]]
    (tu/with-terms [wabGoal wabPremise wabQ N CxTheory]
      (wabd! kb wabGoal wabPremise CxTheory)
      (when base-default?
        ;; the hypothesis's consequence contradicts a base default: arbitration relabels
        ;; and deletes no record
        (v/assert kb (list wabQ N) CxTheory)
        (a-rule kb [(list wabPremise '?x)] (list 'not (list wabQ '?x)) CxTheory))
      (let [sx-before (tu/sentex-ids kb)
            jd-before (tu/justification-ids kb)
            in-before (v/believed kb sx-before)
            r         (v/abduce kb (list wabGoal N) CxTheory)]
        (is (seq (:hypotheses r)))
        (is (= sx-before (tu/sentex-ids kb)) (str base-default?))
        (is (= jd-before (tu/justification-ids kb)) (str base-default?))
        (is (= in-before (v/believed kb sx-before)) (str base-default?))))))

(tu/deftest-kb discarding-takes-the-consequences-and-every-edge-with-it
  (tu/with-terms [wabGoal wabPremise N CxTheory CxOther]
    (wabd! kb wabGoal wabPremise CxTheory)
    (a-context kb CxOther)
    (let [sx-before (tu/sentex-ids kb)
          r         (v/abduce kb (list wabGoal N) CxTheory {:keep? true})]
      (is (integer? (v/handle-of kb (list wabGoal N) (:context r))))
      (v/assert kb (list 'genlCx (:context r) CxOther) 'CxUniverse)
      (let [gone (v/abduce-discard! kb r)]
        (is (<= 3 (:removed-sentexes gone)) "hypothesis, conclusion, two edges")
        (is (= sx-before (tu/sentex-ids kb))))
      (testing "discarding twice is a no-op, not an error"
        (is (= {:removed-sentexes 0 :removed-justifications 0}
               (v/abduce-discard! kb r)))))))

(tu/deftest-kb a-keep-past-the-cap-is-refused-and-names-the-kept-contexts
  (tu/with-terms [wabGoal wabPremise A B C CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (with-redefs [abduce/max-kept 2]
      (let [a (v/abduce kb (list wabGoal A) CxTheory {:keep? true})
            b (v/abduce kb (list wabGoal B) CxTheory {:keep? true})]
        (try
          (let [sx-before (tu/sentex-ids kb)
                refusal   (try (v/abduce kb (list wabGoal C) CxTheory {:keep? true})
                               nil
                               (catch clojure.lang.ExceptionInfo e (ex-data e)))]
            (is (= :too-many-kept (:type refusal)))
            (is (= 2 (:max refusal)))
            (is (= (sort [(:context a) (:context b)]) (:contexts refusal)))
            (is (= sx-before (tu/sentex-ids kb)) "the refused call stored nothing"))
          (testing "a call that keeps nothing still runs at the cap"
            (is (seq (:hypotheses (v/abduce kb (list wabGoal C) CxTheory)))))
          (testing "discarding a kept context makes room for another"
            (v/abduce-discard! kb a)
            (v/abduce-discard! kb (v/abduce kb (list wabGoal C) CxTheory {:keep? true})))
          (finally (v/abduce-discard! kb a) (v/abduce-discard! kb b)))))))

(tu/deftest-kb a-throw-mid-search-still-tears-the-scratch-context-down
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (let [sx-before (tu/sentex-ids kb)
          ctxs      (set (v/contexts kb))]
      (is (thrown? RuntimeException
                   (with-redefs [res/prove (fn [& _] (throw (RuntimeException. "boom")))]
                     (v/abduce kb (list wabGoal N) CxTheory))))
      (is (= sx-before (tu/sentex-ids kb)))
      (is (= ctxs (set (v/contexts kb)))))))

(tu/deftest-kb a-hypothesis-cannot-block-a-base-rule-firing
  (tu/with-terms [wabTrigger wabConc wabBlock wabGoal N CxTheory]
    (a-context kb CxTheory)
    (v/assert kb (list 'exceptWhen (list wabBlock '?x)
                       (list 'set/forwardRule (list 'implies (list 'and (list wabTrigger '?x))
                                                    (list wabConc '?x))))
              CxTheory)
    (v/assert kb (list wabTrigger N) CxTheory)
    (let [c (v/handle-of kb (list wabConc N) CxTheory)]
      (is (integer? c))
      ;; the hypothesis is the literal the base rule's exception asks about
      (grant kb wabBlock CxTheory)
      (a-rule kb [(list wabBlock '?x)] (list wabGoal '?x) CxTheory)
      (let [r (v/abduce kb (list wabGoal N) CxTheory {:keep? true})]
        (try
          (is (= #{(list wabBlock N)} (sentences r)))
          (testing "the exception is evaluated in the base conclusion's placement context,
                    which cannot see into the scratch one: same handle, still believed"
            (is (= c (v/handle-of kb (list wabConc N) CxTheory)))
            (is (v/believed? kb c)))
          (finally (v/abduce-discard! kb r)))))))

;; ---- the search ----------------------------------------------------------

(tu/deftest-kb a-conjunction-is-assumed-round-by-round-up-to-the-cap
  (tu/with-terms [wabGoal wabP wabQ wabR N CxTheory]
    (a-context kb CxTheory)
    (run! #(grant kb % CxTheory) [wabP wabQ wabR])
    (a-rule kb [(list wabP '?x) (list wabQ '?x) (list wabR '?x)] (list wabGoal '?x) CxTheory)
    (testing "each round reaches one conjunct further than the last"
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (= #{(list wabP N) (list wabQ N) (list wabR N)} (sentences r)))
        (is (seq (:solutions r)))
        (is (= :complete (:status r)))))
    (testing "the cap stops it, says so, and does not report the unminted as refused"
      (let [r (v/abduce kb (list wabGoal N) CxTheory {:max-hypotheses 2})]
        (is (= 2 (count (:hypotheses r))))
        (is (empty? (:solutions r)))
        (is (= :capped (:status r)))
        (is (empty? (:refused r)))))
    (testing "a nil cap is no bound"
      (let [r (v/abduce kb (list wabGoal N) CxTheory {:max-hypotheses nil})]
        (is (= 3 (count (:hypotheses r))))
        (is (= :complete (:status r)))))))

(tu/deftest-kb the-hypothesis-set-is-irredundant
  (tu/with-terms [wabGoal wabP wabQ wabR N CxTheory]
    (a-context kb CxTheory)
    (grant kb wabP CxTheory)
    (grant kb wabQ CxTheory)
    (doseq [p [wabP wabQ wabR]]
      (a-rule kb [(list p '?x)] (list wabGoal '?x) CxTheory))
    (testing "both granted routes are assumed, then the first in content order is dropped;
              the solutions are the survivor's, and nothing is refused once one is proved"
      (let [r (v/abduce kb (list wabGoal N) CxTheory)]
        (is (= #{(list wabQ N)} (sentences r)))
        (is (= 2 (count (:solutions r))))
        (is (= [] (:refused r)))
        (is (= :complete (:status r)))))
    (testing "a cap that left a candidate unminted reports :capped though the goal follows"
      (let [r (v/abduce kb (list wabGoal N) CxTheory {:max-hypotheses 1})]
        (is (= #{(list wabP N)} (sentences r)))
        (is (seq (:solutions r)))
        (is (= :capped (:status r)))))))

(tu/deftest-kb a-goal-that-already-follows-assumes-nothing
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (v/assert kb (list wabPremise N) CxTheory)
    (let [r (v/abduce kb (list wabGoal N) CxTheory)]
      (is (empty? (:hypotheses r)))
      (is (seq (:solutions r)))
      (is (= :complete (:status r))))))

(tu/deftest-kb abducing-the-same-goal-twice-uses-two-scratch-contexts
  (tu/with-terms [wabGoal wabPremise N CxTheory]
    (wabd! kb wabGoal wabPremise CxTheory)
    (let [r1 (v/abduce kb (list wabGoal N) CxTheory)
          r2 (v/abduce kb (list wabGoal N) CxTheory)]
      (is (= #{(list wabPremise N)} (sentences r1) (sentences r2)))
      (is (not= (:context r1) (:context r2)))
      (is (zero? (v/count-in-context kb (:context r1))))
      (is (zero? (v/count-in-context kb (:context r2)))))))

(tu/deftest-kb the-depth-cap-bounds-where-a-dead-end-may-be-assumed
  (tu/with-terms [wabGoal wabMid wabPremise N CxTheory]
    (wabd! kb wabMid wabPremise CxTheory)
    (a-rule kb [(list wabMid '?x)] (list wabGoal '?x) CxTheory)
    ;; the dead end is two rule expansions deep; nil is no bound
    (doseq [[opts found?] [[{:max-depth 1} false] [{:max-depth 2} true]
                           [{:max-depth nil} true] [{} true]]]
      (let [r (v/abduce kb (list wabGoal N) CxTheory opts)]
        (if found?
          (is (= #{(list wabPremise N)} (sentences r)) (pr-str opts))
          (is (= [(list wabPremise N)] (:refused r)) (pr-str opts)))))))

(tu/deftest-kb a-branch-the-loop-guard-cuts-is-not-a-dead-end
  (tu/with-terms [wabP wabQ N CxTheory]
    (wabd! kb wabP wabQ CxTheory)
    (wabd! kb wabQ wabP CxTheory)
    ;; (wabP N) → (wabQ N) → (wabP N) is cut, and every goal on the path had a rule
    (let [r (v/abduce kb (list wabP N) CxTheory)]
      (is (empty? (:hypotheses r)))
      (is (empty? (:refused r)))
      (is (= :complete (:status r))))))

;; ---- the call ------------------------------------------------------------

(tu/deftest-kb a-variable-context-is-refused
  (tu/with-terms [wabGoal N]
    (is (= :not-ground (try (v/abduce kb (list wabGoal N) '?ctx) nil
                            (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))))

(tu/deftest-kb a-conjunctive-goal-abduces-across-its-conjuncts
  (tu/with-terms [wabP wabQ N CxTheory]
    (a-context kb CxTheory)
    (grant kb wabP CxTheory)
    (grant kb wabQ CxTheory)
    (let [r (v/abduce kb [(list wabP N) (list wabQ N)] CxTheory)]
      (is (= #{(list wabP N) (list wabQ N)} (sentences r)))
      (is (seq (:solutions r))))))

(tu/deftest-kb the-context-defaults-to-universe
  (tu/with-terms [wabGoal wabPremise N]
    (grant kb wabPremise 'CxUniverse)
    (a-rule kb [(list wabPremise '?x)] (list wabGoal '?x) 'CxUniverse)
    (let [r (v/abduce kb (list wabGoal N))]
      (is (= #{(list wabPremise N)} (sentences r)))
      (is (seq (:solutions r))))))

(tu/deftest-kb an-abduce-option-nothing-reads-is-refused
  ;; a misspelt :keep? would tear down the scratch context the caller meant to keep
  (tu/with-terms [pp Aa CxAb]
    (doseq [opts [{:max-hypothesis 2} {:keep true} {:max-dpeth 3}]]
      (let [e (try (v/abduce kb (list pp Aa) CxAb opts) nil
                   (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :unknown-option (:type e)) (pr-str opts))))))
