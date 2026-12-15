;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.order-independence-test
  "The engine-wide invariant: the same knowledge, given in any order, yields the same
  beliefs (docs/nmtms.md, \"Order independence\").

  Each test enumerates every permutation of a scenario's assertions and demands one
  distinct outcome, compared as a whole `observe` map rather than a boolean per
  ordering, so a flipped winner shows as a second outcome.  These tests are the
  regression net for the region-local relabelling in `vaelii.impl.jtms`, which is
  legitimate only while it agrees with the global fixpoint.

  A Nixon diamond (two rules concluding `P` and `not P`, neither naming the other's
  case) is a represented dilemma: both sides stay believed and `contradictions` reports
  the pair once (docs/exceptions.md, \"What surfaces where\").  `observe` includes the
  dilemma count so a report that appears under some orderings only, or counts a pair
  twice, fails the test."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [vaelii.core :as v]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.journal :as journal]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.quality :as quality]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(defn- interleavings
  "Every linear extension of `chains`: each chain keeps its own op order and the chains
  interleave freely.  A chain of one is an op with no constraint, so a flat permutation
  is the all-singletons case.  A chain expresses a `retract!` that must follow the
  assertion allocating its handle, without merging the pair into one op and removing
  the interleaving the test is about.  Chains of 3, 1 and 1 give 5!/3!1!1! = 20."
  [chains]
  (let [chains (into [] (remove empty?) chains)]
    (if (empty? chains)
      (list ())
      (for [i    (range (count chains))
            tail (interleavings (update chains i rest))]
        (cons (first (nth chains i)) tail)))))

(defn permutations
  "Every ordering of `coll` — the `interleavings` of ops that constrain one another not
  at all."
  [coll]
  (interleavings (mapv vector coll)))

;; Cap for the sampled check, used by scenarios whose every ordering costs seconds (the
;; derived-edge tests, which recompute the genlCx closure, ~2 s an ordering; the 720-ordering
;; permuting-mark tests, 2-4 s in all, which keep a ^:slow twin walking all of them).  The
;; rest cost ~1 ms an ordering and walk every one.  Raise the cap, or drop it at the call
;; site, for an exhaustive audit.
(def ^:private ordering-sample 16)

(defn- sampled-orderings
  "Up to `n` of `orderings`: the first and last (the given order and its reverse, which a
  relabelling is likeliest to split on), then a fixed-seed spread of the rest.  All of
  them when there are `n` or fewer."
  [n orderings]
  (let [v (vec orderings)]
    (if (<= (count v) n)
      v
      (into [(first v) (peek v)]
            (take (- n 2) (tu/shuffled 42 (subvec v 1 (dec (count v)))))))))

(defn- default-rule [antes conseq]
  (list 'set/defaultRule (list 'set/forwardRule (list 'implies (cons 'and antes) conseq))))

(defn- run-ops
  "Apply `ops` to a freshly cleared KB and return `observe`'s reading of it, after
  checking the justification verdicts against belief over the handles the ops left IN, at
  each of their contexts (`tu/verdict-violations`).  `build` makes the KB, `tu/fresh`
  unless given (`tu/empty-kb` for a rule-free one)."
  ([ops observe] (run-ops ops observe tu/fresh))
  ([ops observe build]
   (let [kb     (build)
         tms    (reasoning/tms kb)
         before (set (jtms/in-datums tms))]
     (doseq [op ops] (op kb))
     (let [hs (into [] (remove before) (jtms/in-datums tms))]
       (is (= [] (tu/verdict-violations kb hs (into #{} (keep #(:context (v/sentex kb %))) hs)))))
     (observe kb))))

(defn- outcome-census
  "The distinct outcomes over `orderings`, each mapped to how many produced it (`:n`) and
  the index of the first that did (`:at`).  A sixteen-against-four split names the defective
  side, which a bare set of readings does not.  `interleavings` is deterministic, so the
  index reproduces the ordering.  `build` makes each KB, as in `run-ops`."
  ([orderings observe] (outcome-census orderings observe tu/fresh))
  ([orderings observe build]
   (reduce (fn [acc [i o]]
             (if (contains? acc o)
               (update-in acc [o :n] inc)
               (assoc acc o {:n 1 :at i})))
           {}
           (map-indexed (fn [i ops] [i (run-ops ops observe build)]) orderings))))

(def ^:private census-lines
  "How many outcomes a failure prints in full; an `observe` reading something
  arrival-ordered makes every ordering its own outcome."
  6)

(defn- census-report
  "A census as failure text, one line per outcome, earliest first."
  [census]
  (let [ranked (sort-by (comp :at val) census)]
    (str (apply str (for [[o {:keys [n at]}] (take census-lines ranked)]
                      (str "\n  " n "x (first at #" at ") " (pr-str o))))
         (when (> (count ranked) census-lines)
           (str "\n  ... and " (- (count ranked) census-lines) " more outcome(s)")))))

(defn- outcomes
  "The set of distinct outcomes over the given `orderings`."
  [orderings observe]
  (set (keys (outcome-census orderings observe))))

(defn- one-outcome-under!
  "Assert that every linear extension of `chains` agrees, and return the single outcome.
  `one-outcome!` is this with every op its own chain; use this form when an op depends on
  an earlier one.  `cap` samples as in `one-outcome!`; `build` makes each KB, as in
  `run-ops`."
  ([label chains observe] (one-outcome-under! label chains observe nil))
  ([label chains observe cap] (one-outcome-under! label chains observe cap tu/fresh))
  ([label chains observe cap build]
   (let [all    (interleavings chains)
         walked (cond->> all cap (sampled-orderings cap))
         census (outcome-census walked observe build)]
     (is (= 1 (count census))
         (str label ": " (count census) " distinct outcomes across " (count walked)
              (when cap (str " sampled of " (count all))) " orderings —"
              (census-report census)))
     (key (first (sort-by (comp :at val) census))))))

(defn- one-outcome!
  "Assert that every ordering of `ops` agrees, and return the single outcome.  With a
  `cap`, walk a deterministic sample of that many orderings (see `ordering-sample`).
  Ops that constrain one another belong in `one-outcome-under!`."
  ([label ops observe] (one-outcome! label ops observe nil))
  ([label ops observe cap]
   (one-outcome-under! label (mapv vector ops) observe cap)))

(defn- one-outcome-necessarily!
  "Assert order-independence over `ops` as `one-outcome!` does, and that every op is
  necessary: dropping any one op (the rest in the given order) changes the reading.
  Return the single outcome.  An op that moves no field of the reading passes
  `one-outcome!` and leaves the scenario not testing it; a reproduced outcome is a reason
  to enrich `observe` before dropping the op.  A pass is conclusive, since a redundant op
  reproduces the outcome in the given order too.  A flag holds for the given order only: the
  N-1 subset may itself be order-dependent, so confirm all-order inertness before trimming.
  Flat ops only."
  ([label ops observe] (one-outcome-necessarily! label ops observe nil))
  ([label ops observe cap]
   (let [ops       (vec ops)
         outcome   (one-outcome! label ops observe cap)
         redundant (into []
                         (keep (fn [i]
                                 (when (= outcome
                                          (run-ops (into (subvec ops 0 i)
                                                         (subvec ops (inc i)))
                                                   observe))
                                   i)))
                         (range (count ops)))]
     (is (empty? redundant)
         (str label ": every op must be necessary, but removing op(s) " (pr-str redundant)
              " left the reading unchanged — a KB that never received them reads it too, so"
              " the scenario does not test their presence.\n  outcome: " (pr-str outcome)))
     outcome)))

;; ---- defaults and their exceptions --------------------------------------

(deftest penguin-cascade-is-order-independent
  ;; 5 assertions, 120 orderings. The default may fire before or after the KB learns
  ;; Tweety is a penguin, before or after it learns penguins are birds at all.
  ;;
  ;; `one-outcome-necessarily!`, so every one of the five is required for the reading and
  ;; not only agreed upon by the orderings.  The `:tweety-is-bird` field is why
  ;; `(genl penguin bird)` is among them: without it Tweety is not a bird, the flight
  ;; default never applies, and `(flies Tweety)` is absent for that reason instead of the
  ;; intended one — an outcome a `:tweety-flies` reading alone cannot tell from the
  ;; exception defeating the default, so the edge would drop with the reading unchanged.
  ;; With the inherited membership in the reading, the edge moves it and is necessary.
  (let [ops [#(v/assert % (default-rule '[(bird ?x)] '(flies ?x)) 'CxUniverse)
             #(v/assert-rule % '[(penguin ?x)] '(not (flies ?x)) 'CxUniverse {:direction :forward})
             #(v/assert % '(genl penguin bird) 'CxUniverse)
             ;; Known-true: a bare rule confers :monotonic and is capped by its weakest
             ;; antecedent, so over this premise the exception concludes :monotonic and
             ;; out-ranks the :default flight rule.  Over a :default premise both sides
             ;; would tie at :default and the pair would be a represented dilemma.
             #(v/assert % '(penguin Tweety) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(bird Robin) 'CxUniverse)]
        observe (fn [kb]
                  {:tweety-flies (boolean (seq (v/sentexes-matching kb '(flies Tweety) 'CxUniverse)))
                   :tweety-grounded (boolean (seq (v/sentexes-matching kb '(not (flies Tweety)) 'CxUniverse)))
                   :tweety-is-bird (v/isa? kb 'Tweety 'bird)
                   :robin-flies (boolean (seq (v/sentexes-matching kb '(flies Robin) 'CxUniverse)))
                   :conflicts (count (v/conflicts kb))})
        result (one-outcome-necessarily! "penguin cascade" ops observe)]
    (testing "and the one outcome is the common-sense one"
      (is (false? (:tweety-flies result)))
      (is (true? (:tweety-grounded result)))
      (is (true? (:tweety-is-bird result)))             ; the edge places the penguin under bird
      (is (true? (:robin-flies result)))                ; the exception is not contagious
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest exceptwhen-is-order-independent
  ;; The exception is a belief-following meta-sentex split off from the rule, so the
  ;; exceptWhen may arrive before its facts (blocking the firing at derive time) or
  ;; after them (sweeping a conclusion that already fired).  Both must settle to the
  ;; same belief, forward *and* backward — the whole point of the block/sweep machinery
  ;; being order-independent.  24 orderings.
  ;;
  ;; The `:tweety-is-bird` field is why `(bird Tweety)` is necessary: without it Tweety is
  ;; not a bird, the rule never applies, and `(flies Tweety)` is absent for that reason
  ;; instead of the exception blocking it — an outcome a flight-only reading cannot tell
  ;; from the block, so the fact would drop with the reading unchanged.
  (let [ops [#(v/assert % '(exceptWhen (penguin ?x)
                                       (set/defaultRule (set/forwardRule (implies (and (bird ?x)) (flies ?x)))))
                        'CxUniverse {:direction :forward})
             #(v/assert % '(penguin Tweety) 'CxUniverse)
             #(v/assert % '(bird Tweety) 'CxUniverse)
             #(v/assert % '(bird Robin) 'CxUniverse)]
        observe (fn [kb]
                  {:tweety-query (boolean (seq (v/sentexes-matching kb '(flies Tweety) 'CxUniverse)))
                   :tweety-ask   (v/ask? kb '(flies Tweety) 'CxUniverse)
                   :tweety-is-bird (v/isa? kb 'Tweety 'bird)
                   :robin-query  (boolean (seq (v/sentexes-matching kb '(flies Robin) 'CxUniverse)))
                   :conflicts    (count (v/conflicts kb))})
        result (one-outcome-necessarily! "exceptWhen" ops observe)]
    (testing "the excepted binding never flies, forward or backward; the other does"
      (is (false? (:tweety-query result)))
      (is (false? (:tweety-ask result)))
      (is (true? (:tweety-is-bird result)))             ; the blocked rule's premise stands
      (is (true? (:robin-query result)))
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest two-independent-exceptions-are-order-independent
  ;; Two exceptWhens on the *same* rule (block-if-either), asserted separately, amend
  ;; the one rule.  Every ordering of the two exceptions, the two triggers, and the
  ;; plain fact must ground each excepted bird and let the plain one fly.  6 items would
  ;; be 720 orderings; a diverse handful covers the interesting ones (exceptions before
  ;; and after their triggers, interleaved) without the runtime.
  (doseq [order [[:r1 :r2 :fp :tp :fo :to :fr]
                 [:fp :fo :fr :tp :to :r1 :r2]
                 [:r1 :fp :tp :r2 :fo :to :fr]
                 [:fr :tp :r2 :fo :fp :r1 :to]
                 [:tp :to :fr :fp :fo :r2 :r1]]]
    (let [kb (tu/fresh)
          op {:r1 #(v/assert kb '(exceptWhen (penguin ?x)
                                             (set/defaultRule (set/forwardRule (implies (and (bird ?x)) (flies ?x)))))
                             'CxUniverse)
              :r2 #(v/assert kb '(exceptWhen (ostrich ?x)
                                             (set/defaultRule (set/forwardRule (implies (and (bird ?x)) (flies ?x)))))
                             'CxUniverse)
              :fp #(v/assert kb '(bird Pengu) 'CxUniverse)
              :tp #(v/assert kb '(penguin Pengu) 'CxUniverse)
              :fo #(v/assert kb '(bird Ostri) 'CxUniverse)
              :to #(v/assert kb '(ostrich Ostri) 'CxUniverse)
              :fr #(v/assert kb '(bird Robby) 'CxUniverse)}]
      (doseq [k order] ((op k)))
      (is (empty? (v/sentexes-matching kb '(flies Pengu) 'CxUniverse)) (str order " penguin flies"))
      (is (empty? (v/sentexes-matching kb '(flies Ostri) 'CxUniverse)) (str order " ostrich flies"))
      (is (seq (v/sentexes-matching kb '(flies Robby) 'CxUniverse)) (str order " robin grounded"))
      (tu/clear-kb! kb))))

(deftest a-default-feeding-a-bare-rule-is-order-independent
  ;; The downstream conclusion (can_travel) must track the defeat of its antecedent
  ;; whichever order the pieces arrive in.
  ;;
  ;; Robin is a plain bird with no exception, so the default flies it and the travel rule
  ;; carries it: the positive control that makes the default (op 0) and the travel rule
  ;; (op 1) necessary, and the one place `can_travel`'s forward direction is exercised in
  ;; this file.  `:tweety-is-bird` makes `(genl penguin bird)` necessary for the same reason
  ;; as `penguin-cascade` — without it Tweety is grounded for not being a bird rather than
  ;; for the exception defeating the default.  With Robin and that field every op is
  ;; necessary, so this runs under `one-outcome-necessarily!`.  6 assertions, 720 orderings.
  (let [ops [#(v/assert % (default-rule '[(bird ?x)] '(flies ?x)) 'CxUniverse)
             #(v/assert-rule % '[(flies ?x)] '(can_travel ?x) 'CxUniverse {:direction :forward})
             #(v/assert-rule % '[(penguin ?x)] '(not (flies ?x)) 'CxUniverse {:direction :forward})
             #(v/assert % '(genl penguin bird) 'CxUniverse)
             ;; known-true, so the exception concludes :monotonic and defeats the default
             #(v/assert % '(penguin Tweety) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(bird Robin) 'CxUniverse)]
        observe (fn [kb]
                  {:flies (boolean (seq (v/sentexes-matching kb '(flies Tweety) 'CxUniverse)))
                   :travels (boolean (seq (v/sentexes-matching kb '(can_travel Tweety) 'CxUniverse)))
                   :tweety-is-bird (v/isa? kb 'Tweety 'bird)
                   :robin-flies (boolean (seq (v/sentexes-matching kb '(flies Robin) 'CxUniverse)))
                   :robin-travels (boolean (seq (v/sentexes-matching kb '(can_travel Robin) 'CxUniverse)))})
        result (one-outcome-necessarily! "default feeding a bare rule" ops observe)]
    (testing "a defeated antecedent withdraws the conclusion built on it"
      (is (false? (:flies result)))
      (is (false? (:travels result))))
    (testing "while the plain bird flies and travels — the rules do fire when nothing defeats them"
      (is (true? (:tweety-is-bird result)))
      (is (true? (:robin-flies result)))
      (is (true? (:robin-travels result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-rule-joined-to-a-growing-transitive-extent-is-order-independent
  ;; The closure of a user-declared `transitive` predicate is answered by a prover and
  ;; never stored, so a rule joined to it reaches a closure pair only from its other
  ;; antecedent's trigger, and nothing re-fires that trigger when a later link extends the
  ;; closure.
  ;;
  ;;   (does A1 E0)  (causes E0 E1)  (causes E1 E2)  (does A0 E1)
  ;;
  ;; `(responsibleFor A1 E2)` needs `(does A1 E0)` joined to `(causes E0 E2)`, which exists
  ;; only once both links are in.  `special/transitive-seeds` re-drives the join
  ;; (docs/inference.md).  Two `does` facts, because a single one is reached by the
  ;; surviving trigger in every order and the split does not show.
  (let [ops [#(v/assert % '(does A1 E0) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(does A0 E1) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(causes E0 E1) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(causes E1 E2) 'CxUniverse {:strength :monotonic})]
        observe (fn [kb]
                  {:responsible (set (map :sentence
                                          (v/sentexes-matching kb '(responsibleFor ?a ?e)
                                                               'CxUniverse)))})
        result (one-outcome-under!
                "a rule joined to a growing transitive extent"
                (into [[#(v/assert % '(transitive causes) 'CxUniverse {:strength :monotonic})
                        #(v/assert-rule % '[(does ?a ?act) (causes ?act ?e)]
                                        '(responsibleFor ?a ?e) 'CxUniverse {:direction :forward})]]
                      (mapv vector ops))
                observe
                ordering-sample)]
    (testing "the agent reaches every event its action causes, however the links arrived"
      (is (= '#{(responsibleFor A1 E1)
                (responsibleFor A1 E2)
                (responsibleFor A0 E2)}
             (:responsible result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-rule-over-a-growing-prover-extent-is-order-independent
  ;; The antecedent `(causes ?act ?e)` is answered by the transitivity prover, so its
  ;; extent grows as each link arrives.  Four assertions, 24 orderings; the outcome is the
  ;; three conclusions the closure supports.  The long-chain twin of
  ;; `a-rule-joined-to-a-growing-transitive-extent-…` (three links instead of two agents).
  ;; `special/transitive-seeds` re-drives the join (docs/inference.md); neither test forces
  ;; the cost ranking on, because completeness here is the chainer's and not the estimator's.
  (let [ops [#(v/assert % '(transitive causes) 'CxUniverse {:strength :monotonic})
             #(v/assert-rule % '[(does ?a ?act) (causes ?act ?e)]
                             '(responsibleFor ?a ?e) 'CxUniverse {:direction :forward})
             #(v/assert % '(does FoxO Flatter) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(causes Flatter Sings) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(causes Sings Falls) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(causes Falls GetsCheese) 'CxUniverse {:strength :monotonic})]
        observe (fn [kb]
                  {:responsible (set (map :sentence
                                          (v/sentexes-matching kb '(responsibleFor ?a ?e)
                                                               'CxUniverse)))})
        ;; 720 orderings, sampled: the split this guards against is a majority of them,
        ;; so a deterministic spread finds it at a fraction of the walk (`ordering-sample`
        ;; above says why sampling is the norm here).
        result (one-outcome-necessarily! "a rule over a growing prover extent" ops observe 120)]
    (testing "every link of the causal chain is one the agent is responsible for"
      (is (= '#{(responsibleFor FoxO Sings)
                (responsibleFor FoxO Falls)
                (responsibleFor FoxO GetsCheese)}
             (:responsible result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-rule-over-a-genl-closure-a-cover-extends-is-order-independent
  (let [ops [#(v/assert-rule % '[(oc_mem ?x) (genl ?x oc_top)] '(oc_out ?x) 'CxUniverse
                             {:direction :forward})
             #(v/assert % '(genl oc_mid oc_top) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(genl oc_a1 oc_a) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(oc_mem oc_a1) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(oc_mem oc_b) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(partition oc_mid oc_a oc_b) 'CxUniverse {:strength :monotonic})]
        observe (fn [kb]
                  {:out (set (map :sentence (v/sentexes-matching kb '(oc_out ?x) 'CxUniverse)))})
        result  (one-outcome! "a rule over a genl closure a cover extends" ops observe
                              ordering-sample)]
    (testing "a member below a part concludes oc_out, the cover arriving first or last"
      (is (= '#{(oc_out oc_a1) (oc_out oc_b)} (:out result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-re-assert-never-downgrades-a-premises-class
  ;; A re-assert with no `:strength` states nothing about the class, so it must not
  ;; downgrade the known-true mark: asserted monotonic, re-asserted bare, then met by a
  ;; known-true negation, the original stays an irreducible pair, as without the re-assert.
  ;; Six orderings, one outcome.
  ;;
  ;; `one-outcome!`, not `one-outcome-necessarily!`: the bare re-assert (op 1) is a no-op by
  ;; design, so a leave-one-out check would forbid it.  The narrowing a re-assert cannot do
  ;; is checked by the retract-and-re-assert block below.
  (let [ops [#(v/assert % '(flies Tweety) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(flies Tweety) 'CxUniverse)
             #(v/assert % '(not (flies Tweety)) 'CxUniverse {:strength :monotonic})]
        observe (fn [kb]
                  (let [pos (v/handle-of kb '(flies Tweety) 'CxUniverse)
                        neg (v/handle-of kb '(not (flies Tweety)) 'CxUniverse)]
                    {:flies       (v/believed? kb pos)
                     :not-flies   (v/believed? kb neg)
                     :flies-class (v/defeat-class kb pos)
                     :conflicts   (count (v/conflicts kb))}))
        result (one-outcome! "a bare re-assert of monotonic content" ops observe)]
    (testing "the bare re-assert leaves the known-true mark where it found it"
      (is (= :monotonic (:flies-class result))))
    (testing "so the pair is the irreducible clash it is without the re-assert"
      (is (true? (:flies result)))
      (is (true? (:not-flies result)))
      (is (= 1 (:conflicts result))))
    (testing "and narrowing a class is still retract! and re-assert"
      (let [kb (tu/fresh)
            h  (v/assert kb '(flies Tweety) 'CxUniverse {:strength :monotonic})]
        (v/retract! kb h)
        (is (= :default (v/defeat-class kb (v/assert kb '(flies Tweety) 'CxUniverse)))
            "a retraction takes the class with it, leaving none to inherit")))
    (tu/clear-kb! (tu/test-kb))))

;; ---- a block condition asked over a merged term -------------------------

(defn- blocked-observe
  "The reading a block-condition scenario is judged by: every conclusion the KB holds on
  `seen`, the backward entry point's answer for each of `subjects`, whether the scenario's
  `merge-pair` did merge, and the clash report.  The stored sentences alone would not
  separate a conclusion that was never drawn from one drawn and then swept under a name
  nobody asks about, and `:merged` is why a scenario named for a merged term does not pass
  with the merge a no-op."
  [seen subjects merge-pair]
  (fn [kb]
    {:seen      (set (map :sentence (v/sentexes-matching kb (list seen '?x) '?c)))
     :asked     (mapv #(v/ask? kb (list seen %) 'CxUniverse) subjects)
     :merged    (apply v/same-class? kb merge-pair)
     :conflicts (count (v/conflicts kb))}))

(deftest a-block-condition-over-a-merged-term-is-order-independent
  ;; A block condition is decided at derive time from the firing's raw bindings, again
  ;; from a trigger, and again off a refusal record.  A merge can retire the spelling the
  ;; binding or the conjunct's own constant is written in, a goal under a retired spelling
  ;; comes back empty, and an empty block condition reads as not excepted: 6 of 24
  ;; orderings for a retired binding, 12 of 24 for a retired conjunct constant.
  ;;
  ;; `except_recheck_test/every-arrival-order-of-a-merge-reaches-one-belief` walks the same
  ;; shapes over stored sentences; this reads the backward entry point and the clash report.
  ;;
  ;; `one-outcome!`, not `one-outcome-necessarily!`: the rule and the mark stay redundant for
  ;; the blocked absence (dropping either leaves `:seen` empty).  The block's positive
  ;; necessity is the sibling in `except_recheck_test`.
  (testing "the firing's own binding is the retired spelling"
    ;; `(qmark QOne)` binds `?x` to a term the merge retires, and the exception has to be
    ;; asked under the representative wherever in the order the merge lands.
    (let [ops [#(v/assert % '(exceptWhen (qskip ?x)
                                         (set/defaultRule (set/forwardRule (implies (and (qmark ?x)) (qseen ?x)))))
                          'CxUniverse {:direction :forward})
               #(v/assert % '(qmark QOne) 'CxUniverse)
               #(v/assert % '(rewriteOf QTwo QOne) 'CxUniverse)
               #(v/assert % '(qskip QOne) 'CxUniverse)]
          result (one-outcome! "a merged binding" ops
                               (blocked-observe 'qseen '[QOne QTwo] '[QOne QTwo]))]
      (is (= {:seen #{} :asked [false false] :merged true :conflicts 0} result)
          "the excepted binding concludes nothing under either spelling, forward or backward")))
  (testing "the exception conjunct's own constant is the retired spelling"
    ;; Nothing the firing binds has merged: what moved is a term the *rule* was written
    ;; with, and the stored condition names `COne` as written.
    (let [ops [#(v/assert % '(exceptWhen (cskip COne)
                                         (set/defaultRule (set/forwardRule (implies (and (cmark ?x)) (cseen ?x)))))
                          'CxUniverse {:direction :forward})
               #(v/assert % '(cmark CBase) 'CxUniverse)
               #(v/assert % '(rewriteOf CTwo COne) 'CxUniverse)
               #(v/assert % '(cskip CTwo) 'CxUniverse)]
          result (one-outcome! "a merged conjunct constant" ops
                               (blocked-observe 'cseen '[CBase] '[COne CTwo]))]
      (is (= {:seen #{} :asked [false] :merged true :conflicts 0} result)
          "a conjunct naming a retired term is asked under the representative that answers")))
  (tu/clear-kb! (tu/test-kb)))

(deftest naf-over-a-merged-term-is-order-independent
  ;; The polarity where the wrong answer is unsound: an `(unknown S)` inner query under a
  ;; retired spelling is answered absent about a term the KB answers under its
  ;; representative, so the rule concludes where it must not.  All 24 orderings drew the
  ;; conclusion.
  ;;
  ;; `one-outcome!`, not `one-outcome-necessarily!`: the rule and the `nmark` fact stay
  ;; redundant for the sound absence.  The positive case (the rule fires when it soundly
  ;; may) is `naf_test`'s.
  (let [ops [#(v/assert % '(set/defaultRule
                            (set/forwardRule (implies (and (nmark ?x) (unknown (nskip ?x))) (nseen ?x))))
                        'CxUniverse {:direction :forward})
             #(v/assert % '(nmark NOne) 'CxUniverse)
             #(v/assert % '(rewriteOf NTwo NOne) 'CxUniverse)
             #(v/assert % '(nskip NOne) 'CxUniverse)]
        result (one-outcome! "naf over a merged term" ops
                             (blocked-observe 'nseen '[NOne NTwo] '[NOne NTwo]))]
    (testing "a term with an answer under its representative is not absent"
      (is (= {:seen #{} :asked [false false] :merged true :conflicts 0} result))))
  (tu/clear-kb! (tu/test-kb)))

;; ---- the represented dilemma --------------------------------------------

(deftest nixon-diamond-is-the-same-dilemma-every-time
  ;; Two equally-specific defaults collide with no strength and no specificity to
  ;; separate them, and neither rule names the other's case. The engine declines to
  ;; decide that: both sides stay believed and the pair is reported by
  ;; `contradictions`. The whole reading must not vary with typing order —
  ;; which sides are believed, that neither was defeated, and that exactly one dilemma
  ;; is reported.
  (let [ops [#(v/assert % (default-rule '[(quaker ?x)] '(pacifist ?x)) 'CxUniverse)
             #(v/assert % (default-rule '[(republican ?x)] '(not (pacifist ?x))) 'CxUniverse)
             #(v/assert % '(quaker Nixon) 'CxUniverse)
             #(v/assert % '(republican Nixon) 'CxUniverse)]
        observe (fn [kb]
                  (let [pos (v/handle-of kb '(pacifist Nixon) 'CxUniverse)
                        neg (v/handle-of kb '(not (pacifist Nixon)) 'CxUniverse)]
                    {:pacifist (boolean (seq (v/sentexes-matching kb '(pacifist Nixon) 'CxUniverse)))
                     :not-pacifist (boolean (seq (v/sentexes-matching kb '(not (pacifist Nixon)) 'CxUniverse)))
                     ;; the defeat-classes, not the handles: handles are allocated in
                     ;; assertion order, so putting one in the reading would make every
                     ;; ordering differ for a reason that is not about belief.  Keyed
                     ;; positive-then-negative, so a defeated or missing side reads as
                     ;; nil in its own slot rather than vanishing into a set.
                     :classes [(v/defeat-class kb pos) (v/defeat-class kb neg)]
                     :contradictions (count (v/contradictions kb))
                     :conflicts (count (v/conflicts kb))}))
        result (one-outcome-necessarily! "nixon diamond" ops observe)]
    (testing "both sides are believed — the dilemma is represented, not decided"
      (is (true? (:pacifist result)))
      (is (true? (:not-pacifist result))))
    (testing "and neither was defeated — both still stand at :default"
      (is (= [:default :default] (:classes result))))
    (testing "the pair is reported once as a dilemma, not as a conflict"
      (is (= 1 (:contradictions result)))
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest the-reported-lists-are-content-ordered-not-arrival-ordered
  ;; The count being stable is not enough: `clashes/ranked`, called by `conflicts`,
  ;; `contradictions` and `preview`'s `:contradictions`, is what makes each list an answer
  ;; about the knowledge, since `settle` stores both readings in arrival order.  These
  ;; observe the sequence, not its length; `preview`'s own test reads its field through
  ;; a `set`, so a dropped `ranked` call there fails nothing else.
  ;;
  ;; `clash_oracle_test/the-contradictions-list-is-ordered-by-content-not-arrival` makes the
  ;; claim for `contradictions` over two hand-written orders; this covers `conflicts` too,
  ;; over every ordering.
  ;;
  ;; Three independent pairs, one op each, sharing no term, so only the ordering rule decides
  ;; which report leads.  Six orderings.
  (let [pair    (fn [p strength]
                  #(do (v/assert % (list p 'OrderedSubject) 'CxUniverse strength)
                       (v/assert % (list 'not (list p 'OrderedSubject))
                                 'CxUniverse strength)))
        ;; the sort key is each side's sentence, so the predicate name is what orders
        ;; one report against another — named so that content order and any arrival
        ;; order are different questions
        preds   '[ord_gamma ord_alpha ord_beta]
        reading (fn [reports]
                  (mapv #(-> % :sides first :sentence pr-str) reports))]
    (testing "contradictions — three represented dilemmas at :default"
      (let [result (one-outcome-necessarily! "dilemma list ordering"
                                             (mapv #(pair % {}) preds)
                                             (fn [kb] {:order (reading (v/contradictions kb))}))]
        (is (= 3 (count (:order result))) "all three pairs are reported")
        (is (= (sort (:order result)) (:order result))
            "the list is in content order, so no ordering can put a different one first")))
    (testing "conflicts — the same claim for the irreducible :monotonic reading"
      (let [result (one-outcome-necessarily! "conflict list ordering"
                                             (mapv #(pair % {:strength :monotonic}) preds)
                                             (fn [kb] {:order (reading (v/conflicts kb))}))]
        (is (= 3 (count (:order result))) "all three pairs are reported")
        (is (= (sort (:order result)) (:order result))
            "the list is in content order, so no ordering can put a different one first")))
    (testing "preview — the dilemmas a batch would open, read the same way"
      ;; Here the KB carries only the positives, in every order, and one fixed batch
      ;; opens all three dilemmas at once.  So the batch cannot be what varies: what
      ;; varies is the arrival order of the facts the reports are built from, which is
      ;; exactly what the stored vector is in and exactly what `ranked` has to remove.
      (let [result (one-outcome-necessarily!
                    "preview dilemma list ordering"
                    (mapv (fn [p] #(v/assert % (list p 'OrderedSubject) 'CxUniverse {}))
                          preds)
                    (fn [kb]
                      {:order (reading
                               (:contradictions
                                (v/preview kb {:add (mapv (fn [p]
                                                            [(list 'not (list p 'OrderedSubject))
                                                             'CxUniverse {}])
                                                          preds)})))}))]
        (is (= 3 (count (:order result))) "the batch opens all three")
        (is (= (sort (:order result)) (:order result))
            "the previewed list is in content order too, and by the same call")))
    (tu/clear-kb! (tu/test-kb))))

;; A constraint declaration is an ingredient of the clash exactly as the two facts are, so
;; all three orderings of "declaration, fact, fact" are the same knowledge.  A fact written
;; after the declaration is weighed in the settle that follows it, and a declaration
;; written after the facts is weighed by the settle's arbitration sweep.
;;
;; The reading `one-outcome!` compares is the account of the clash and the believed extent.
;; The count is compared, not its positivity, so a write refused and also reported, or a
;; pair reported twice, fails.  Every ordering's full reading is kept so the tests below can
;; check that one entry point answered all of them.

(defn- refusing-assert
  "An `assert` op at `strength` that survives the entry point turning it away, recording the
  refusal in `refusals` instead, so a refusal is counted in the account rather than
  aborting the ordering walk."
  [refusals strength sentence]
  (fn [kb]
    (try (v/assert kb sentence 'CxUniverse {:strength strength})
         (catch clojure.lang.ExceptionInfo _ (swap! refusals inc)))))

(defn- constraint-reading
  "How one KB accounted for a definitional clash — per entry point, summed, and the extent the
  account is about.

  `mapv` on the ledger kinds and the extent, `count` everywhere else: every reader here
  is lazy over live state, and this map outlives the KB the ordering walk built it from."
  [kb refusals pattern]
  (let [reported (mapv :violation (v/violations kb))
        weighed  (count (v/contradictions kb))
        stuck    (count (v/conflicts kb))]
    {:refused   refusals
     :reported  reported
     :weighed   weighed
     :stuck     stuck
     :accounted (+ refusals (count reported) weighed stuck)
     :believed  (vec (sort (mapv (comp pr-str :sentence)
                                 (v/sentexes-matching kb pattern 'CxUniverse))))}))

(defn- constraint-outcome!
  "Every ordering of `sentences` at `strength`, as `{:invariant … :readings […]}`.

  `:invariant` is `one-outcome!`'s verdict over the part that may not vary — the account
  and the extent; `:readings` is every ordering's full reading, for the claims about the
  *set* of entry points used that a single outcome cannot make."
  [label strength sentences pattern]
  (let [refusals (atom 0)
        seen     (atom [])
        ops      (mapv #(refusing-assert refusals strength %) sentences)
        invariant
        (one-outcome!
         label ops
         (fn [kb]
           (let [full (constraint-reading kb @refusals pattern)]
             (reset! refusals 0)
             (swap! seen conj full)
             (select-keys full [:accounted :believed]))))]
    {:invariant invariant :readings @seen}))

(defn- one-entry-point-for-all!
  "Assert that every ordering answered by exactly one entry point, and every ordering by
  `entry-point` (`:weighed` or `:stuck`)."
  [readings entry-point]
  (let [entry-points (mapv (fn [r]
                             (cond-> #{}
                               (pos? (:refused r))        (conj :refused)
                               (seq (:reported r))        (conj :reported)
                               (pos? (:weighed r))        (conj :weighed)
                               (pos? (:stuck r))          (conj :stuck)))
                           readings)]
    (is (every? #(= 1 (count %)) entry-points)
        (str "every ordering answers by exactly one entry point — " (pr-str (frequencies entry-points))))
    (is (every? #{#{entry-point}} entry-points)
        (str "and every ordering by " entry-point " — " (pr-str (frequencies entry-points))))))

(deftest a-late-symmetric-mark-leaves-one-row-for-one-proposition
  ;; `(symmetric P)` effects canonicalization: the entry point sorts a symmetric literal's
  ;; arguments.  A mark arriving after both spellings were written leaves two records for one
  ;; proposition, and a retraction of either withdraws half a fact (vaelii#61).  The mark may
  ;; land anywhere among the facts; the stored and believed content may not vary.
  (let [h   (atom nil)
        ops [[#(reset! h (v/assert % '(bordersOn Spain France) 'CxUniverse))
              #(v/assert % '(bordersOn France Spain) 'CxUniverse)]
             [#(v/assert % '(symmetric bordersOn) 'CxUniverse)]
             [#(v/assert % '(genl bordersOn near) 'CxUniverse)]]
        observe
        (fn [kb]
          {:rows        (count (v/sentexes-matching kb '(bordersOn ?x ?y) 'CxUniverse))
           ;; the two spellings are one proposition, so they are one handle
           :one-handle? (= (v/handle-of kb '(bordersOn Spain France) 'CxUniverse)
                           (v/handle-of kb '(bordersOn France Spain) 'CxUniverse))
           :borders-sf  (v/ask? kb '(bordersOn Spain France) 'CxUniverse)
           :borders-fs  (v/ask? kb '(bordersOn France Spain) 'CxUniverse)
           ;; ...and the derived answers, which is where the second record hid: `near` is
           ;; reached through `(genl bordersOn near)`, so a surviving twin answers both
           :near-sf     (v/ask? kb '(near Spain France) 'CxUniverse)
           :near-fs     (v/ask? kb '(near France Spain) 'CxUniverse)})
        result (one-outcome-under! "late symmetric mark" ops observe)]
    (testing "and the one outcome is the mark-first reading"
      (is (= 1 (:rows result)) "one proposition, one record")
      (is (true? (:one-handle? result)))
      (is (every? true? ((juxt :borders-sf :borders-fs :near-sf :near-fs) result))
          "both spellings hold, and both derived answers with them"))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-symmetric-mark-leaves-nothing-for-a-retraction-to-miss
  ;; The retraction runs in `observe`, not as a permuted op, because it names the handle
  ;; the first assertion returned: with the mark already in that handle denotes the pair;
  ;; retracted earlier it is one of two rows.  The mark ranges over every position among the
  ;; facts, the retraction stays after all of them, and every ordering must withdraw the
  ;; proposition whole, including the two `near` answers derived through the predicate above.
  (let [h   (atom nil)
        ops [[#(reset! h (v/assert % '(bordersOn Spain France) 'CxUniverse))
              #(v/assert % '(bordersOn France Spain) 'CxUniverse)]
             [#(v/assert % '(symmetric bordersOn) 'CxUniverse)]
             [#(v/assert % '(genl bordersOn near) 'CxUniverse)]]
        observe
        (fn [kb]
          (v/retract! kb @h)
          {:rows       (count (v/sentexes-matching kb '(bordersOn ?x ?y) 'CxUniverse))
           :borders-sf (v/ask? kb '(bordersOn Spain France) 'CxUniverse)
           :borders-fs (v/ask? kb '(bordersOn France Spain) 'CxUniverse)
           :near-sf    (v/ask? kb '(near Spain France) 'CxUniverse)
           :near-fs    (v/ask? kb '(near France Spain) 'CxUniverse)})
        result (one-outcome-under! "late symmetric mark, then a retraction" ops observe)]
    (testing "and the one outcome is that the retraction reached all of it"
      (is (= {:rows 0 :borders-sf false :borders-fs false :near-sf false :near-fs false}
             result)))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-symmetric-mark-folds-a-pair-two-rules-concluded
  ;; Both spellings of one proposition are a rule's conclusion, so neither row leaves by
  ;; having its premise dropped.  `integrate/fold-supports!` re-hangs the justifications
  ;; naming the doomed row onto the survivor; without it the mark arriving last leaves two
  ;; believed records and `(near …)` answers the proposition twice.
  ;;
  ;; The two supports are separate rules over separate facts, so the reading also holds the
  ;; belief half: one retracted leaves the proposition standing, both take it away.
  (let [ops [[#(v/assert % '(borderClaim Spain France) 'CxUniverse)]
             [#(v/assert % '(treatyClaim France Spain) 'CxUniverse)]
             [#(v/assert % '(symmetric bordersOn) 'CxUniverse)]]
        setup (fn [kb]
                (v/assert-rule kb '[(borderClaim ?x ?y)] '(bordersOn ?x ?y) 'CxUniverse {:direction :forward})
                (v/assert-rule kb '[(treatyClaim ?x ?y)] '(bordersOn ?x ?y) 'CxUniverse {:direction :forward})
                (v/assert kb '(genl bordersOn near) 'CxUniverse))
        rows  (fn [kb] (count (v/sentexes-matching kb '(bordersOn ?x ?y) 'CxUniverse)))
        observe
        (fn [kb]
          {:rows        (rows kb)
           :one-handle? (= (v/handle-of kb '(bordersOn Spain France) 'CxUniverse)
                           (v/handle-of kb '(bordersOn France Spain) 'CxUniverse))
           :near-sf     (v/ask? kb '(near Spain France) 'CxUniverse)
           :near-fs     (v/ask? kb '(near France Spain) 'CxUniverse)
           ;; one support withdrawn: the other still concludes the proposition
           :after-one   (do (v/retract! kb (v/handle-of kb '(borderClaim Spain France)
                                                        'CxUniverse))
                            [(rows kb) (v/ask? kb '(bordersOn Spain France) 'CxUniverse)])
           ;; and with both gone there is nothing left for either spelling to answer
           :after-both  (do (v/retract! kb (v/handle-of kb '(treatyClaim France Spain)
                                                        'CxUniverse))
                            [(rows kb) (v/ask? kb '(bordersOn Spain France) 'CxUniverse)
                             (v/ask? kb '(bordersOn France Spain) 'CxUniverse)])})
        result (one-outcome-under! "late symmetric mark over two rule-concluded spellings"
                                   (cons [setup] ops) observe)]
    (testing "and the one outcome is the mark-first reading"
      (is (= 1 (:rows result)) "one proposition, one record")
      (is (true? (:one-handle? result)))
      (is (every? true? ((juxt :near-sf :near-fs) result))
          "and the predicate above it answers the proposition once, either way round"))
    (testing "belief follows both supports across the fold"
      (is (= [1 true] (:after-one result))
          "one support withdrawn leaves the row standing on the other")
      (is (= [0 false false] (:after-both result))
          "and the second withdrawal takes the whole proposition"))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-commutative-mark-over-a-void-pair-believes-it-once-its-firings-are-valid
  (let [decls '[(forced_monotonic_predicate pairTag) (forced_monotonic_predicate pairNote)]
        build #(doto (tu/fresh)
                 (v/assert-rule '[(pairTag ?a ?b)] '(arg (PairFn ?a ?b) 1 thing) 'CxUniverse
                                {:direction :forward})
                 (v/assert-rule '[(arg ?x 1 ?t)] '(pairNote ?x ?t) 'CxUniverse {:direction :forward})
                 (v/assert-rule '[(pairNote ?x ?t)] '(arg ?x 1 ?t) 'CxUniverse {:direction :forward}))
        declare! (fn [kb] (doseq [d decls] (v/assert kb d 'CxUniverse)))
        chains [[declare! (fn [kb] (doseq [d decls] (v/retract! kb (v/handle-of kb d 'CxUniverse))))]
                [#(doseq [f '[(pairTag Bob Ann) (pairTag Ann Bob)]] (v/assert % f 'CxUniverse))]
                [#(v/assert % '(commutative PairFn) 'CxUniverse)]]
        believed (fn [kb] (mapv #(boolean (v/ask? kb % 'CxUniverse))
                                '[(arg (PairFn Ann Bob) 1 thing) (arg (PairFn Bob Ann) 1 thing)
                                  (pairNote (PairFn Ann Bob) thing)]))
        observe (fn [kb] {:void (believed kb) :valid (do (declare! kb) (believed kb))})
        result (one-outcome-under!
                (str "late commutative mark over two void `arg` firings, each spelling"
                     " concluding itself through `pairNote`")
                chains observe nil build)]
    (is (= {:void [false false false] :valid [true true true]} result))
    (tu/clear-kb! (tu/test-kb))))

;; ---- a reifiable_function mark moving -------------------------------------

(def ^:private skill-use '(able Rex (SkillFn Rex)))

(defn- skill-reading
  "What a KB told some of vaelii#100's forms holds and answers about `(SkillFn Rex)`."
  [kb]
  {:rows     (sort-by pr-str (map :sentence (v/sentexes-with-functor kb 'able)))
   :minted   (count (v/sentexes-matching kb '(natFormula ?k (SkillFn Rex)) 'CxUniverse))
   :compound (v/ask? kb skill-use 'CxUniverse)
   :genl     (v/ask? kb '(genl (SkillFn Rex) ability) 'CxUniverse)})

(defn- assert-op [s & [opts]] #(v/assert % s 'CxUniverse opts))

(deftest a-late-reifiable-declaration-mints-what-a-first-one-mints
  ;; vaelii#100's four forms, and the use asserted twice: a raw use stored before the
  ;; declaration is re-spelled when the declaration arrives, so the second assertion
  ;; dedups to it rather than storing a second row for the proposition.  5!/2! orderings.
  (let [ops    [[(assert-op skill-use) (assert-op skill-use)]
                [(assert-op '(unary_function SkillFn))]
                [(assert-op '(reifiable_function SkillFn))]
                [(assert-op '(genlResult SkillFn ability))]]
        result (one-outcome-under! "vaelii#100's forms" ops skill-reading)]
    (is (= {:minted 1 :compound true :genl true} (dissoc result :rows)))
    (is (= [(list 'able 'Rex (nat/constant-for nat-read/nat-namespace '(SkillFn Rex)))] (:rows result))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-late-reifiable-declaration-re-spells-an-application-in-the-head
  (let [head   '(GeneticKinFn siblingOf)
        ops    [(assert-op '(reifiable_function GeneticKinFn))
                (assert-op '(result GeneticKinFn binary_predicate))
                (assert-op (list 'genl head 'siblingOf))
                #(v/assert (assoc % :naming :off) (list head 'Ann 'Bob) 'CxUniverse)]
        result (one-outcome! "a head application" ops
                             (fn [kb] {:base   (v/ask kb '(siblingOf Ann ?x) 'CxUniverse)
                                       :head   (v/ask kb (list head 'Ann '?x) 'CxUniverse)
                                       :minted (count (v/sentexes-matching kb (list 'natFormula '?k head) 'CxUniverse))}))]
    (is (= {:base [{'?x 'Bob}] :head [{'?x 'Bob}] :minted 1} result)))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-late-inner-declaration-names-the-outer-constant-as-a-first-one-does
  ;; The outer constant's name hashes its expression, so a use stored while `InnerFn` was
  ;; undeclared names a constant whose map holds the raw inner application.  The inner
  ;; declaration re-keys it: the use moves to the constant of `(OuterFn <inner constant>)`
  ;; and the first one is collected.
  (let [ops    [(assert-op '(reifiable_function OuterFn))
                (assert-op '(reifiable_function InnerFn))
                (assert-op '(likes Rex (OuterFn (InnerFn Rex))))]
        reading (fn [kb] {:maps  (sort-by pr-str (map :sentence (v/sentexes-with-functor kb 'natFormula)))
                          :likes (mapv :sentence (v/sentexes-with-functor kb 'likes))
                          :ask   (v/ask? kb '(likes Rex (OuterFn (InnerFn Rex))) 'CxUniverse)})
        inner  (nat/constant-for nat-read/nat-namespace '(InnerFn Rex))
        outer  (nat/constant-for nat-read/nat-namespace (list 'OuterFn inner))
        result (one-outcome! "a nested pair" ops reading)]
    (is (= {:maps  [(list 'natFormula inner '(InnerFn Rex)) (list 'natFormula outer (list 'OuterFn inner))]
            :likes [(list 'likes 'Rex outer)]
            :ask   true}
           (update result :maps (partial sort-by #(str (nth % 2)))))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-late-reifiable-declaration-re-spells-a-stored-rule-and-re-fires-an-application-head
  ;; A rule whose antecedent names `(SkillFn Rex)` matches the use only when both are
  ;; spelled alike.  A rule concluding `(SkillFn ?x)` that fired before the declaration
  ;; fires again once `SkillFn` is reifiable, with or without a correspondence, and its
  ;; firing mints the constant, so the KB holds what the declaration arriving first leaves
  ;; (docs/nat.md).
  (let [rule   (fn [antes conseq] #(v/assert-rule % antes conseq 'CxUniverse {:direction :forward}))
        joined (one-outcome! "a stored rule"
                             [(rule '[(likes ?x (SkillFn Rex))] '(fan ?x))
                              (assert-op '(likes Bob (SkillFn Rex)))
                              (assert-op '(reifiable_function SkillFn))]
                             #(v/ask? % '(fan Bob) 'CxUniverse))
        fire   [(rule '[(dog ?x)] '(able ?x (SkillFn ?x)))
                (assert-op '(dog Rex))
                (assert-op '(reifiable_function SkillFn))]
        minted {:rows     [(list 'able 'Rex (nat/constant-for nat-read/nat-namespace '(SkillFn Rex)))]
                :minted   1
                :compound true}
        bare   (one-outcome! "a firing with no correspondence" fire #(dissoc (skill-reading %) :genl))
        spelt  (one-outcome! "a firing with a correspondence"
                             (conj fire (assert-op '(functionCorrespondingPredicate SkillFn skillOf 2)))
                             #(dissoc (skill-reading %) :genl))]
    (is (true? joined))
    (is (= [minted minted] [bare spelt])))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-reifiable-declaration-leaving-reads-as-one-never-made
  ;; The mark retracted, or defeated by a known-true denial, leaves what a KB never told
  ;; it holds: the use spelled as written and no constant.  The denial retracted revives
  ;; the mark, and the KB reads as one told the declaration first.
  (let [decl     (assert-op '(reifiable_function SkillFn))
        h        (atom nil)
        never    (run-ops [(assert-op '(genlResult SkillFn ability)) (assert-op skill-use)]
                          skill-reading)
        first-in (run-ops [decl (assert-op '(genlResult SkillFn ability)) (assert-op skill-use)]
                          skill-reading)
        rest-ops [[(assert-op '(genlResult SkillFn ability))] [(assert-op skill-use)]]
        leaving  (fn [label ops] (one-outcome-under! label (into [ops] rest-ops) skill-reading))]
    (is (= {:minted 0 :compound true :genl false} (dissoc never :rows)))
    (is (= never (leaving "retracted"
                          [#(reset! h (decl %)) #(v/retract! % @h)])))
    (is (= never (leaving "denied"
                          [decl (assert-op '(not (reifiable_function SkillFn)) {:strength :monotonic})])))
    (is (= first-in (leaving "denied, then the denial retracted"
                             [decl
                              #(reset! h (v/assert % '(not (reifiable_function SkillFn)) 'CxUniverse
                                                   {:strength :monotonic}))
                              #(v/retract! % @h)]))))
  (tu/clear-kb! (tu/test-kb)))

(defn- run-ops-on
  "`run-ops`, against a KB `build` makes instead of always `tu/fresh`."
  [build ops observe]
  (let [kb (build)]
    (doseq [op ops] (op kb))
    (observe kb)))

(defn- one-outcome-under-on!
  "`one-outcome-under!`, against a KB `build` makes instead of always `tu/fresh`."
  ([build label chains observe] (one-outcome-under-on! build label chains observe nil))
  ([build label chains observe cap]
   (let [all    (interleavings chains)
         walked (cond->> all cap (sampled-orderings cap))
         census (reduce (fn [acc ops]
                          (update acc (run-ops-on build ops observe) (fnil inc 0)))
                        {}
                        walked)]
     (is (= 1 (count census))
         (str label ": " (count census) " distinct outcomes across " (count walked)
              (when cap (str " sampled of " (count all))) " orderings — " (pr-str census)))
     (key (first census)))))

(def ^:private core-kb
  "A KB that loads core.txt, for `run-ops-on`/`one-outcome-under-on!` above.  core.txt puts
  `reifiable_function` in the forced-monotonic set, so a denial of it is never believed,
  and the tests below ask the bare-KB denial tests' questions of a retraction."
  #(doto (tu/empty-kb) (tu/load-core!)))

(defn- core-skill-reading
  "`skill-reading`, for a KB that loads core.txt: `able`'s arg 2 constraint
  (resources/kb/upper/life.txt) names a `happening` kind, so the result type is `happening`."
  [kb]
  {:rows     (sort-by pr-str (map :sentence (v/sentexes-with-functor kb 'able)))
   :minted   (count (v/sentexes-matching kb '(natFormula ?k (SkillFn Rex)) 'CxUniverse))
   :compound (v/ask? kb skill-use 'CxUniverse)
   :genl     (v/ask? kb '(genl (SkillFn Rex) happening) 'CxUniverse)})

(deftest a-reifiable-declaration-retracted-on-a-core-kb-reads-as-one-never-made
  (let [decl     (assert-op '(reifiable_function SkillFn))
        h        (atom nil)
        never    (run-ops-on core-kb
                             [(assert-op '(genlResult SkillFn happening)) (assert-op skill-use)]
                             core-skill-reading)
        first-in (run-ops-on core-kb
                             [decl (assert-op '(genlResult SkillFn happening)) (assert-op skill-use)]
                             core-skill-reading)
        rest-ops [[(assert-op '(genlResult SkillFn happening))] [(assert-op skill-use)]]
        leaving  (fn [label ops]
                   (one-outcome-under-on! core-kb label (into [ops] rest-ops) core-skill-reading))]
    (is (= {:minted 0 :compound true :genl false} (dissoc never :rows)))
    (is (= never (leaving "retracted"
                          [#(reset! h (decl %)) #(v/retract! % @h)])))
    (is (= first-in (leaving "retracted, then re-declared"
                             [#(reset! h (decl %)) #(v/retract! % @h) decl]))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-reifiable-declaration-denied-below-the-use-is-read-per-reader
  ;; The declaration and the use in CxUniverse, a known-true denial in CxSkillD below it:
  ;; CxUniverse reads what a KB told the declaration reads, and CxSkillD what a KB never
  ;; told it reads, the mint and the result type included.
  (let [reading (fn [kb]
                  (into {} (for [r '[CxUniverse CxSkillD]]
                             [r {:minted   (count (v/sentexes-matching kb '(natFormula ?k (SkillFn Rex)) r))
                                 :compound (v/ask? kb skill-use r)
                                 :genl     (v/ask? kb '(genl (SkillFn Rex) ability) r)}])))
        result  (one-outcome! "a declaration denied below the use"
                              [(assert-op '(genlCx CxSkillD CxUniverse) {:strength :monotonic})
                               (assert-op '(reifiable_function SkillFn))
                               (assert-op '(genlResult SkillFn ability))
                               (assert-op skill-use)
                               #(v/assert % '(not (reifiable_function SkillFn)) 'CxSkillD
                                          {:strength :monotonic})]
                              reading ordering-sample)]
    (is (= {'CxUniverse {:minted 1 :compound true :genl true}
            'CxSkillD   {:minted 0 :compound true :genl false}}
           result)))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-reifiable-declaration-retracted-is-read-the-same-by-every-reader-on-a-core-kb
  (let [h       (atom nil)
        decl    (assert-op '(reifiable_function SkillFn))
        reading (fn [kb]
                  (into {} (for [r '[CxUniverse CxSkillD]]
                             [r {:minted   (count (v/sentexes-matching kb '(natFormula ?k (SkillFn Rex)) r))
                                 :compound (v/ask? kb skill-use r)
                                 :genl     (v/ask? kb '(genl (SkillFn Rex) happening) r)}])))
        result  (one-outcome-under-on!
                 core-kb "retracted, read the same by every reader"
                 [[#(reset! h (decl %)) #(v/retract! % @h)]
                  [(assert-op '(genlCx CxSkillD CxUniverse) {:strength :monotonic})]
                  [(assert-op '(genlResult SkillFn happening))]
                  [(assert-op skill-use)]]
                 reading
                 ordering-sample)]
    (is (= {'CxUniverse {:minted 0 :compound true :genl false}
            'CxSkillD   {:minted 0 :compound true :genl false}}
           result)))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-loaded-directory-mints-a-use-whose-file-sorts-before-the-declaration
  ;; `load-text!` reads `CxAlpha.txt` before `CxBeta.txt`, so the use is stored before
  ;; the declaration and the declaration's arrival re-spells it.
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "vaelii-late-reifiable-" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (try
      (spit (java.io.File. dir "CxAlpha.txt") (str (pr-str skill-use) "\n"))
      (spit (java.io.File. dir "CxBeta.txt")
            "(reifiable_function SkillFn)\n(genlResult SkillFn ability)\n")
      (let [kb (tu/fresh)]
        (v/load-text! kb (.getPath dir))
        (is (= [[(list 'able 'Rex (nat/constant-for nat-read/nat-namespace '(SkillFn Rex))) 'CxAlpha]]
               (mapv (juxt :sentence :context) (v/sentexes-with-functor kb 'able))))
        (is (v/ask? kb '(genl (SkillFn Rex) ability) 'CxUniverse)))
      (finally
        (run! #(.delete ^java.io.File %) (reverse (file-seq dir))))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-computed-context-edge-merges-in-every-ordering
  ;; `contextArgSubrelation` makes January a spec of its year structurally, so the `genlCx`
  ;; edge is computed, not written (vaelii#56).  Which of two fillers of one functional slot is
  ;; believed must not depend on whether the year's fact was written before January existed:
  ;; four ingredients, twenty-four orderings.
  ;;
  ;; The mark lives in the year, not in CxUniverse: a reified `cx/` context is not wired under
  ;; CxUniverse, so a mark there is invisible from the calendar.  `calendar-op` declares the
  ;; two reify kinds ahead of each op, because without them a calendar expression is not a
  ;; context and the assert is refused; they are a precondition, not an arrival.
  (let [year  '(CxCalFn CxMonad (DatetimeFn "2000"))
        month '(CxCalFn CxMonad (DatetimeFn "2000-01"))
        calendar-op
        (fn [f] (fn [kb]
                  (v/assert kb '(result CxCalFn context) 'CxUniverse)
                  (v/assert kb '(unreifiable_function DatetimeFn) 'CxUniverse)
                  (f kb)))
        ops [(calendar-op #(v/assert % '(contextArgSubrelation CxCalFn 2 subintervalOf)
                                     'CxUniverse))
             (calendar-op #(v/assert % '(functionalInArg the_best 1) year))
             (calendar-op #(v/assert % '(the_best LaMulanaTwo) year {:strength :monotonic}))
             (calendar-op #(v/assert % '(the_best Silksong) month {:strength :monotonic}))]
        observe
        (fn [kb]
          {:from-january (sort (map (comp str '?x) (v/ask kb '(the_best ?x) month)))
           :from-year    (sort (map (comp str '?x) (v/ask kb '(the_best ?x) year)))
           :merged?      (boolean (v/same-class? kb 'LaMulanaTwo 'Silksong))})
        result (one-outcome-necessarily! "a computed calendar genlCx edge" ops observe)]
    (testing "and the one outcome is that the computed edge did the merge"
      (is (true? (:merged? result)))
      (is (= ["LaMulanaTwo"] (:from-january result))
          "one filler from below, which is January inheriting the year and merging it")
      (is (= ["LaMulanaTwo"] (:from-year result))
          "and the year, which the merge is not visible from, keeps its own"))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-asymmetric-mark-is-accounted-for-in-every-ordering
  ;; `(asymmetric asBelow)` with both directions of one pair: 6 orderings.  Two
  ;; known-true facts cannot be weighed, so in every ordering both are stored and the pair
  ;; stands in `conflicts`, the answer a recover of the same records gives.
  (let [{:keys [invariant readings]}
        (constraint-outcome! "late asymmetric mark" :monotonic
                             ['(asymmetric asBelow) '(asBelow Aa Bb) '(asBelow Bb Aa)]
                             '(asBelow ?x ?y))]
    (testing "the clash is answered exactly once, whichever of the three arrived last"
      (is (= 1 (:accounted invariant))))
    (one-entry-point-for-all! readings :stuck)
    (testing "with both facts standing"
      (is (every? #(= 2 (count (:believed %))) readings)))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-asymmetric-mark-leaves-the-same-beliefs-in-every-ordering
  ;; The same three sentences at `:default`: the believed extent is identical across all
  ;; 6, and so is the entry point — a represented dilemma, whether a fact or the mark
  ;; arrived last, since a late mark reaches back as a late fact does.
  (let [{:keys [invariant readings]}
        (constraint-outcome! "late asymmetric mark at :default" :default
                             ['(asymmetric asAside) '(asAside Aa Bb) '(asAside Bb Aa)]
                             '(asAside ?x ?y))]
    (testing "both directions stand in every ordering, and the clash is named once"
      (is (= ["(asAside Aa Bb)" "(asAside Bb Aa)"] (:believed invariant)))
      (is (= 1 (:accounted invariant))))
    (is (every? #(= 1 (:weighed %)) readings)
        "every ordering weighs the pair into contradictions")
    (testing "nothing is refused"
      (is (every? #(zero? (:refused %)) readings)))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-mark-over-a-transitive-relation-is-accounted-for-in-every-ordering
  ;; The same pair with `(transitive asAbove)` in the scenario: 4 sentences, 24
  ;; orderings, and a second declaration whose own arrival reaches back over the same
  ;; facts.  Transitivity closes the pair into the self-tuples `(asAbove Aa Aa)` and
  ;; `(asAbove Bb Bb)`, which `asymmetric` admits — so the clash under test is still the
  ;; two-way pair, now under a predicate whose extent both marks descend through.
  (let [{:keys [invariant readings]}
        (constraint-outcome! "late mark over a transitive relation" :monotonic
                             ['(transitive asAbove) '(asymmetric asAbove)
                              '(asAbove Aa Bb) '(asAbove Bb Aa)]
                             '(asAbove ?x ?y))]
    (testing "the clash is answered exactly once, whichever of the four arrived last"
      (is (= 1 (:accounted invariant))))
    (one-entry-point-for-all! readings :stuck)
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-anti-transitive-mark-is-accounted-for-in-every-ordering
  ;; The third mark, and the one whose clash is a **triple**: `anti_transitive` convicts
  ;; the two chain steps and the direct step together, so the entry names three halves
  ;; and no two of them are the pair.  4 sentences, 24 orderings.
  (let [{:keys [invariant readings]}
        (constraint-outcome! "late anti_transitive mark" :monotonic
                             ['(anti_transitive parOfx) '(parOfx Aa Bb)
                              '(parOfx Bb Cc) '(parOfx Aa Cc)]
                             '(parOfx ?x ?y))]
    (testing "the chain is answered exactly once, whichever of the four arrived last"
      (is (= 1 (:accounted invariant))))
    (one-entry-point-for-all! readings :stuck)
    (testing "every ordering leaves the whole chain standing"
      (is (every? #(= 3 (count (:believed %))) readings)))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-functional-mark-is-accounted-for-in-every-ordering
  ;; The second mark, over two fillers no merge can reconcile — `(functional P)` between
  ;; two *symbols* is co-reference and the KB derives an equality from it instead, so a
  ;; clash needs values the partition cannot hold (docs/equality.md).
  (let [{:keys [invariant readings]}
        (constraint-outcome! "late functional mark" :monotonic
                             ['(functional ageOfx) '(ageOfx Aa 3) '(ageOfx Aa 4)]
                             '(ageOfx ?x ?y))]
    (testing "the slot is answered exactly once, whichever of the three arrived last"
      (is (= 1 (:accounted invariant))))
    (one-entry-point-for-all! readings :stuck)
    (tu/clear-kb! (tu/test-kb))))

(deftest a-late-mark-answers-the-way-a-late-disjointness-does
  ;; The precedent the choice above is made against, asserted rather than assumed: a late
  ;; `(disjoint A B)` over an already-clashing pair is decided, as a restart decides it.  The
  ;; two must agree entry point for entry point, or the KB is treating "the declaration came last"
  ;; differently according to which declaration it is.
  (let [marked (constraint-outcome! "late asymmetric mark, per entry point" :monotonic
                                    ['(asymmetric asBeside) '(asBeside Aa Bb)
                                     '(asBeside Bb Aa)]
                                    '(asBeside ?x ?y))
        separated (constraint-outcome! "late disjointness, per entry point" :monotonic
                                       ['(disjoint tdogx tcatx) '(tdogx Rexx)
                                        '(tcatx Rexx)]
                                       '(?t Rexx))
        entry-points (fn [{:keys [readings]}]
                       (frequencies (mapv #(-> % (select-keys [:refused :weighed :stuck])
                                               (assoc :reported (count (:reported %))))
                                          readings)))]
    (is (= (update (:invariant marked) :believed count)
           (update (:invariant separated) :believed count))
        "one account of the clash and both members believed, whichever declaration arrived last")
    (is (= (entry-points marked) (entry-points separated))
        "and the same entry points in the same proportions — only the entry kind differs")
    (tu/clear-kb! (tu/test-kb))))

;; ---- retraction and revival ---------------------------------------------

(deftest revival-is-order-independent
  ;; Build the default in either order, defeat it, then retract the defeater. The
  ;; conclusion must come back in both cases — belief is recomputed, not replayed.
  (doseq [build [[#(v/assert % (default-rule '[(bird ?x)] '(flies ?x)) 'CxUniverse)
                  #(v/assert % '(bird Sky) 'CxUniverse)]
                 [#(v/assert % '(bird Sky) 'CxUniverse)
                  #(v/assert % (default-rule '[(bird ?x)] '(flies ?x)) 'CxUniverse)]]]
    (let [kb (tu/fresh)]
      (doseq [op build] (op kb))
      (is (seq (v/sentexes-matching kb '(flies Sky) 'CxUniverse)) "the default holds")
      (let [neg (v/assert kb '(not (flies Sky)) 'CxUniverse {:strength :monotonic})]
        (is (empty? (v/sentexes-matching kb '(flies Sky) 'CxUniverse)) "defeated")
        (v/retract! kb neg)
        (is (seq (v/sentexes-matching kb '(flies Sky) 'CxUniverse)) "revived"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-revival-that-owes-a-derivation-is-order-independent
  ;; The revival above only relabels: the conclusion is still stored.  This one owes a
  ;; derivation.  A rule joins two facts, one is defeated, and the other arrives while it is
  ;; OUT, so the join runs against a belief-filtered matcher and no firing is attempted.
  ;; Lifting the defeat moves a label and leaves nothing for a blocked set or refusal record
  ;; to read, so the conclusion exists only if the revived datum went back on the agenda
  ;; (`vaelii.revived-datum-test`).
  ;;
  ;; `one-outcome-under!`: a lift cannot precede the defeat it lifts, and tying them into one
  ;; op would remove the race this tests, the partner arriving between them.  The three
  ;; ordered steps are one chain and the two free ops are chains of one: twenty orderings,
  ;; of which the partner-in-the-middle ones are the defect.
  (let [assert-a  #(v/assert % '(vpA VOne VTwo) 'CxUniverse)
        defeat-a  #(v/assert % '(not (vpA VOne VTwo)) 'CxUniverse
                             {:strength :monotonic})
        lift-a    #(v/retract! % (v/handle-of % '(not (vpA VOne VTwo)) 'CxUniverse))
        partner   #(v/assert % '(vpB VTwo VThree) 'CxUniverse {:strength :monotonic})
        rule      #(v/assert-rule % '[(vpA ?x ?z) (vpB ?z ?y)] '(vpC ?x ?y) 'CxUniverse
                                  {:direction :forward})
        observe   (fn [kb]
                    {:joined     (boolean (seq (v/sentexes-matching kb '(vpC VOne VThree)
                                                                    'CxUniverse)))
                     :antecedent (boolean (seq (v/sentexes-matching kb '(vpA VOne VTwo)
                                                                    'CxUniverse)))})]
    (is (= {:joined true :antecedent true}
           (one-outcome-under! "a revival that owes a derivation"
                               [[assert-a defeat-a lift-a] [partner] [rule]] observe))
        "a fact that comes back believed must derive what it could not while it was OUT"))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-un-merge-that-owes-a-derivation-is-order-independent
  ;; The test above through the equality entry point.  A merge displaces a spelling with no
  ;; relabel behind it, so the flip is in none of the touched sets a revival reads.  A partner
  ;; arriving while the merge stands concludes at the twin; un-merging sweeps the twin and
  ;; the conclusion is derived again at the surviving spelling or not at all
  ;; (`vaelii.revived-datum-test`).
  ;;
  ;; The ordered steps are one chain and the two free ops are chains of one; the orderings
  ;; with the partner between the merge and the un-merge are the defect.
  (let [fact      #(v/assert % '(uqA UDep UZed) 'CxUniverse {:strength :monotonic})
        merge-it  #(v/assert % '(rewriteOf UPref UDep) 'CxUniverse
                             {:strength :monotonic})
        un-merge  #(v/retract! % (v/handle-of % '(rewriteOf UPref UDep) 'CxUniverse))
        partner   #(v/assert % '(uqB UZed UWye) 'CxUniverse {:strength :monotonic})
        rule      #(v/assert-rule % '[(uqA ?x ?z) (uqB ?z ?y)] '(uqC ?x ?y)
                                  'CxUniverse {:direction :forward})
        observe   (fn [kb]
                    {:conclusions (set (map :sentence
                                            (v/sentexes-matching kb '(uqC ?x ?y)
                                                                 'CxUniverse)))
                     :antecedent  (boolean (seq (v/sentexes-matching kb '(uqA UDep UZed)
                                                                     'CxUniverse)))})]
    (is (= {:conclusions #{'(uqC UDep UWye)} :antecedent true}
           (one-outcome-under! "an un-merge that owes a derivation"
                               [[fact merge-it un-merge] [partner] [rule]] observe))
        "a spelling an un-merge gives back must derive what its twin could not"))
  (tu/clear-kb! (tu/test-kb)))

(def ^:private revived-declarations
  "Per merge or lift mark: the declaration, how it revives (`:release` or `:denial`), the
  facts it reaches, the pair a merge mark merges, what else the scenario states first,
  the reading, and the reading every ordering must give — the one a KB gives with the
  declaration stated before the facts."
  (let [U 'CxUniverse
        rows (fn [kb pat ctx] (set (map :sentence (v/sentexes-matching kb pat ctx))))]
    [{:label   "functional"
      :decl    '(functional rvFun)
      :revive  :release
      :facts   '[(rvFun Aa Bb) (rvFun Aa Cc)]
      :pair    '[Bb Cc]
      :observe (fn [kb] [(rows kb '(rvFun ?x ?y) U) (v/ask? kb '(equals Bb Cc) U)])
      :expect  ['#{(rvFun Aa Bb)} true]}
     {:label   "functionalInArg"
      :decl    '(functionalInArg rvFia 2)
      :revive  :release
      :facts   '[(rvFia Aa Bb) (rvFia Aa Cc)]
      :pair    '[Bb Cc]
      :observe (fn [kb] [(rows kb '(rvFia ?x ?y) U) (v/ask? kb '(equals Bb Cc) U)])
      :expect  ['#{(rvFia Aa Bb)} true]}
     {:label   "anti_symmetric"
      :decl    '(anti_symmetric rvAnti)
      :revive  :release
      :facts   '[(rvAnti Aa Bb) (rvAnti Bb Aa)]
      :pair    '[Aa Bb]
      :observe (fn [kb] [(rows kb '(rvAnti ?x ?y) U) (v/ask? kb '(equals Aa Bb) U)])
      :expect  ['#{(rvAnti Aa Aa)} true]}
     {:label   "decontextualized_predicate"
      :decl    '(decontextualized_predicate rv_lift)
      :revive  :denial
      :setup   ['(genlCx CxRvLift CxUniverse)]
      :facts   '[(rv_lift Aa)]
      :in      'CxRvLift
      :observe (fn [kb] [(rows kb '(rv_lift ?x) U) (v/ask? kb '(rv_lift Aa) U)])
      :expect  ['#{(rv_lift Aa)} true]}
     {:label   "eternal_predicate"
      :decl    '(eternal_predicate rvEternal)
      :revive  :denial
      :setup   ['(natFormula CxRvSlice (CxTimeFn CxRvMonad (YearFn 2000)))]
      :facts   '[(rvEternal Aa Bb)]
      :in      'CxRvSlice
      :observe (fn [kb] [(rows kb '(rvEternal ?x ?y) 'CxRvMonad) (v/ask? kb '(rvEternal Aa Bb) 'CxRvMonad)
                         (v/ask? kb '(rvEternal Aa Bb) U)])
      :expect  ['#{(rvEternal Aa Bb)} true false]}]))

(defn- void-mark
  "The op storing the rule that concludes `decl` from `(rv_src P)`, and `(rv_src P)`:
  `rv_src` is not forced-monotonic, so the firing is held void and the mark OUT."
  [decl]
  #(do (v/assert-rule % '[(rv_src ?p)] (list* (first decl) '?p (nnext decl)) 'CxUniverse
                      {:direction :forward})
       (v/assert % (list 'rv_src (second decl)) 'CxUniverse)))

(defn- release-mark
  "The op declaring `rv_src` forced-monotonic, which releases `void-mark`'s firing."
  [kb]
  (v/assert kb '(forced_monotonic_predicate rv_src) 'CxUniverse))

(deftest a-revived-mark-reaches-the-facts-that-arrived-while-it-was-out
  ;; A merge or lift mark reaches a fact at the fact's arrival or at its own.  A fact
  ;; arriving while the mark is OUT meets neither, so the settle that revives the mark runs
  ;; its arrival sweeps (`special/revived-declaration-sweeps`).  Each row's KB declares no
  ;; other merge or lift mark, so the sweeps' presence check passes only when the taxonomy
  ;; holds the revived mark.
  ;;
  ;; A `:release` row: a denial of a forced-monotonic mark loses to the mark, and `rv_src` is
  ;; not forced-monotonic, so the rule's firing on `(rv_src P)` concludes the mark held void,
  ;; and the forced-monotonic declaration of `rv_src` releases the firing inside that write's
  ;; settle.  The void mark derives no equality, so an ordering that stores both converse
  ;; facts first restates them at the release.  The rule with its source fact, the
  ;; declaration and each fact are four chains of one: 24 orderings.
  ;;
  ;; The `decontextualized_predicate` mark is not forced-monotonic, so its row revives by a
  ;; known-true denial and the denial's retraction.  The mark, its denial and the retraction
  ;; are one chain (the retraction names the denial's handle) and the fact is a chain of one:
  ;; five orderings.
  (doseq [{:keys [label decl revive setup facts in observe expect]} revived-declarations]
    (testing label
      (let [U      'CxUniverse
            denial (atom nil)
            setup  #(doseq [s setup] (v/assert % s U))
            marks  (case revive
                     :release [[(void-mark decl)] [release-mark]]
                     :denial  [[setup
                                #(v/assert % decl U)
                                #(reset! denial (v/assert % (list 'not decl) U
                                                          {:strength :monotonic}))
                                #(v/retract! % @denial)]])
            chains (into marks (map (fn [f] [#(v/assert % f (or in U) {:strength :monotonic})]))
                         facts)]
        (is (= expect (one-outcome-under! (str "a revived " label) chains observe))
            "every ordering reads what the declaration stated first reads"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-mark-a-void-firing-concludes-merges-nothing-until-the-release
  ;; The void mark arrives after the facts it would merge.  Its arrival stores no
  ;; equality and leaves the pair unmerged; the release merges the pair.
  (doseq [{:keys [label decl revive facts pair]} revived-declarations
          :when (= :release revive)]
    (testing label
      (let [kb (tu/fresh)
            [a b] pair
            eq (fn [] [(set (v/equiv-class kb a)) (some? (v/handle-of kb (list 'equals a b) 'CxUniverse))])]
        (doseq [f facts] (v/assert kb f 'CxUniverse {:strength :monotonic}))
        ((void-mark decl) kb)
        (is (= [#{a} false] (eq)) "the void mark merges nothing")
        (release-mark kb)
        (is (= [#{a b} true] (eq)) "the release merges the pair"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-equality-believed-after-its-firing-was-held-void-restates-in-every-order
  ;; `eqAlias` is not forced-monotonic, so a firing of the alias rule concludes the equality
  ;; from a ground that is not forced-monotonic and is held void: the conclusion is stored OUT.  An
  ;; ordering with the void firing first makes the equality believed by a relabel, not
  ;; by its arrival, through one of three routes, one row each: a forced-monotonic declaration of
  ;; `eqAlias` releases the void firing; a valid firing of the same conclusion, from the
  ;; forced-monotonic predicate `eqTwin`, comes in a later write; or it comes in the write that
  ;; made the void firing, when `eqTwin` also concludes `eqAlias`.  `sameAs` elects
  ;; `EqHi` and `rewriteOf` elects `EqLo`; `equals` merges as `sameAs` does.  The third
  ;; row samples its 120 orderings.  Each ordering's reading is also the one `recover`
  ;; gives over its store.
  (let [U       'CxUniverse
        rows    (fn [kb pat] (set (map :sentence (v/sentexes-matching kb pat U))))
        fact    (fn [s] #(v/assert % s U))
        observe (fn [rel]
                  (fn [kb]
                    (let [read (fn [kb] {:cares (rows kb '(eqCares ?x ?y))
                                         :alias (rows kb '(eqAlias ?x ?y))
                                         :eq    (rows kb (list rel '?x '?y))
                                         :class (set (v/equiv-class kb 'EqHi))})
                          live (read kb)
                          kb2  (tu/test-kb)]
                      (v/recover kb2)
                      (assoc live :recovered (= live (read kb2))))))
        alias   (fn [rel] #(v/assert-rule % '[(eqAlias ?x ?y)] (list rel '?x '?y) U
                                          {:direction :forward}))
        twin    (fn [rel] #(do (v/assert % '(forced_monotonic_predicate eqTwin) U)
                               (v/assert-rule % '[(eqTwin ?x ?y)] (list rel '?x '?y) U
                                              {:direction :forward})))
        facts   #(do (v/assert % '(eqCares EqHi EqTom) U)
                     (v/assert % '(eqCares EqLo EqAnn) U))]
    (doseq [[label rels ops cap]
            [["a forced-monotonic declaration releasing the void firing" '[sameAs rewriteOf]
              (fn [rel] [(alias rel) facts (fact '(eqAlias EqLo EqHi))
                         (fact '(forced_monotonic_predicate eqAlias))])]
             ["a valid firing in a later write" '[sameAs rewriteOf]
              (fn [rel] [#(do ((alias rel) %) ((twin rel) %))
                         facts (fact '(eqAlias EqLo EqHi)) (fact '(eqTwin EqLo EqHi))])]
             ["a valid firing in the write that made the void firing" '[sameAs]
              (fn [rel] [(alias rel) (twin rel)
                         #(v/assert-rule % '[(eqTwin ?x ?y)] '(eqAlias ?x ?y) U
                                         {:direction :forward})
                         facts (fact '(eqTwin EqLo EqHi))])
              ordering-sample]]
            rel rels]
      (testing (str label ", concluding " rel)
        (is (= ['#{EqHi EqLo} true]
               ((juxt :class :recovered)
                (one-outcome! (str label ", concluding " rel) (ops rel) (observe rel) cap)))))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-revived-genl-edge-merges-up-to-the-budget-and-names-the-cut
  ;; Each kid holds one filler under the marked `sup` and one under `sub`, so every `sub`
  ;; fact the revival walks merges exactly one pair: the merge count is the number of
  ;; facts the budget let through.
  (let [kids 6]
    (doseq [[budget merges notices] [[4 4 1] [kids kids 0]]]
      (tu/with-neutral-kb [kb tu/fresh]
        (tu/with-terms [sup sub]
          (binding [tax/*exposure-instance-budget* budget]
            (let [U    'CxUniverse
                  edge (list 'genl sub sup)
                  pairs (vec (repeatedly kids #(vector (tu/fresh-term :individual "Kid")
                                                       (tu/fresh-term :individual "MumA")
                                                       (tu/fresh-term :individual "MumB"))))]
              (v/assert kb (list 'functional sup) U)
              (v/assert kb edge U)
              (let [denial (v/assert kb (list 'not edge) U {:strength :monotonic})]
                (doseq [[k a b] pairs]
                  (v/assert kb (list sup k a) U {:strength :monotonic})
                  (v/assert kb (list sub k b) U {:strength :monotonic}))
                (v/retract! kb denial))
              (testing (str "budget " budget)
                (is (= merges (count (filter (fn [[_ a b]] (v/ask? kb (list 'equals a b) U))
                                             pairs))))
                (is (= notices
                       (count (filter #(= :genl-edge-revival-truncated (:violation %))
                                      (v/violations kb)))))))))))))

(deftest a-revived-genl-edge-offers-its-subtree-to-the-converse-candidates
  ;; A converse pair under the `anti_symmetric` mark on `aoSup`, its `:default` member OUT
  ;; at the reader.  `aoLink` is not forced-monotonic, so the rule's firing on `(aoLink aoSub
  ;; aoSup)` concludes `(genl aoSub aoSup)` held void, and the forced-monotonic declaration
  ;; of `aoLink` releases it: the edge comes IN by a relabel, not by an arrival.  An ordering
  ;; that stores the pair before the mark, and the mark while the edge is void, finds the
  ;; pair at neither arrival; the revived edge's sweep re-offers `aoSup`'s subtree as an
  ;; edge's arrival does.
  (let [U        'CxUniverse
        believed (fn [kb s] (boolean (some-> (v/handle-of kb s U) (as-> h (v/believed? kb h U)))))]
    (doseq [[label setup lo hi]
            [["one predicate over two symbols" []
              '(aoSub AoA AoB) '(aoSub AoB AoA)]
             ["two predicates over two numbers" ['(genl aoSubB aoSup)]
              '(aoSub 1 2) '(aoSubB 2 1)]]]
      (testing label
        (let [ops     [#(doseq [s (cons '(anti_symmetric aoSup) setup)] (v/assert % s U))
                       #(do (v/assert-rule % '[(aoLink ?x ?y)] '(genl ?x ?y) U {:direction :forward})
                            (v/assert % '(aoLink aoSub aoSup) U))
                       #(v/assert % '(forced_monotonic_predicate aoLink) U)
                       #(do (v/assert % lo U)
                            (v/assert % hi U {:strength :monotonic}))]
              observe (fn [kb] [(believed kb '(genl aoSub aoSup)) (believed kb lo) (believed kb hi)
                                (count (v/conflicts kb)) (count (v/contradictions kb))])]
          (is (= [true false true 0 0] (one-outcome! label ops observe))
              "the :default member is OUT in every ordering")))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-revived-genl-edge-hands-its-subtree-to-a-rule-over-the-super-predicate
  (let [U 'CxUniverse]
    (is (true? (one-outcome! "a released genl edge under a rule over its super-predicate"
                             [#(v/assert-rule % '[(aoSup ?x ?y)] '(aoSeen ?x ?y) U {:direction :forward})
                              #(do (v/assert-rule % '[(aoLink ?x ?y)] '(genl ?x ?y) U {:direction :forward})
                                   (v/assert % '(aoLink aoSub aoSup) U))
                              #(v/assert % '(forced_monotonic_predicate aoLink) U)
                              #(v/assert % '(aoSub AoA AoB) U)]
                             #(v/ask? % '(aoSeen AoA AoB) U)))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-genl-edge-a-released-firing-concludes-merges-what-its-arrival-merges
  ;; `aoLink` is not forced-monotonic, so the firing concluding `(genl aoSub aoSup)` is held
  ;; void until the forced-monotonic declaration of `aoLink` releases it, inside that write's
  ;; settle.  An ordering with the facts and the mark stored first merges `FoA` and `FoB`
  ;; only if the revived edge's sweep reads a taxonomy holding the edge.
  (let [U 'CxUniverse]
    (is (= true
           (one-outcome! "a released genl edge under a functional mark"
                         [#(v/assert % '(functional aoSup) U)
                          #(do (v/assert-rule % '[(aoLink ?x ?y)] '(genl ?x ?y) U {:direction :forward})
                               (v/assert % '(aoLink aoSub aoSup) U))
                          #(v/assert % '(forced_monotonic_predicate aoLink) U)
                          #(do (v/assert % '(aoSup FoK FoA) U {:strength :monotonic})
                               (v/assert % '(aoSub FoK FoB) U {:strength :monotonic}))]
                         #(v/ask? % '(equals FoA FoB) U)))))
  (tu/clear-kb! (tu/test-kb)))

(defn- except-chain
  "The ops that state `sentence`, except it, and — with `retract?` — retract the except:
  one chain, since the except names the handle the assertion allocated and the retraction
  the except's.  `setup` is stated first, in the same chain."
  [setup sentence retract?]
  (let [h (atom nil) x (atom nil)]
    (cond-> [#(doseq [s setup] (v/assert % s 'CxUniverse))
             #(reset! h (v/assert % sentence 'CxUniverse))
             #(reset! x (v/assert % (list 'except (list 'sentexHandle @h)) 'CxUniverse
                                  {:strength :monotonic}))]
      retract? (conj #(v/retract! % @x)))))

(deftest an-except-that-moves-reaches-what-an-equality-or-a-mark-restates
  ;; An equality or a merge mark restates a fact where it is visible, and an `except`
  ;; moves that without the equality or the mark changing label.  While the except stands
  ;; every fact reads as spelled, whether it arrived before the except or after; once the
  ;; except is retracted every fact reads under the normal form, whether it arrived before
  ;; the equality, while the except stands or after (`special/except-move-sweeps`).
  ;; The equality, its except and the except's retraction are one chain, each fact a chain
  ;; of one.
  (let [U 'CxUniverse
        eqn '(equals (oxFatherOf (oxFatherOf ?x)) (oxGrandfatherOf ?x))
        ff  (fn [n] (list 'oxchain (list 'oxFatherOf (list 'oxFatherOf n))))
        g   (fn [n] (list 'oxchain (list 'oxGrandfatherOf n)))
        facts (fn [ss] (mapv (fn [s] [#(v/assert % s U {:strength :monotonic})]) ss))
        reads (fn [kb ss] (into {} (map (fn [s] [s [(v/ask? kb s U)
                                                    (count (v/sentexes-matching kb s U))]]))
                                ss))]
    (testing "a schematic equation"
      (let [observe #(reads % [(ff 'Ann) (g 'Ann) (ff 'Bob) (g 'Bob)])]
        (is (= {(ff 'Ann) [true 1] (g 'Ann) [false 0] (ff 'Bob) [true 1] (g 'Bob) [false 0]}
               (one-outcome-under! "an excepted schematic equation"
                                   (into [(except-chain [] eqn false)]
                                         (facts [(ff 'Ann) (ff 'Bob)]))
                                   observe)))
        (is (= {(ff 'Ann) [true 1] (g 'Ann) [true 1] (ff 'Bob) [true 1] (g 'Bob) [true 1]}
               (one-outcome-under! "a schematic equation whose except is retracted"
                                   (into [(except-chain [] eqn true)]
                                         (facts [(ff 'Ann) (ff 'Bob)]))
                                   observe)))))
    (doseq [eq '[equals sameAs rewriteOf]]
      (testing (str "a ground " eq)
        ;; `OxAlpha` is the representative under all three.  While the except stands, the
        ;; premise stated in the representative's spelling stays readable beside the
        ;; one the merge displaced; once it goes, a fact that arrived under it is merged.
        (is (= '{(oxq OxAlpha) [true 1] (oxq OxBeta) [true 1]}
               (one-outcome-under! (str "an excepted " eq)
                                   (into [(except-chain [] (list eq 'OxAlpha 'OxBeta) false)]
                                         (facts '[(oxq OxAlpha) (oxq OxBeta)]))
                                   #(reads % '[(oxq OxAlpha) (oxq OxBeta)]))))
        (is (= '{(oxr OxAlpha) [true 1] (oxr OxBeta) [true 1]}
               (one-outcome-under! (str "a " eq " whose except is retracted")
                                   (into [(except-chain [] (list eq 'OxAlpha 'OxBeta) true)]
                                         (facts '[(oxr OxBeta)]))
                                   #(reads % '[(oxr OxAlpha) (oxr OxBeta)]))))))
    (doseq [{:keys [label decl setup facts in observe expect]} revived-declarations]
      (testing (str "a " label " mark whose except is retracted")
        (is (= expect
               (one-outcome-under! (str "a " label " mark whose except is retracted")
                                   (into [(except-chain setup decl true)]
                                         (map (fn [f] [#(v/assert % f (or in U)
                                                                  {:strength :monotonic})]))
                                         facts)
                                   observe))
            "every ordering reads what the mark stated first and never excepted reads"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-except-below-the-fact-reads-one-copy-in-every-order
  ;; The facts and the equation are in `CxOxUp`, an except of the equation in `CxOxLow`
  ;; below it, and optionally a second except in `CxOxUp`.  `CxOxLow` reads each fact
  ;; under its stated spelling from one stored copy, and the second except retires the
  ;; copy, whether it arrives before the except below or after it (`special/migrate-into`,
  ;; `special/retired-copy`).
  (let [U     'CxUniverse
        eqn   '(equals (oxFatherOf (oxFatherOf ?x)) (oxGrandfatherOf ?x))
        ff    (fn [n] (list 'oxchain (list 'oxFatherOf (list 'oxFatherOf n))))
        g     (fn [n] (list 'oxchain (list 'oxGrandfatherOf n)))
        chain (fn [excepts retract?]
                (let [h (atom nil) xs (atom {})]
                  (cond-> [#(v/assert % '(genlCx CxOxUp CxUniverse) U {:strength :monotonic})
                           #(v/assert % '(genlCx CxOxLow CxOxUp) U {:strength :monotonic})
                           #(reset! h (v/assert % eqn 'CxOxUp))]
                    true     (into (map (fn [c] #(swap! xs assoc c (v/assert % (list 'except (list 'sentexHandle @h))
                                                                             c {:strength :monotonic}))))
                                   excepts)
                    retract? (conj #(v/retract! % (get @xs 'CxOxLow))))))
        facts [[#(v/assert % (ff 'Ann) 'CxOxUp {:strength :monotonic})]
               [#(v/assert % (ff 'Bob) 'CxOxUp {:strength :monotonic})]]
        observe (fn [kb]
                  (into {} (for [n '[Ann Bob]]
                             [n [(v/ask? kb (ff n) 'CxOxLow) (v/ask? kb (g n) 'CxOxLow)
                                 (count (v/sentexes-matching kb (ff n) 'CxOxLow))
                                 (count (filter #(= (ff n) (v/sentence-of %))
                                                (v/sentexes-in-context kb 'CxOxLow)))]])))
        under (fn [label excepts retract?]
                (one-outcome-under! label (into [(chain excepts retract?)] facts) observe))]
    (is (= '{Ann [true false 1 1] Bob [true false 1 1]}
           (under "an except below the facts" '[CxOxLow] false)))
    (let [retired '{Ann [true false 0 1] Bob [true false 0 1]}]
      (is (= retired (under "an except below, then one in the facts' context" '[CxOxLow CxOxUp] false)))
      (is (= retired (under "an except in the facts' context, then one below" '[CxOxUp CxOxLow] false))))
    (is (= '{Ann [true true 0 0] Bob [true true 0 0]}
           (under "an except below the facts, retracted" '[CxOxLow] true))))
  (tu/clear-kb! (tu/test-kb)))

;; ---- two traces, one KB -------------------------------------------------
;;
;; The tests above permute one set of assertions.  A removal allows the stronger question:
;; two different traces ending at the same knowledge must read the same.  The traces are
;; not permutations of each other, and this is the only way to state what a retraction
;; owes, which is to leave nothing of what it took.

(defn- whole-reading
  "**Everything the KB holds**, as content: every stored sentex's sentence and context,
  whether it is believed, and at what class.  Handle-free by construction — a set keyed
  on content, never on the id assertion order hands out — so two KBs reached by
  different routes compare equal exactly when they hold the same knowledge.

  The scenario-specific `observe`s above name the few sentences their scenario is about,
  which is the right instrument when the question is *did this conclusion survive*.  This
  one is for the confluence tests below, where the question is *is anything left over* —
  and a leftover is by definition a sentence the test did not think to name.  Retraction
  sweeps a solely-supported conclusion's record rather than merely relabelling it (the
  claim `tu/assert-neutral!` makes structurally at every teardown), so a sweep that
  stopped short shows up here as an extra member on one side.  An `except` names its
  target by handle, so a `(sentexHandle H)` is replaced by the sentence and context it names."
  [kb]
  (letfn [(content [s]
            (walk/postwalk #(if (and (seq? %) (= 'sentexHandle (first %)))
                              (let [t (v/sentex kb (second %))]
                                [(content (v/sentence-of t)) (:context t)])
                              %)
                           s))]
    (into #{}
          (map (fn [h]
                 (let [sx (v/sentex kb h)]
                   {:sentence (content (v/sentence-of sx))
                    :context  (:context sx)
                    :believed (v/believed? kb h)
                    :class    (v/defeat-class kb h)})))
          (tu/sentex-ids kb))))

(deftest a-fact-given-back-leaves-the-kb-that-never-had-it
  ;; The plainest confluence claim: a KB that learned an extra fact, derived from it and
  ;; gave it back is the KB that never learned it.  Both sides walk every ordering of
  ;; their own trace first, so a difference between them is a difference between the
  ;; traces and not between two arbitrary orders of one.
  (let [rule      #(v/assert-rule % '[(cfA ?x ?z) (cfB ?z ?y)] '(cfC ?x ?y) 'CxUniverse
                                  {:direction :forward})
        lead      #(v/assert % '(cfA CfOne CfTwo) 'CxUniverse)
        keeper    #(v/assert % '(cfB CfTwo CfThree) 'CxUniverse)
        extra     #(v/assert % '(cfB CfTwo CfFour) 'CxUniverse)
        give-back #(v/retract! % (v/handle-of % '(cfB CfTwo CfFour) 'CxUniverse))
        joins     #(set (map :sentence (v/sentexes-matching % '(cfC ?x ?y) 'CxUniverse)))]
    (testing "the extra fact does work while it stands, so the comparison is not vacuous"
      (let [kb (tu/fresh)]
        (doseq [op [rule lead keeper extra]] (op kb))
        (is (= #{'(cfC CfOne CfThree) '(cfC CfOne CfFour)} (joins kb))
            "both partners join the lead")
        (give-back kb)
        (is (= #{'(cfC CfOne CfThree)} (joins kb))
            "and giving one back takes its join and only its join")))
    (is (= (one-outcome! "never larger" [rule lead keeper] whole-reading)
           (one-outcome-under! "larger, then given back"
                               [[rule] [lead] [keeper] [extra give-back]] whole-reading))
        "a KB that learned a fact and gave it back is the KB that never learned it"))
  (tu/clear-kb! (tu/test-kb)))

;; Each row: a declaration whose derivation waits on a trigger, a fact it reads, the
;; sentences that make the trigger hold, and the memberships the three derive.  The
;; ternary `interArgs` row derives the two other arguments, and each derived membership
;; is a trigger in turn, so its retraction has a support cycle through the fact to sweep.
;; The last row's trigger holds through a subtype and the `genl` edge above it.
(def ^:private trigger-rows
  [["interArg" '(interArg eatsOf 1 carnivore_t 2 meat_t) '(eatsOf Rex Chunk)
    '[(carnivore_t Rex)] '[(meat_t Chunk)]]
   ["interArgAndRest" '(interArgAndRest kindOf 2 animal_t) '(kindOf Farm Rex Oak)
    '[(animal_t Rex)] '[(animal_t Oak)]]
   ["interArgs" '(interArgs kindOf animal_t) '(kindOf Rex Oak Elm)
    '[(animal_t Rex)] '[(animal_t Oak) (animal_t Elm)]]
   ["interArg through a subtype" '(interArg eatsOf 1 carnivore_t 2 meat_t)
    '(eatsOf Rex Chunk) '[(lion_t Rex) (genl lion_t carnivore_t)] '[(meat_t Chunk)]]])

(defn- a-trigger-derives-and-its-retraction-takes-the-derivation!
  "Every row of `trigger-rows` over every ordering, or over `cap` of them.  The trigger's
  type is read when the fact or the declaration arrives, so a trigger arriving last
  reaches back only through the settle (`special/triggered-mints`), and the derivation
  names the trigger so that retracting any part of it withdraws the derivation.  The
  types' edges to `thing` are an op of their own, so the declared type becoming mintable
  last is among the orders.

  An `except` of any ingredient (the declaration, the fact, a trigger part), stated in
  the derivation's context, holds no derivation in any order of its arrival, and
  retracting it leaves the KB that never had it: the `except` moving reaches the
  derivation through `special/except-move-sweeps` in either direction."
  [cap]
  (tu/with-entailing
    (doseq [[label decl fact triggers derived] trigger-rows]
      (let [cx    'CxUniverse
            edges #(doseq [t '[carnivore_t meat_t animal_t lion_t]]
                     (v/assert % (list 'genl t 'thing) cx))
            add   (fn [s] #(v/assert % s cx))
            drop  (fn [s] #(v/retract! % (v/handle-of % s cx)))
            ex    (fn [kb s] (list 'except (sx/sentex-handle (v/handle-of kb s cx))))
            hide  (fn [s] #(v/assert % (ex % s) cx))
            show  (fn [s] #(v/retract! % (v/handle-of % (ex % s) cx)))
            base  [edges (add decl) (add fact)]
            whole (one-outcome! (str label ": the trigger in every order")
                                (into base (map add) triggers) whole-reading cap)
            held? (fn [reading]
                    (some (fn [d] (some #(and (= d (:sentence %)) (:believed %)) reading)) derived))]
        (testing label
          (is (every? (fn [d] (some #(and (= d (:sentence %)) (:believed %)) whole)) derived)
              "the trigger derives the membership in every order")
          (doseq [t triggers]
            (let [others (remove #{t} triggers)
                  never  (one-outcome! (str label ": without " t)
                                       (into base (map add) others) whole-reading cap)]
              (is (not-any? (fn [d] (some #(= d (:sentence %)) never)) derived)
                  (str "nothing derives the membership without " t))
              (is (= never
                     (one-outcome-under! (str label ": " t " given back")
                                         (into [[(add t) (drop t)]]
                                               (map vector)
                                               (into base (map add) others))
                                         whole-reading cap))
                  (str "retracting " t " leaves the KB that never had it"))))
          (doseq [s (into [decl fact] triggers)]
            (let [others (into [[edges]] (comp (remove #{s}) (map #(vector (add %))))
                               (into [decl fact] triggers))]
              (is (not (held? (one-outcome-under! (str label ": " s " excepted")
                                                  (conj others [(add s) (hide s)])
                                                  whole-reading cap)))
                  (str "an except of " s " holds no derivation in any order"))
              (is (= whole
                     (one-outcome-under! (str label ": " s " excepted and given back")
                                         (conj others [(add s) (hide s) (show s)])
                                         whole-reading cap))
                  (str "retracting the except of " s " leaves the KB that never had it")))))))
    (tu/clear-kb! (tu/test-kb))))

(deftest ^:slow a-trigger-derives-in-every-order-and-its-retraction-takes-the-derivation
  (a-trigger-derives-and-its-retraction-takes-the-derivation! nil))

(deftest a-trigger-derives-in-sampled-orders-and-its-retraction-takes-the-derivation
  ;; the `:default` twin of the walk above
  (a-trigger-derives-and-its-retraction-takes-the-derivation! 6))

(deftest a-context-edge-that-brings-an-except-into-view-takes-the-derivation-in-every-order
  ;; The `except` of the trigger is stated in CxEdHid, beside the fact's CxEdLow; the
  ;; `(genlCx CxEdLow CxEdHid)` edge makes CxEdLow see it, so the edge's arrival withdraws
  ;; the derivation and its retraction draws it again (`special/recheck-except-ancestors`,
  ;; scoped to the contexts under the edge's `sub`).
  (tu/with-entailing
    (let [U     'CxUniverse
          trig  '(carnivore_t Rex)
          setup #(do (doseq [t '[carnivore_t meat_t]] (v/assert % (list 'genl t 'thing) U))
                     (doseq [c '[CxEdLow CxEdHid]] (v/assert % (list 'genlCx c U) U)))
          add   (fn [s c] #(v/assert % s c))
          hide  #(v/assert % (list 'except (sx/sentex-handle (v/handle-of % trig U))) 'CxEdHid)
          edge  '(genlCx CxEdLow CxEdHid)
          drop  #(v/retract! % (v/handle-of % edge U))
          base  [[setup] [(add '(interArg eatsOf 1 carnivore_t 2 meat_t) U)]
                 [(add '(eatsOf Rex Chunk) 'CxEdLow)] [(add trig U) hide]]
          held? (fn [reading]
                  (some #(and (= '(meat_t Chunk) (:sentence %)) (= 'CxEdLow (:context %))
                              (:believed %))
                        reading))
          never (one-outcome-under! "no edge" base whole-reading ordering-sample)]
      (is (held? never) "CxEdLow derives while it does not see the except")
      (is (not (held? (one-outcome-under! "the edge" (conj base [(add edge U)]) whole-reading
                                          ordering-sample)))
          "the edge withdraws the derivation in every order")
      (is (= never (one-outcome-under! "the edge given back" (conj base [(add edge U) drop])
                                       whole-reading ordering-sample))
          "retracting the edge leaves the KB that never had it")))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-taxonomy-edge-put-back-is-the-edge-that-never-left
  ;; The round trip over state a retraction has to rebuild rather than relabel.  A `genl`
  ;; edge is a cached closure and a reference count, not a JTMS label
  ;; (`vaelii.taxonomy-teardown-test`).  Assert, retract, assert again: the closure, the
  ;; membership it fans out to and the rule it lets fire must land where a single assert
  ;; would put them, in every interleaving with the member and the rule.
  ;;
  ;; Both sides assert at the entry point's own class: the class is not inherited across a
  ;; round trip (`a-re-assert-never-downgrades-a-premises-class`), so a `:monotonic` original
  ;; would compare against that decision.
  (let [edge    #(v/assert % '(genl cfdog_t cfmammal_t) 'CxUniverse)
        drop-it #(v/retract! % (v/handle-of % '(genl cfdog_t cfmammal_t) 'CxUniverse))
        member  #(v/assert % '(cfdog_t CfRex) 'CxUniverse)
        rule    #(v/assert % '(implies (cfmammal_t ?x) (cf_breathes ?x)) 'CxUniverse {:direction :forward})
        observe (fn [kb]
                  {:records (whole-reading kb)
                   :genl    (v/genl? kb 'cfdog_t 'cfmammal_t)
                   :specs   (v/specs kb 'cfmammal_t)
                   :types   (set (v/types-of kb 'CfRex))})
        once    (one-outcome! "the edge asserted once" [edge member rule] observe)
        round   (one-outcome-under! "the edge round-tripped"
                                    [[edge drop-it edge] [member] [rule]] observe)]
    (testing "the edge is required, so the comparison is not vacuous"
      (is (true? (:genl once)))
      (is (contains? (:specs once) 'cfdog_t) "the closure fans the subtype in")
      (is (contains? (set (map :sentence (:records once))) '(cf_breathes CfRex))
          "and a rule stated over the supertype reaches the member through it"))
    (is (= once round)
        "an edge retracted and re-asserted leaves what a single assert would have"))
  (tu/clear-kb! (tu/test-kb)))

(deftest two-supports-can-be-withdrawn-in-either-order
  ;; The first scenario to interleave two removals.  Two rules conclude the same sentence
  ;; from two facts: withdrawing either leaves it standing on the other, withdrawing both
  ;; takes it.  A sweep collecting a closure without looking for a surviving witness fails
  ;; the first retraction; one leaving a justification behind fails the second.
  ;;
  ;; 180 orderings, not the two the withdrawal order gives: a rule arriving after the fact it
  ;; would have fired on must catch up, and a rule arriving after both retractions has nothing
  ;; to fire on.
  (let [rule-p #(v/assert-rule % '[(cf_p ?x)] '(cf_q ?x) 'CxUniverse {:direction :forward})
        rule-r #(v/assert-rule % '[(cf_r ?x)] '(cf_q ?x) 'CxUniverse {:direction :forward})
        add-p  #(v/assert % '(cf_p CfSubj) 'CxUniverse)
        drop-p #(v/retract! % (v/handle-of % '(cf_p CfSubj) 'CxUniverse))
        add-r  #(v/assert % '(cf_r CfSubj) 'CxUniverse)
        drop-r #(v/retract! % (v/handle-of % '(cf_r CfSubj) 'CxUniverse))
        holds? #(boolean (seq (v/sentexes-matching % '(cf_q CfSubj) 'CxUniverse)))]
    (testing "a withdrawal leaves the conclusion standing on the other witness"
      (doseq [[first-drop second-drop] [[drop-p drop-r] [drop-r drop-p]]]
        (let [kb (tu/empty-kb)]
          (doseq [op [rule-p rule-r add-p add-r]] (op kb))
          (is (holds? kb) "two witnesses")
          (first-drop kb)
          (is (holds? kb) "one witness left, and one is enough")
          (second-drop kb)
          (is (not (holds? kb)) "and none left is none"))))
    (let [end (one-outcome-under! "both supports withdrawn"
                                  [[add-p drop-p] [add-r drop-r] [rule-p] [rule-r]]
                                  (fn [kb] {:records    (whole-reading kb)
                                            :conclusion (holds? kb)})
                                  nil tu/empty-kb)]
      (is (false? (:conclusion end))
          "the one outcome is the conclusion gone, not the conclusion kept")
      (is (= 2 (count (:records end)))
          "and what is left is the two rules — no fact, no conclusion, no orphan")))
  (tu/clear-kb! (tu/test-kb)))

;; ---- the taxonomy caches follow suit ------------------------------------

(deftest genl-closure-is-order-independent
  ;; The cached closures are derived state, so they must land in the same place
  ;; whatever order the edges and their defeater arrive in.
  (let [ops [#(v/assert % '(genl sub_t mid_t) 'CxUniverse)
             #(v/assert % '(genl mid_t super_t) 'CxUniverse)
             #(v/assert % '(sub_t Ind1) 'CxUniverse)]
        observe (fn [kb] {:isa (v/isa? kb 'Ind1 'super_t)})]
    (is (= #{{:isa true}} (outcomes (permutations ops) observe))
        "transitive membership does not depend on which edge was asserted first"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-that-subsumes-is-order-independent
  ;; Matching fans an antecedent over its spec closure, so a `genl` edge changes which
  ;; antecedents the stored facts satisfy.  Firing the rules keyed on `genl` is not
  ;; re-firing the rules the edge connected: `special/subsumption-seeds` supplies the
  ;; latter, and without it `(breathes Muffet)` derives only in the orders putting the edge
  ;; before the fact.
  ;;
  ;; The rule is stated over `thing`, the top of the two-edge closure `dog_t ⊑ animal_t ⊑
  ;; thing`, so `one-outcome-necessarily!` holds both edges to account.  A rule over
  ;; `animal_t` would leave `animal_t ⊑ thing` moving no field of the reading.
  (let [ops [#(v/assert % '(genl animal_t thing) 'CxUniverse)
             #(v/assert % '(genl dog_t animal_t) 'CxUniverse)
             #(v/assert % '(implies (thing ?x) (breathes ?x)) 'CxUniverse {:direction :forward})
             #(v/assert % '(dog_t Muffet) 'CxUniverse)]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(breathes Muffet) 'CxUniverse)))})]
    (is (= {:derived true} (one-outcome-necessarily! "subsumption firing" ops observe))
        "and the one outcome is the conclusion, not the silence"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-that-sees-across-a-context-edge-is-order-independent
  ;; The other closure.  Matching fans an antecedent up the visibility ancestor set, so a
  ;; `genlCx` edge changes which facts a stored rule sees, and `special/visibility-seeds`
  ;; re-joins the rules the edge gave a wider view.  Without it `(v_seen_p VA)` derives only
  ;; when the edge arrives before the rule or the fact.  The rule sees the fact through the
  ;; one `(genlCx CxVLow CxVMid)` edge, so `one-outcome-necessarily!` holds the edge to
  ;; account.
  (let [ops [#(v/assert % '(genlCx CxVLow CxVMid) 'CxUniverse)
             #(v/assert % '(v_fact_p VA) 'CxVMid)
             #(v/assert % '(implies (v_fact_p ?x) (v_seen_p ?x)) 'CxVLow {:direction :forward})]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(v_seen_p VA) 'CxVLow)))})]
    (is (= {:derived true} (one-outcome-necessarily! "visibility firing" ops observe))
        "a rule fires off what its context can see, whenever it was told it could"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-context-edge-given-back-is-the-edge-that-never-came
  ;; The removal twin of the test above, in four ops: the same rule and fact, and the
  ;; edge asserted and then retracted.  The retraction names the handle its assertion
  ;; allocated, so the two are one chain and the rule and the fact interleave around it —
  ;; twelve orderings.  Retracting before either arrives must leave nothing for them to
  ;; fire; retracting after both must withdraw the firing.  In all twelve, `observe`
  ;; returns what it returns over the rule and the fact alone.
  (let [edge    '(genlCx CxVrLow CxVrMid)
        fact    #(v/assert % '(vr_fact_p VrA) 'CxVrMid)
        rule    #(v/assert % '(implies (vr_fact_p ?x) (vr_seen_p ?x)) 'CxVrLow {:direction :forward})
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(vr_seen_p VrA) 'CxVrLow)))})
        never   (one-outcome! "no edge" [fact rule] observe)]
    (is (= {:derived false} never) "without the edge the rule cannot see the fact")
    (is (= {:derived true} (one-outcome! "the edge" [#(v/assert % edge 'CxUniverse) fact rule]
                                         observe))
        "the edge alone is what draws the conclusion")
    (is (= never (one-outcome-under! "the edge given back"
                                     [[#(v/assert % edge 'CxUniverse)
                                       #(v/retract! % (v/handle-of % edge 'CxUniverse))]
                                      [fact] [rule]]
                                     observe))
        "retracting the edge leaves the KB that never had it, in every interleaving"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-merge-seen-through-a-context-edge-given-back-is-the-merge-that-never-came
  ;; Two `:monotonic` facts a mark merges over, one in each of two contexts, and a reader
  ;; below both that sees each through its own `genlCx` edge.  The merge drawn at the
  ;; reader rests on both edges, so retracting the edge to one fact leaves the KB that
  ;; never had that edge, in every interleaving.
  (doseq [mark '[functional anti_symmetric]]
    (tu/with-terms [relOf Tom MumA MumB CxLeft CxRight CxBottom]
      (let [[s1 s2] (if (= 'functional mark)
                      [(list relOf Tom MumA) (list relOf Tom MumB)]
                      [(list relOf MumA MumB) (list relOf MumB MumA)])
            mono    {:strength :monotonic}
            edge    (list 'genlCx CxBottom CxRight)
            base    [#(v/assert % (list mark relOf) CxBottom mono)
                     #(v/assert % s1 CxLeft mono)
                     #(v/assert % s2 CxRight mono)
                     #(v/assert % (list 'genlCx CxBottom CxLeft) 'CxUniverse)]
            put     #(v/assert % edge 'CxUniverse)
            observe (fn [kb] {:at-reader (v/same-class? kb MumA MumB CxBottom)
                              :anywhere  (v/same-class? kb MumA MumB)})
            never   (one-outcome! (str mark ", no edge") base observe ordering-sample)]
        (is (= {:at-reader false :anywhere false} never))
        (is (= {:at-reader true :anywhere true}
               (one-outcome! (str mark ", the edge") (conj base put) observe ordering-sample))
            "the edge is what lets the reader see both facts")
        (is (= never (one-outcome-under! (str mark ", the edge given back")
                                         (conj (mapv vector base)
                                               [put #(v/retract! % (v/handle-of % edge 'CxUniverse))])
                                         observe ordering-sample))
            (str mark ": retracting the edge takes the merge back")))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-subsumed-firing-across-a-context-edge-is-order-independent
  ;; Both closures at once.  `special/visibility-seeds` enumerates from `:rule-antecedents`,
  ;; so a rule taking `(vs_dog_t ?x)` sends it to the facts filed under `vs_dog_t`, while the
  ;; answering fact is filed under `vs_terrier_t` and matchable only down the `genl` spec fan
  ;; (`rule-key-functors` walks it).  The `(genlCx CxSLow CxSMid)` edge arriving last must
  ;; re-join the rule over a fact one type below the antecedent it names.  All four
  ;; sentences are necessary: the edge for visibility, the `genl` edge for the spec fan, the
  ;; fact and the rule.
  (let [ops [#(v/assert % '(genlCx CxSLow CxSMid) 'CxUniverse)
             #(v/assert % '(genl vs_terrier_t vs_dog_t) 'CxSMid {:strength :monotonic})
             #(v/assert % '(vs_terrier_t SRex) 'CxSMid {:strength :monotonic})
             #(v/assert % '(implies (vs_dog_t ?x) (vs_seen_p ?x)) 'CxSLow {:direction :forward})]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(vs_seen_p SRex) 'CxSLow)))})]
    (is (= {:derived true} (one-outcome-necessarily! "subsumed visibility firing" ops observe ordering-sample))
        "a rule fires off a subtype of what its antecedent names, in any arrival order"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-negated-antecedent-firing-across-a-context-edge-is-order-independent
  ;; The negated-antecedent twin of the visibility case: `special/visibility-seeds` looks up a
  ;; negated antecedent's rule key `[:not v_neg_p]` in the predicate extent, which nothing is
  ;; written under, so a `genlCx` edge arriving after the negative fact must still re-join
  ;; the rule.  `(v_neg_seen_p VA)` derives in every arrival order.  The rule reaches the
  ;; negative fact through the one `(genlCx CxVNLow CxVNMid)` edge, so the edge is necessary.
  (let [ops [#(v/assert % '(genlCx CxVNLow CxVNMid) 'CxUniverse)
             #(v/assert % '(not (v_neg_p VA)) 'CxVNMid {:strength :monotonic})
             #(v/assert % '(implies (not (v_neg_p ?x)) (v_neg_seen_p ?x)) 'CxVNLow {:direction :forward})]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(v_neg_seen_p VA) 'CxVNLow)))})]
    (is (= {:derived true} (one-outcome-necessarily! "negated visibility firing" ops observe))
        "a rule with a negated antecedent fires off what its context can see, in any order"))
  (tu/clear-kb! (tu/test-kb)))

(defn- a-late-edge-withdraws-what-the-blocker-blocks!
  "Walk every ordering of `rule` and `(le_p LeA)` in `k` and `(le_q LeA)` in the sibling
  `CxLeBlocker`, first without and then with `(genlCx k CxLeBlocker)`.  Without the edge
  `k` cannot see the blocker, so `(le_r LeA)` is derived; with it the blocker is visible
  and the conclusion is withdrawn, whichever of the four arrived last.

  Two `one-outcome!` walks, not `one-outcome-necessarily!`: the rule and the `le_p` fact
  are redundant for the withheld conclusion — dropping either keeps it absent — so the
  edge-free walk is what shows both do work, as the `naf-over-a-merged-term` test above
  records for the same shape."
  [label rule k]
  (let [base    [#(v/assert % rule k {:direction :forward})
                 #(v/assert % '(le_p LeA) k)
                 #(v/assert % '(le_q LeA) 'CxLeBlocker)]
        edge    #(v/assert % (list 'genlCx k 'CxLeBlocker) 'CxUniverse)
        observe (fn [kb]
                  (let [h (v/handle-of kb '(le_r LeA) k)]
                    {:derived (boolean (and h (v/believed? kb h)))}))]
    (is (= {:derived true} (one-outcome! (str label ", no edge") base observe))
        "the blocker in a sibling context is invisible, so the rule fires")
    (is (= {:derived false} (one-outcome! label (conj base edge) observe))
        "the edge makes the blocker visible, so the conclusion is withdrawn in every order"))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-unknown-antecedent-reads-a-blocker-a-late-context-edge-reveals
  ;; A context sees nothing of a sibling, so an `(unknown S)` antecedent there holds over
  ;; an `S` stored in the sibling.  Wiring the context under the sibling afterwards makes
  ;; `S` visible, and the firing the edge-free state licensed has to be swept, exactly as
  ;; when the edge arrived first.
  (a-late-edge-withdraws-what-the-blocker-blocks!
   "unknown under a late edge"
   '(set/forwardRule (implies (and (le_p ?x) (unknown (le_q ?x))) (le_r ?x)))
   'CxLateNafK))

(deftest an-exception-reads-a-blocker-a-late-context-edge-reveals
  ;; The `exceptWhen` spelling of the same claim: the exception query is asked from the
  ;; rule's context, so the edge that widens that context's ancestor set decides it.
  (a-late-edge-withdraws-what-the-blocker-blocks!
   "exceptWhen under a late edge"
   '(exceptWhen (le_q ?x) (set/forwardRule (implies (le_p ?x) (le_r ?x))))
   'CxLateExcK))

(deftest a-rule-above-fires-on-the-facts-of-a-context-newly-wired-under-it
  ;; the other direction of the same edge, and the one that survives a fix taking only
  ;; the first: a rule stated *above* applies in every context that sees it, so wiring a
  ;; new context under it hands the rule that context's own facts and places
  ;; the conclusion there.  Seeding is by fact, so it has to reach both the fact-above case
  ;; the sibling above covers and this rule-above case.  Three sentences: the rule in
  ;; `CxXMid` reaches `CxXLow`'s fact through the one `(genlCx CxXLow CxXMid)` edge, so the
  ;; edge is necessary and this runs under `one-outcome-necessarily!`.
  (let [ops [#(v/assert % '(genlCx CxXLow CxXMid) 'CxUniverse)
             #(v/assert % '(x_fact_p XB) 'CxXLow)
             #(v/assert % '(implies (x_fact_p ?x) (x_seen_p ?x)) 'CxXMid {:direction :forward})]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(x_seen_p XB) 'CxXLow)))})]
    (is (= {:derived true} (one-outcome-necessarily! "inherited-rule firing" ops observe))
        "a rule above is inherited into a context wired under it, whenever that happened"))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a context edge pairs with what the lower context already saw -------
;;
;; The tests above wire two contexts, with the rule and the fact at the edge's two ends.  An
;; edge `(genlCx sub super)` also grows the view of a context that already sees more than
;; `sub`, through a second edge of `sub` or a second parent of a context below it.  A new
;; pairing can take one ingredient from `super`'s ancestor set and the other from one of
;; those, so the wiring edges go among the permuted ops here, each last in some ordering.

(defn- a-late-edge-pairs-with-the-rest-of-the-view!
  "Walk every ordering of `wiring`, `fact` asserted in `fact-cx` and `(implies ante
  (ve_flies_p ?x))` asserted forward in `rule-cx`, and assert that `(ve_flies_p VeTweety)`
  is visible from `reader` in every one, with every op necessary."
  [label wiring [fact fact-cx] [ante rule-cx] reader]
  (let [ops (into (mapv (fn [[sub super]]
                          #(v/assert % (list 'genlCx sub super) 'CxUniverse))
                        wiring)
                  [#(v/assert % fact fact-cx {:strength :monotonic})
                   #(v/assert % (list 'implies ante '(ve_flies_p ?x)) rule-cx {:direction :forward})])
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(ve_flies_p VeTweety) reader)))})]
    (is (= {:derived true} (one-outcome-necessarily! label ops observe))
        "the conclusion is visible from the lower context whichever edge arrived last"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-late-edge-hands-a-rule-a-fact-the-sub-sees-through-another-edge
  ;; `CxVeA` sees `CxVeP`, then `(genlCx CxVeA CxVeB)` hands it the rule in `CxVeB`.  The
  ;; fact sits in `CxVeP`, in neither the edge's ancestor set nor its descendant set.
  (a-late-edge-pairs-with-the-rest-of-the-view!
   "chain, rule above the new edge"
   '[[CxVeA CxVeP] [CxVeA CxVeB]]
   '[(ve_bird_t VeTweety) CxVeP]
   '[(ve_bird_t ?x) CxVeB]
   'CxVeA))

(deftest a-late-edge-hands-a-fact-to-a-rule-the-sub-sees-through-another-edge
  ;; The other assignment: the rule in `CxVeP` is visible from `CxVeA` without being
  ;; stated anywhere below `CxVeA`, and the new edge hands it the fact in `CxVeB`.
  (a-late-edge-pairs-with-the-rest-of-the-view!
   "chain, fact above the new edge"
   '[[CxVeA CxVeP] [CxVeA CxVeB]]
   '[(ve_bird_t VeTweety) CxVeB]
   '[(ve_bird_t ?x) CxVeP]
   'CxVeA))

(deftest a-late-edge-hands-a-rule-a-fact-a-lower-context-sees-through-another-parent
  ;; The diamond: `CxVeC` sees `CxVeA` and `CxVeD`, and `(genlCx CxVeA CxVeB)` hands
  ;; `CxVeC` the rule in `CxVeB`.  The fact in `CxVeD` is visible from `CxVeC` only, and
  ;; `CxVeC` is the one context where the two meet.
  (a-late-edge-pairs-with-the-rest-of-the-view!
   "diamond, rule above the new edge"
   '[[CxVeC CxVeA] [CxVeC CxVeD] [CxVeA CxVeB]]
   '[(ve_bird_t VeTweety) CxVeD]
   '[(ve_bird_t ?x) CxVeB]
   'CxVeC))

(deftest a-late-edge-hands-a-fact-to-a-rule-a-lower-context-sees-through-another-parent
  (a-late-edge-pairs-with-the-rest-of-the-view!
   "diamond, fact above the new edge"
   '[[CxVeC CxVeA] [CxVeC CxVeD] [CxVeA CxVeB]]
   '[(ve_bird_t VeTweety) CxVeB]
   '[(ve_bird_t ?x) CxVeD]
   'CxVeC))

(deftest a-late-edge-hands-a-rule-a-subtype-fact-the-sub-sees-through-another-edge
  ;; The chain again, with the fact one type below the antecedent the rule names, so the
  ;; seed is found down `rule-key-functors`' spec fan and not under the
  ;; antecedent's own functor.
  (let [ops [#(v/assert % '(genlCx CxVtA CxVtP) 'CxUniverse)
             #(v/assert % '(genlCx CxVtA CxVtB) 'CxUniverse)
             #(v/assert % '(genl vt_penguin_t vt_bird_t) 'CxVtP {:strength :monotonic})
             #(v/assert % '(vt_penguin_t VtPingu) 'CxVtP {:strength :monotonic})
             #(v/assert % '(implies (vt_bird_t ?x) (vt_feathered_p ?x)) 'CxVtB {:direction :forward})]
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb '(vt_feathered_p VtPingu) 'CxVtA)))})]
    (is (= {:derived true} (one-outcome-necessarily! "chain through a type" ops observe))
        "a rule fires off a subtype fact the lower context saw first, whichever edge came last"))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a context edge hands a rule a datum that licenses it ----------------
;;
;; The same wiring, where the ingredient the edge hands over is one the rule's antecedent
;; is not stated on: a permuting mark, a hop of a transitive walk or the declaration that
;; turns the walk on, a preservation declaration or the `genl` edge it inherits across, a
;; unit table a computed comparison reads.  Each re-joins the rule in full when it arrives
;; (`chain/fire-rules-for`), here before the edge that lets the rule's reader see it.

(defn- a-late-edge-reaches-what-the-view-licenses!
  "Walk every ordering of `wiring`, each `[sub super]` or a vector of them asserted as one
  op, and `content`, each `[sentence context]` with a rule asserted forward and a vector
  of sentences asserted as one op, and assert that `goal` is visible from `reader` in
  every one, with every op necessary."
  [label wiring content goal reader]
  (let [put (fn [kb s cx]
              (if (= 'implies (first s))
                (v/assert kb s cx {:direction :forward})
                (v/assert kb s cx {:strength :monotonic})))
        edge (fn [kb [sub super]] (v/assert kb (list 'genlCx sub super) 'CxUniverse))
        ops (into (mapv (fn [w]
                          (if (vector? (first w))
                            (fn [kb] (doseq [e w] (edge kb e)))
                            #(edge % w)))
                        wiring)
                  (map (fn [[s cx]]
                         (if (vector? s)
                           (fn [kb] (doseq [x s] (put kb x cx)))
                           #(put % s cx))))
                  content)
        observe (fn [kb]
                  {:derived (boolean (seq (v/sentexes-matching kb goal reader)))})]
    (is (= {:derived true} (one-outcome-necessarily! label ops observe))
        "the conclusion is visible from the lower context whichever edge arrived last"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-late-edge-pairs-two-facts-under-a-rule-both-parents-saw
  ;; The rule sits above both parents of the diamond, so the edge hands it nothing: what
  ;; is new is the pair of facts, one on each side, that only `CxRjBoth` sees together.
  ;; Both parents sit under `CxRjTop`, wired as one op since either edge alone shows
  ;; `CxRjBoth` the rule.
  (a-late-edge-reaches-what-the-view-licenses!
   "diamond, two facts under a common rule"
   '[[CxRjBoth CxRjP] [CxRjBoth CxRjQ] [[CxRjP CxRjTop] [CxRjQ CxRjTop]]]
   '[[(rj_left RjX) CxRjP]
     [(rj_right RjX) CxRjQ]
     [(implies (and (rj_left ?x) (rj_right ?x)) (rj_both ?x)) CxRjTop]]
   '(rj_both RjX)
   'CxRjBoth))

(deftest a-late-edge-hands-a-rule-a-fact-a-symmetric-mark-rearranges
  ;; The mark is global, so the edge hands over the fact the mark reads in the other order.
  (a-late-edge-reaches-what-the-view-licenses!
   "symmetric mark"
   '[[CxRjA CxRjQ] [CxRjA CxRjR]]
   '[[(symmetric rjSib) CxUniverse]
     [(rjSib RjB RjA) CxRjQ]
     [(implies (rjSib RjA ?y) (rj_kin_p ?y)) CxRjR]]
   '(rj_kin_p RjB)
   'CxRjA))

(deftest a-late-edge-hands-a-rule-a-hop-of-a-transitive-walk
  (a-late-edge-reaches-what-the-view-licenses!
   "transitive hop"
   '[[CxRjA CxRjQ] [CxRjA CxRjR]]
   '[[(transitive rjCauses) CxRjR]
     [(rjCauses RjA RjB) CxRjR]
     [(rjCauses RjB RjC) CxRjQ]
     [(implies (rjCauses RjA ?c) (rj_traced_p ?c)) CxRjR]]
   '(rj_traced_p RjC)
   'CxRjA))

(deftest a-late-edge-hands-a-rule-the-declaration-that-turns-a-walk-on
  (a-late-edge-reaches-what-the-view-licenses!
   "transitive declaration"
   '[[CxRjA CxRjM] [CxRjA CxRjR]]
   '[[(transitive rjCauses) CxRjM]
     [(rjCauses RjA RjB) CxRjR]
     [(rjCauses RjB RjC) CxRjR]
     [(implies (rjCauses RjA ?c) (rj_traced_p ?c)) CxRjR]]
   '(rj_traced_p RjC)
   'CxRjA))

(deftest a-late-edge-hands-a-rule-the-genl-edge-a-preserved-claim-inherits-across
  (a-late-edge-reaches-what-the-view-licenses!
   "preserved claim, genl edge"
   '[[CxRjA CxRjP] [CxRjA CxRjR]]
   '[[(genl rj_chi_t rj_dog_t) CxRjP]
     [(transitiveInArgInverse rjLarger 1 genl) CxRjR]
     [(rjLarger rj_dog_t rj_cat_t) CxRjR]
     [(implies (rjLarger rj_chi_t ?y) (rj_outw_p ?y)) CxRjR]]
   '(rj_outw_p rj_cat_t)
   'CxRjA))

(deftest a-late-edge-hands-a-rule-the-declaration-a-preserved-claim-inherits-by
  (a-late-edge-reaches-what-the-view-licenses!
   "preserved claim, declaration"
   '[[CxRjA CxRjM] [CxRjA CxRjR]]
   '[[(transitiveInArgInverse rjLarger 1 genl) CxRjM]
     [(genl rj_chi_t rj_dog_t) CxRjR]
     [(rjLarger rj_dog_t rj_cat_t) CxRjR]
     [(implies (rjLarger rj_chi_t ?y) (rj_outw_p ?y)) CxRjR]]
   '(rj_outw_p rj_cat_t)
   'CxRjA))

(deftest a-late-edge-hands-a-rule-the-unit-table-a-comparison-reads
  (a-late-edge-reaches-what-the-view-licenses!
   "unit table"
   '[[CxRjA CxRjT] [CxRjA CxRjU]]
   '[[[(dimensionOf RjGramme RjHeft)
       (dimensionOf RjKilo RjHeft)
       (conversionFactor RjGramme RjKilo 0.001)
       (conversionFactor RjKilo RjKilo 1)]
      CxRjT]
     [(rjMass RjWhale (QuantityFn 5000 RjGramme)) CxRjU]
     [(implies (and (rjMass ?x ?q) (quantityGreaterThan ?q (QuantityFn 1 RjKilo)))
               (rj_heavy_p ?x))
      CxRjU]]
   '(rj_heavy_p RjWhale)
   'CxRjA))

;; ---- a context edge widens what a merge reaches -------------------------

(defn- merged-spelling-observe
  "The reading a merge-across-a-context-edge scenario is judged by: the sentences the
  KB actually answers with on `pred`, both spellings asked at the backward entry point, and
  the partition itself.

  All three are needed and none of them alone is.  A sentex whose spelling a merge
  retired stays *believed* — supersession subtracts reported belief, not the label — so
  a belief reading alone calls two orderings equal while one of them answers no query at
  all.  The partition is read beside them because it is the half that cannot vary here:
  it agrees in every ordering, so a disagreement in the other two names **migration**
  rather than the closure."
  [pred old new ctx]
  (fn [kb]
    {:answered (set (map :sentence (v/sentexes-matching kb (list pred '?x) ctx)))
     :asked    [(v/ask? kb (list pred old) ctx) (v/ask? kb (list pred new) ctx)]
     :equiv    (v/equiv-class kb old ctx)}))

(deftest a-merge-above-a-context-edge-restates-the-facts-it-newly-reaches
  ;; An equality applies where it is visible, so which sentexes it restates depends on the
  ;; `genlCx` ancestor set.  `(equals MTom MThomas)` in `CxMUp` cannot displace `(m_fact_p
  ;; MTom)` in `CxMLow` until `(genlCx CxMLow CxMUp)` is in.  `special/migrate-under-context-edge`
  ;; restates the fact; without it the two orderings that wire the contexts last keep the
  ;; spelling `CxMLow` stored, believed and answering no query under either name.  The
  ;; supersession reconcile cannot cover it: an entry there is only dropped or restated, and
  ;; this one was never written.
  (let [ops [#(v/assert % '(genlCx CxMLow CxMUp) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(equals MTom MThomas) 'CxMUp {:strength :monotonic})
             #(v/assert % '(m_fact_p MTom) 'CxMLow {:strength :monotonic})]]
    (is (= {:answered '#{(m_fact_p MThomas)} :asked [true true] :equiv '#{MTom MThomas}}
           (one-outcome-necessarily! "a merge above a context edge" ops
                                     (merged-spelling-observe 'm_fact_p 'MTom 'MThomas 'CxMLow)))
        "the reader that newly sees the merge reads the fact under the name it elected"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-merge-below-a-context-edge-restates-the-facts-it-newly-sees
  ;; The other direction of the same edge, and the one a fix taking only the first
  ;; leaves broken: the merge sits in `CxNLow` and the fact above it in `CxNUp`, so what
  ;; the edge newly hands the reader is the *fact* rather than the merge.  `CxNUp` has
  ;; been told nothing and keeps its own spelling; `CxNLow` elects the representative and
  ;; owes a restatement of its own.
  (let [ops [#(v/assert % '(genlCx CxNLow CxNUp) 'CxUniverse {:strength :monotonic})
             #(v/assert % '(equals NTom NThomas) 'CxNLow {:strength :monotonic})
             #(v/assert % '(n_fact_p NTom) 'CxNUp {:strength :monotonic})]
        observe (fn [kb]
                  (assoc ((merged-spelling-observe 'n_fact_p 'NTom 'NThomas 'CxNLow) kb)
                         :above (set (map :sentence
                                          (v/sentexes-matching kb '(n_fact_p ?x) 'CxNUp)))))]
    (is (= {:answered '#{(n_fact_p NThomas)} :asked [true true] :equiv '#{NTom NThomas}
            :above '#{(n_fact_p NTom)}}
           (one-outcome-necessarily! "a merge below a context edge" ops observe))
        "the reader below restates the fact for itself and leaves the original where it lives"))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a context edge widens what a mark derives, not only what it restates -
;;
;; The two tests above cover a stored `equals` becoming newly visible.  These cover the case
;; `special/equate-under-context-edge` closes: no `equals` exists until the widened ancestor
;; set makes two `functional` (or `anti_symmetric`) fillers jointly visible for the first
;; time.  The mark, the two fillers and the `genlCx` edge are the fourth arrival order of
;; one merge, beside `derive-functional-equalities`, `equate-existing` and
;; `equate-under-edge`.
;;
;; Not a free permutation of all four.  `one-outcome!` over the 24 orderings reds on the six
;; where the filler in the wider context (`CxFuUp`) is asserted last, after the mark, the
;; other filler and the edge.  That gap is in the fact-arrives trigger: `core.clj`'s
;; `derive-functional-equalities` call scopes the clash search to the arriving fact's own
;; context, never to a reader below it that sees that context through a standing `genlCx`
;; edge.  These rows keep the edge last, with the mark and both fillers free before it
;; (issue #43); the six unaffected orderings are green.
(defn- one-outcome-edge-last!
  "`one-outcome!`'s reading, restricted to the orderings that put `edge-op` **last**
  after every permutation of `free-ops` — the shape `one-outcome!` cannot express, since
  its chains interleave freely rather than fixing one op at the tail of every walk.
  Built from the namespace's own `permutations` and `outcome-census` rather than a new
  helper of its own, since one caller does not earn a third combinator beside
  `one-outcome!` / `one-outcome-under!`."
  [label free-ops edge-op observe]
  (let [trials (mapv #(conj (vec %) edge-op) (permutations free-ops))
        census (outcome-census trials observe)]
    (is (= 1 (count census))
        (str label ": " (count census) " distinct outcomes across " (count trials)
             " orderings with the edge last —" (census-report census)))
    (key (first (sort-by (comp :at val) census)))))

(deftest a-functional-mark-derives-when-a-context-edge-arrives-last
  (let [mark    #(v/assert % '(functional fuP) 'CxFuUp)
        fact-up #(v/assert % '(fuP FuTom FuV1) 'CxFuUp {:strength :monotonic})
        fact-lo #(v/assert % '(fuP FuTom FuV2) 'CxFuLow {:strength :monotonic})
        edge    #(v/assert % '(genlCx CxFuLow CxFuUp) 'CxUniverse {:strength :monotonic})
        observe (fn [kb]
                  {:merged (boolean (v/same-class? kb 'FuV1 'FuV2 'CxFuLow))
                   :equals (some? (v/handle-of kb '(equals FuV1 FuV2) 'CxFuLow))})]
    (is (= {:merged true :equals true}
           (one-outcome-edge-last! "functional mark, context edge arriving last"
                                   [mark fact-up fact-lo] edge observe))
        "whichever order the mark and the two fillers arrived in, the reader below
         derives the equality once the edge that joins it to both lands — matching what
         `equate-existing` and `equate-under-edge` already guarantee for their own
         arrival orders"))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-antisymmetric-mark-derives-when-a-context-edge-arrives-last
  ;; The antisymmetric twin, over a converse pair instead of two fillers of one argument
  ;; — `relation_properties_test/an-antisymmetric-converse-derives-an-equality` is the
  ;; same clash in one context; this is that clash split across the widened ancestor set.  Same
  ;; scoping as the functional test above and for the identical reason: the converse in
  ;; the wider context (`CxAuUp`) arriving dead last hits the same pre-existing
  ;; fact-arrival gap, unrelated to this arm's own trigger.
  (let [mark     #(v/assert % '(anti_symmetric auP) 'CxAuUp)
        conv-up  #(v/assert % '(auP AuAlice AuBob) 'CxAuUp {:strength :monotonic})
        conv-low #(v/assert % '(auP AuBob AuAlice) 'CxAuLow {:strength :monotonic})
        edge     #(v/assert % '(genlCx CxAuLow CxAuUp) 'CxUniverse {:strength :monotonic})
        observe  (fn [kb]
                   {:merged (boolean (v/same-class? kb 'AuAlice 'AuBob 'CxAuLow))
                    :equals (some? (v/handle-of kb '(equals AuAlice AuBob) 'CxAuLow))})]
    (is (= {:merged true :equals true}
           (one-outcome-edge-last! "antisymmetric mark, context edge arriving last"
                                   [mark conv-up conv-low] edge observe))
        "the converse forces the merge from the reader below once the edge that joins it
         to both lands, however the mark and the two directions arrived"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-functional-mark-merges-across-a-context-edge-regardless-of-unrelated-kb-noise
  ;; b3bfb23b (#43 follow-up): `special/equate-under-context-edge`'s candidate walk
  ;; once read every stored fact under *any* functional/functionalInArg-marked
  ;; predicate anywhere in the KB, capped only by `*exposure-instance-budget*` with no
  ;; relationship to the arriving edge's own contexts.  Past a KB-wide size threshold
  ;; that made the cut depend on handle-assignment order: the same three facts and two
  ;; edges, asserted in a different order, merged in one ordering and not another --
  ;; an outright order-independence violation, not only a completeness gap.  The fix
  ;; (`tax/context-move`'s `:seen`) scopes the walk to what the edge itself connects, so
  ;; an unrelated marked predicate's own noise -- however much of it, and whichever
  ;; side of the merge's own ops it lands on -- must never change whether this merge
  ;; completes.  The budget is bound well below the noise's size so an unscoped walk
  ;; would have spent it entirely on the noise before ever reaching this scenario's own
  ;; three facts.
  (let [mark    #(v/assert % '(functional nzP) 'CxNzUp)
        fact-up #(v/assert % '(nzP NzTom NzV1) 'CxNzUp {:strength :monotonic})
        fact-lo #(v/assert % '(nzP NzTom NzV2) 'CxNzLow {:strength :monotonic})
        edge    #(v/assert % '(genlCx CxNzLow CxNzUp) 'CxUniverse {:strength :monotonic})
        noise   #(do (v/assert % '(functional nzNoiseP) 'CxNzNoise)
                     (dotimes [i 12]
                       (v/assert % (list 'nzNoiseP (tu/tmp-ind (str "NzSubj" i)) i)
                                 'CxNzNoise)))
        observe (fn [kb]
                  {:merged (boolean (v/same-class? kb 'NzV1 'NzV2 'CxNzLow))
                   :equals (some? (v/handle-of kb '(equals NzV1 NzV2) 'CxNzLow))})]
    (binding [tax/*exposure-instance-budget* 4]
      (is (= {:merged true :equals true}
             (one-outcome-edge-last! "functional mark, context edge last, KB-wide noise"
                                     [mark fact-up fact-lo noise] edge observe))
          "an unrelated marked predicate's own noise must not change whether -- or in
           which orderings -- the edge-triggered merge completes")))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a rule reaching a merged term concludes once -----------------------

(deftest a-rule-over-a-merged-term-concludes-at-the-elected-spelling-in-every-order
  ;; A merge retires a spelling without moving a label: supersession is not a forced OUT
  ;; inside the fixpoint, since the twin is justified by the spelling it displaced
  ;; (docs/equality.md).  Without the retired-spelling check in `chain/process-datum`, a
  ;; retired spelling reaching the chaining agenda draws a conclusion believed under a name
  ;; no read asks after.  The two orderings with the merge and the rule ahead of the fact put
  ;; the fact on the agenda already displaced.
  ;;
  ;; The believed set is read as well as the answer set: the split is a sentence the KB
  ;; believes and retrieval never returns, which an answer-set reading calls agreement.
  (let [ops [#(v/assert % '(equals RTom RThomas) 'CxROne {:strength :monotonic})
             #(v/assert % (default-rule '[(r_mammal_p ?x)] '(r_fur_p ?x)) 'CxROne)
             #(v/assert % '(r_mammal_p RTom) 'CxROne {:strength :monotonic})]
        observe (fn [kb]
                  {:answered (set (map :sentence (v/sentexes-matching kb '(r_fur_p ?x) 'CxROne)))
                   :asked    [(v/ask? kb '(r_fur_p RTom) 'CxROne)
                              (v/ask? kb '(r_fur_p RThomas) 'CxROne)]
                   :believed (into #{}
                                   (comp (filter #(v/believed? kb %))
                                         (keep #(some-> (v/sentex kb %) :sentence))
                                         (filter #(contains? '#{r_mammal_p r_fur_p} (first %))))
                                   (tu/sentex-ids kb))})]
    (is (= {:answered '#{(r_fur_p RThomas)}
            :asked    [true true]
            :believed '#{(r_mammal_p RThomas) (r_fur_p RThomas)}}
           (one-outcome-necessarily! "a rule over a merged term" ops observe))
        "the rule fires at the elected spelling only, whenever the merge arrived"))
  (tu/clear-kb! (tu/test-kb)))

;; The ops are shared by the sampled test and the exhaustive one, which differ only in how
;; many of the 24 orderings they walk.  No op places CxWMid under CxUniverse: the edge rule
;; and the `wWireP` fact both sit in CxUniverse, and a `genlCx` edge is read globally
;; (`taxonomy/relation-scope`), so that edge would move no reading and the necessity check
;; in `one-outcome-necessarily!` refuses it.  A firing concludes a `genlCx` only from
;; forced-monotonic antecedents, so the edge rule's op declares `wWireP` forced-monotonic.
(def ^:private derived-edge-ops
  [#(v/assert % '(w_fact_p WA) 'CxWMid)
   #(v/assert % '(implies (w_fact_p ?x) (w_seen_p ?x)) 'CxWLow {:direction :forward})
   #(v/assert % '(wWireP CxWLow CxWMid) 'CxUniverse)
   #(do (v/assert % '(forced_monotonic_predicate wWireP) 'CxUniverse)
        (v/assert % '(implies (wWireP ?a ?b) (genlCx ?a ?b)) 'CxUniverse {:direction :forward}))])

(defn- derived-edge-observe [kb]
  {:derived (boolean (seq (v/sentexes-matching kb '(w_seen_p WA) 'CxWLow)))})

(deftest a-derived-context-edge-seeds-like-an-asserted-one
  ;; and a rule concluding the edge reaches the same belief an assert does, or the
  ;; fixpoint would depend on whether the context edge was written or inferred.
  ;;
  ;; Four orderings, chosen for the positions that matter: the edge rule first and last,
  ;; and the fact arriving before and after the wiring that has to reach it.  The test
  ;; below walks a broader deterministic sample.
  (doseq [order [[0 1 2 3] [3 2 1 0] [1 3 2 0] [0 2 3 1]]]
    (let [ops (mapv derived-edge-ops order)
          kb  (tu/fresh)]
      (doseq [op ops] (op kb))
      (is (= {:derived true} (derived-edge-observe kb))
          (str order ": a derived edge has to seed what an asserted one seeds"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest orderings-of-a-derived-context-edge-agree
  ;; The broad form of the 4-ordering test above: a deterministic sample of 16 of the 24
  ;; orderings (`ordering-sample`).  The sample walks the identity, the reverse and a
  ;; fixed-seed spread between them; raise `ordering-sample` or drop the cap for an
  ;; exhaustive audit.
  (is (= {:derived true}
         (one-outcome-necessarily! "derived visibility firing" derived-edge-ops derived-edge-observe
                                   ordering-sample))
      "a derived edge has to seed what an asserted one seeds, over a sample of orderings")
  (tu/clear-kb! (tu/test-kb)))

;; ---- belief projection reads its answer from current state, in any order ----

(deftest belief-projection-is-order-independent
  ;; The modal projector answers `(believes Agent P)` by running `P` through the whole
  ;; registry in the agent's own context, so its answers must not depend on the order the
  ;; grant, the belief facts, and a genl edge a belief rests on arrived — nor on the order
  ;; two agents' contradictory beliefs landed: the two share no context, so the pair must
  ;; never surface as a contradiction under any ordering.  5 assertions, 120 orderings.
  (let [alice (v/context-of-agent 'Alice)
        bob   (v/context-of-agent 'Bob)
        ops [#(v/assert % '(modal_predicate believes) 'CxUniverse)  ; the grant
             #(v/assert % '(flies Tweety) alice)                   ; Alice believes it
             #(v/assert % '(not (flies Tweety)) bob)               ; Bob believes the opposite
             #(v/assert % '(genl finch7 bird7) alice)              ; a taxonomy edge in Alice's ctx
             #(v/assert % '(finch7 Jack) alice)]                   ; so Alice believes (bird7 Jack)
        observe (fn [kb]
                  {:alice-flies    (v/ask? kb '(believes Alice (flies Tweety)) 'CxUniverse)
                   :bob-notflies   (v/ask? kb '(believes Bob (not (flies Tweety))) 'CxUniverse)
                   :alice-notflies (v/ask? kb '(believes Alice (not (flies Tweety))) 'CxUniverse)
                   :alice-bird     (v/ask? kb '(believes Alice (bird7 Jack)) 'CxUniverse)
                   :contradictions (count (v/contradictions kb))})
        result (one-outcome-necessarily! "belief projection" ops observe)]
    (testing "and the one outcome is the intended reading"
      (is (true? (:alice-flies result)))
      (is (true? (:bob-notflies result)))
      (is (false? (:alice-notflies result)) "no cross-agent leakage, in any order")
      (is (true? (:alice-bird result)) "the projection reaches the genl closure")
      (is (zero? (:contradictions result)) "isolated agents raise no contradiction")))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-symmetric-antecedent-is-order-independent-at-either-position
  ;; A symmetric fact is stored in one orientation and *means* both, and the two ways a
  ;; rule reaches it disagreed about that: the join probes both argument orders, while
  ;; the trigger unified the arriving fact as written.  So the combination that needed
  ;; the mirror was enumerated by nobody when the symmetric fact arrived **second**, and
  ;; the same three sentences derived the conclusion or not depending on which was last.
  ;; 6 orderings, and the fourth reading below is the full join, which was always right.
  (let [ops     [#(v/assert % '(symmetric sibOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(implies (and (ownsPet ?o ?a) (sibOf ?a ?b)) (alsoOwns ?o ?b))
                            'CxUniverse {:direction :forward})
                 #(v/assert % '(ownsPet Bob Tib) 'CxUniverse)
                 #(v/assert % '(sibOf Rex Tib) 'CxUniverse)]
        observe (fn [kb]
                  {:mirrored (boolean (seq (v/sentexes-matching kb '(alsoOwns Bob Rex) 'CxUniverse)))
                   ;; `mapv`: the extent readers are lazy over live state, and this map
                   ;; outlives the KB the ordering walk built it from
                   :supports (mapv #(count (:support (tu/why-root kb (:id %))))
                                   (v/sentexes-matching kb '(alsoOwns ?o ?b) 'CxUniverse))
                   :conflicts (count (v/conflicts kb))})
        result  (one-outcome-necessarily! "symmetric antecedent" ops observe)]
    (testing "and the one outcome is the join's reading"
      (is (true? (:mirrored result))
          "the pair the mirror makes is derived whichever fact arrived second")
      (is (= [1] (:supports result))
          "one conclusion, justified once — the mirror of a fact is not a second premise")
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-symmetric-fact-reaches-a-rule-stated-over-its-super-predicate
  ;; The mirror is the fact's own declaration, and the antecedent that must see it can be
  ;; written at a super-predicate: `(genl gsibOf gkinOf)` puts a `gkinOf` antecedent above a
  ;; `gsibOf` fact, so the pairs it reaches move when `gsibOf` is declared symmetric.  The
  ;; trigger's mirror and the re-join a late declaration owes both fan the sub-predicates;
  ;; either reading only the antecedent's functor loses the conclusion when the fact or the
  ;; declaration is last.  5 assertions, 120 orderings.
  ;;
  ;; The super-predicate carries facts of its own, as a real hierarchy does, which makes the
  ;; conclusion set the claim rather than its count: a mirror taken where none is called for
  ;; adds an extra conclusion.  They arrive with the sub's fact as one op, since the
  ;; orderings are about where the declaration, the edge and the rule fall against the facts.
  (let [ops     [#(v/assert % '(symmetric gsibOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(genl gsibOf gkinOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(implies (and (gownsPet ?o ?a) (gkinOf ?a ?b)) (gAlsoOwns ?o ?b))
                            'CxUniverse {:direction :forward})
                 #(v/assert % '(gownsPet Bob Tib) 'CxUniverse)
                 #(do (v/assert % '(gsibOf Rex Tib) 'CxUniverse)
                      (doseq [[a b] '[[Ann Bea] [Cal Dee] [Eve Fay] [Gil Hal] [Ida Jem]]]
                        (v/assert % (list 'gkinOf a b) 'CxUniverse)))]
        observe (fn [kb]
                  (let [cs (v/sentexes-matching kb '(gAlsoOwns ?o ?b) 'CxUniverse)]
                    {:conclusions (set (map :sentence cs))
                     ;; sorted: the extent readers promise the set, not the order
                     :supports    (vec (sort (map #(count (:support (tu/why-root kb (:id %)))) cs)))
                     :conflicts   (count (v/conflicts kb))}))
        result  (one-outcome-necessarily! "symmetric under a super-predicate" ops observe)]
    (testing "and the one outcome is the mirrored pair, derived once"
      (is (= '#{(gAlsoOwns Bob Rex)} (:conclusions result))
          "the sub-predicate's mirror reaches an antecedent stated above it")
      (is (= [1] (:supports result))
          "one conclusion, justified once — the mirror of a fact is not a second premise")
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-symmetric-antecedent-mid-chain-is-order-independent
  ;; The symmetric literal sits between two other antecedents, so the mirror has to hold
  ;; whichever way the completion runs: the symmetric fact last triggers at the middle
  ;; position and joins both neighbours outward from the mirrored binding, while either
  ;; neighbour last reaches the middle by a join from one side and the far one from the
  ;; other.  5 assertions, 120 orderings; only `(mSpans Bo Zed)` is entailed, so a mirror the
  ;; chain does not need shows as a second conclusion.
  (let [ops     [#(v/assert % '(symmetric mlinkOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(implies (and (mheadOf ?o ?a) (mlinkOf ?a ?b) (mtailOf ?b ?c))
                                        (mSpans ?o ?c))
                            'CxUniverse {:direction :forward})
                 #(v/assert % '(mheadOf Bo Tib) 'CxUniverse)
                 #(v/assert % '(mlinkOf Rex Tib) 'CxUniverse)
                 #(v/assert % '(mtailOf Rex Zed) 'CxUniverse)]
        observe (fn [kb]
                  (let [cs (v/sentexes-matching kb '(mSpans ?o ?c) 'CxUniverse)]
                    {:conclusions (set (map :sentence cs))
                     :supports    (vec (sort (map #(count (:support (tu/why-root kb (:id %)))) cs)))
                     :conflicts   (count (v/conflicts kb))}))
        result  (one-outcome-necessarily! "symmetric mid-chain" ops observe)]
    (testing "and the one outcome is the chain the mirror closes, derived once"
      (is (= '#{(mSpans Bo Zed)} (:conclusions result)))
      (is (= [1] (:supports result)))
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest a-symmetric-fact-does-not-mirror-what-was-not-declared-symmetric
  ;; The mirror is the *fact's* own declaration, not its supertype's: `sibOf` being
  ;; symmetric says nothing about a `knowsOf` fact, and a rule over one must not read a
  ;; pair the KB never stated.
  (let [kb (tu/test-kb)]
    (tu/clear-kb! kb)
    (v/assert kb '(implies (likesOf ?a ?b) (fanOf ?a ?b)) 'CxUniverse {:direction :forward})
    (v/assert kb '(likesOf Ann Bea) 'CxUniverse)
    (is (= '[(fanOf Ann Bea)]
           (mapv :sentence (v/sentexes-matching kb '(fanOf ?a ?b) 'CxUniverse)))
        "no mirrored conclusion off an undeclared predicate")
    (tu/clear-kb! kb)))

(deftest a-symmetric-fact-mirrors-from-the-lead-position-too
  ;; The sibling of the test above without the super-predicate facts that move the planner
  ;; off leading with the symmetric literal.  Here `(gkinOf ?a ?b)` is the cheapest literal
  ;; and leads, and a lead-position match is where both retrieval paths once deduped the
  ;; mirror probe by handle: an all-variable pattern binds one stored fact twice and
  ;; differently.
  ;;
  ;; Forward and backward are both read, because 48 of the 120 orderings derived nothing and
  ;; `prove` of the mirrored pair failed in exactly those, which places the claim in the
  ;; matcher rather than in chaining.
  (let [ops     [#(v/assert % '(symmetric lsibOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(genl lsibOf lkinOf) 'CxUniverse {:strength :monotonic})
                 #(v/assert % '(implies (and (lownsPet ?o ?a) (lkinOf ?a ?b)) (lAlsoOwns ?o ?b))
                            'CxUniverse {:direction :forward})
                 #(v/assert % '(lownsPet Bob Tib) 'CxUniverse)
                 #(v/assert % '(lsibOf Rex Tib) 'CxUniverse)]
        observe (fn [kb]
                  {:conclusions (set (map :sentence (v/sentexes-matching
                                                     kb '(lAlsoOwns ?o ?b) 'CxUniverse)))
                   ;; the backward half of the same question, asked of the mirror
                   :proved      (boolean (seq (v/prove kb '(lkinOf Tib Rex))))
                   :conflicts   (count (v/conflicts kb))})
        result  (one-outcome-necessarily! "symmetric in the lead position" ops observe)]
    (testing "and the one outcome is the mirrored pair, forward and backward"
      (is (= '#{(lAlsoOwns Bob Rex)} (:conclusions result)))
      (is (true? (:proved result))
          "the mirror answers a goal, not only a join")
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

;; ---- a permuting mark, withdrawn ------------------------------------------
;;
;; A rule reaches a stored fact read the other way round through the fact's own permuting
;; mark (the join through the matcher's mirror, the trigger through `trigger-bindings`, a
;; rule arriving last through the full join), and each such firing names the mark
;; (`chain/read-marks`).  Retracting the mark must leave what a KB that never held it
;; holds.  The mark is stated in a sibling, where the lift makes the CxUniverse copy the
;; supporter a firing names.

(defn- permuted-ops
  "The ops of a permuted firing: a rule on the fact alone, a join rule whose other
  antecedent binds the fact's second term, that antecedent's fact, the fact in its stored
  order, and each of `marks` — `{k [[mark & args] context]}` — stated of `pmRel` in its
  own sibling context, its handle into `h` under `k`."
  [marks h]
  ;; the siblings go in with the first rule, so a KB never told a mark still has them
  (into [#(do (doseq [cx '[CxPA CxPB]] (v/assert % (list 'genlCx cx 'CxUniverse) 'CxUniverse))
              (v/assert % '(implies (pmRel ?x ?y) (pmNoted ?x ?y)) 'CxUniverse {:direction :forward}))
         #(v/assert % '(implies (and (pmRel ?x ?y) (pm_tagged ?x)) (pmJoined ?x ?y))
                    'CxUniverse {:direction :forward})
         #(v/assert % '(pm_tagged Bea) 'CxUniverse)
         #(v/assert % '(pmRel Ada Bea) 'CxUniverse)]
        (for [[k [mark cx]] marks]
          #(swap! h assoc k (v/assert % (list* (first mark) 'pmRel (rest mark)) cx)))))

(defn- permuted-reading
  "The two mirrored conclusions and the stored one, at CxUniverse and at the sibling."
  [kb]
  (into {} (for [g '[(pmNoted Bea Ada) (pmJoined Bea Ada) (pmNoted Ada Bea)]
                 cx '[CxUniverse CxPA]]
             [[g cx] (v/ask? kb g cx)])))

(defn- a-permuting-mark-goes-with-the-mark
  "Each permuting mark licenses both mirrored firings, and retracting it leaves what a KB
  that never held it holds — over `cap` orderings of each scenario, or all of them."
  [cap]
  (doseq [mark '[[symmetric] [commutative] [commutativeInArgs 1 2] [commutativeInArgAndRest 1]]]
    (testing (str (first mark))
      (let [h        (atom {})
            never    (one-outcome! (str (first mark) ", never stated")
                                   (permuted-ops nil h) permuted-reading cap)
            held     (one-outcome! (str (first mark) ", held")
                                   (permuted-ops {:m [mark 'CxPA]} h) permuted-reading cap)
            retract  (one-outcome! (str (first mark) ", retracted")
                                   (permuted-ops {:m [mark 'CxPA]} h)
                                   (fn [kb] (v/retract! kb (:m @h)) (permuted-reading kb))
                                   cap)]
        (is (every? true? (vals held)) "the mark licenses both mirrored firings")
        (is (= [false false true] (mapv #(get never [% 'CxUniverse])
                                        '[(pmNoted Bea Ada) (pmJoined Bea Ada) (pmNoted Ada Bea)]))
            "without it only the stored order fires")
        (is (= never retract) "and retracting it leaves what a KB that never held it holds"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-a-permuting-mark-licensed-goes-with-the-mark
  ;; a sample of each scenario's 24 or 120 orderings; the ^:slow twin walks every one
  (a-permuting-mark-goes-with-the-mark ordering-sample))

(deftest ^:slow every-ordering-of-a-firing-a-permuting-mark-licensed-goes-with-the-mark
  (a-permuting-mark-goes-with-the-mark nil))

(defn- two-permuting-marks-license
  "`(symmetric P)` and `(commutative P)` each license a binary fact's mirror, so the
  firing is one alternative per mark and the first retracted leaves it on the other —
  over `cap` of the 720 orderings, or all of them."
  [cap]
  (doseq [order [[:s :c] [:c :s]]]
    (testing (str "withdrawing " order)
      (let [h      (atom {})
            result (one-outcome! (str "two marks, withdrawing " order)
                                 (permuted-ops {:s ['[symmetric] 'CxPA] :c ['[commutative] 'CxPB]} h)
                                 (fn [kb]
                                   (vec (for [k (cons nil order)]
                                          (do (when k (v/retract! kb (get @h k)))
                                              (mapv #(v/ask? kb % 'CxUniverse)
                                                    '[(pmNoted Bea Ada) (pmJoined Bea Ada)])))))
                                 cap)]
        (is (= [[true true] [true true] [false false]] (vec result))))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-two-permuting-marks-license-survives-either-one
  ;; a sample of the 720 orderings; the ^:slow twin walks every one
  (two-permuting-marks-license ordering-sample))

(deftest ^:slow every-ordering-of-a-firing-two-permuting-marks-license-survives-either-one
  (two-permuting-marks-license nil))

;; The same firings with the rules and the facts in a context that sees no statement of
;; the mark: `CxPI`, which no `genlCx` edge names, and `CxPH`, which sees `CxPG` and not
;; CxUniverse, where the lifted copy sits.  The store sorts the fact for every context, so
;; the matcher reads the mirror there too, and the firing is placed by the rule and the
;; fact while naming the mark (`chain/placement-antecedents`).  Placed by the mark's context
;; as well, it would find no placement when the mark comes first, and would keep the firing
;; it made before the mark when the mark comes last.

(defn- unseen-mark-ops
  "`permuted-ops`' rules and facts stated in `home`, with each of `marks` — `{k [[mark &
  args] context]}` — stated of `umRel`, its handle into `h` under `k`."
  [home marks h]
  (into [#(do (v/assert % '(genlCx CxPA CxUniverse) 'CxUniverse)
              (v/assert % '(genlCx CxPH CxPG) 'CxUniverse)
              (v/assert % '(implies (umRel ?x ?y) (umNoted ?x ?y)) home {:direction :forward}))
         #(v/assert % '(implies (and (umRel ?x ?y) (um_tagged ?x)) (umJoined ?x ?y))
                    home {:direction :forward})
         #(v/assert % '(um_tagged Bea) home)
         #(v/assert % '(umRel Ada Bea) home)]
        (for [[k [mark cx]] marks]
          #(swap! h assoc k (v/assert % (list* (first mark) 'umRel (rest mark)) cx)))))

(defn- unseen-mark-reading
  "The two mirrored conclusions, the stored one, and whether `home` reads the fact's mirror
  and the mark's property, with how many firings found no placement."
  [home]
  (fn [kb]
    (-> (into {} (for [g '[(umNoted Bea Ada) (umJoined Bea Ada) (umNoted Ada Bea) (umRel Bea Ada)]]
                   [g (v/ask? kb g home)]))
        (assoc :symmetric (v/has-prop? kb :symmetric 'umRel home)
               :no-placement (count (filter #(= :no-placement (:violation %)) (v/violations kb)))))))

(defn- a-mark-no-statement-of-reaches
  "In a context that sees no statement of each permuting mark, the mark licenses both
  mirrored firings in every order, and retracting it leaves what a KB that never held it
  holds — over `cap` orderings of each scenario, or all of them."
  [cap]
  (doseq [home '[CxPI CxPH]
          mark '[[symmetric] [commutative] [commutativeInArgs 1 2] [commutativeInArgAndRest 1]]]
    (testing (str (first mark) " read from " home)
      (let [h       (atom {})
            reading (unseen-mark-reading home)
            label   (str (first mark) " from " home)
            never   (one-outcome! (str label ", never stated")
                                  (unseen-mark-ops home nil h) reading cap)
            held    (one-outcome! (str label ", held")
                                  (unseen-mark-ops home {:m [mark 'CxPA]} h) reading cap)
            retract (one-outcome! (str label ", retracted")
                                  (unseen-mark-ops home {:m [mark 'CxPA]} h)
                                  (fn [kb] (v/retract! kb (:m @h)) (reading kb))
                                  cap)]
        (is (= [true true true true 0]
               (mapv held '[(umNoted Bea Ada) (umJoined Bea Ada) (umNoted Ada Bea) (umRel Bea Ada)
                            :no-placement]))
            "the mark licenses both mirrored firings, and each is placed")
        (is (= (= 'symmetric (first mark)) (:symmetric held))
            "the property is read where the store reads it")
        (is (= [false false true false]
               (mapv never '[(umNoted Bea Ada) (umJoined Bea Ada) (umNoted Ada Bea) (umRel Bea Ada)]))
            "without it only the stored order fires")
        (is (= never retract) "and retracting it leaves what a KB that never held it holds"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-a-mark-no-statement-of-reaches-is-placed-in-every-order
  ;; a sample of each scenario's 120 orderings; the ^:slow twin walks every one
  (a-mark-no-statement-of-reaches ordering-sample))

(deftest ^:slow every-ordering-of-a-firing-a-mark-no-statement-of-reaches-is-placed
  (a-mark-no-statement-of-reaches nil))

(defn- two-statements-one-unseen
  "`(symmetric umRel)` stated in the unwired `CxPI` that holds the rules and the fact, and
  in the sibling CxPA, which CxPI does not see: the store sorts the fact while either
  stands, so the firing names both and goes with the second withdrawn — over `cap` of the
  720 orderings, or all of them."
  [cap]
  (doseq [order [[:i :a] [:a :i]]]
    (testing (str "withdrawing " order)
      (let [h      (atom {})
            result (one-outcome! (str "a statement in CxPI and one in CxPA, withdrawing " order)
                                 (unseen-mark-ops 'CxPI {:i ['[symmetric] 'CxPI]
                                                         :a ['[symmetric] 'CxPA]} h)
                                 (fn [kb]
                                   (vec (for [k (cons nil order)]
                                          (do (when k (v/retract! kb (get @h k)))
                                              (mapv #(v/ask? kb % 'CxPI)
                                                    '[(umNoted Bea Ada) (umJoined Bea Ada)
                                                      (umRel Bea Ada)])))))
                                 cap)]
        (is (= [[true true true] [true true true] [false false false]] (vec result))))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-a-mark-stated-twice-licenses-survives-the-statement-its-context-sees
  ;; a sample of the 720 orderings; the ^:slow twin walks every one
  (two-statements-one-unseen ordering-sample))

(deftest ^:slow every-ordering-of-a-firing-a-mark-stated-twice-licenses-survives-either-one
  (two-statements-one-unseen nil))

;; A permuting mark sorts a fact's arguments as it is stored, so `(swRel Bea Ada)` under
;; one is stored as `(swRel Ada Bea)`, its mirror dedups to that row, and a mark arriving
;; late re-spells or folds what is already there.  Retracting the mark has to hand back
;; what was written: each spelling its own row, at its own class, and a firing's
;; conclusion as the rule wrote it (`chain/reconcile-spellings!`).

(def ^:private spelled-shapes
  "The shapes a mark folds: one spelling written against the mark's order — the
  probe when the mark comes first, a stored fact re-spelled when it comes last; both
  spellings, at two classes, folded into one row, with the known-true one kept in its
  row and then moved out of it, so the split also lowers the row's class; and a rule
  firing whose conclusion the sort moved."
  {:one-spelling     [#(v/assert % '(swRel Bea Ada) 'CxUniverse)]
   :two-spellings    [#(v/assert % '(swRel Bea Ada) 'CxUniverse)
                      #(v/assert % '(swRel Ada Bea) 'CxUniverse {:strength :monotonic})]
   :moved-known-true [#(v/assert % '(swRel Bea Ada) 'CxUniverse {:strength :monotonic})
                      #(v/assert % '(swRel Ada Bea) 'CxUniverse)]
   :a-firing         [#(v/assert % '(swClaim Ada Bea) 'CxUniverse)]})

(defn- spelled-ops
  "A rule reading `swRel`, a rule concluding it against its arguments' order, `facts`,
  and `mark` of `swRel` when one is given, its handle into `h`."
  [facts mark h]
  (cond-> (into [#(do (v/assert % '(implies (swRel ?x ?y) (swNoted ?x ?y)) 'CxUniverse
                                {:direction :forward})
                      (v/assert % '(implies (swClaim ?x ?y) (swRel ?y ?x)) 'CxUniverse
                                {:direction :forward}))]
                facts)
    mark (conj #(reset! h (v/assert % (list* (first mark) 'swRel (rest mark)) 'CxUniverse)))))

(defn- spelled-reading
  "The rows stored, and per spelling whether it is believed, a premise, and at what class
  — then the conclusions drawn from each."
  [kb]
  {:rows    (set (map :sentence (v/sentexes-matching kb '(swRel ?x ?y) 'CxUniverse)))
   :written (vec (for [g '[(swRel Bea Ada) (swRel Ada Bea)]
                       :let [h (v/handle-of kb g 'CxUniverse)]]
                   [(v/ask? kb g 'CxUniverse) (boolean (and h (v/premise? kb h)))
                    (when h (v/defeat-class kb h))]))
   :drawn   (mapv #(v/ask? kb % 'CxUniverse) '[(swNoted Bea Ada) (swNoted Ada Bea)])})

(defn- a-retracted-permuting-mark-hands-back-the-spellings
  "Per permuting mark and per shape: the mark held reads both spellings, and retracted
  it reads what a KB that never held it reads — over `cap` orderings, or all of them."
  [cap]
  (doseq [mark '[[symmetric] [commutative] [commutativeInArgs 1 2] [commutativeInArgAndRest 1]]
          [shape facts] spelled-shapes]
    (testing (str (first mark) " " shape)
      (let [h       (atom nil)
            label   (str (first mark) " " shape)
            never   (one-outcome! (str label ", never stated")
                                  (spelled-ops facts nil h) spelled-reading cap)
            held    (one-outcome! (str label ", held")
                                  (spelled-ops facts mark h) spelled-reading cap)
            retract (one-outcome! (str label ", retracted")
                                  (spelled-ops facts mark h)
                                  (fn [kb] (v/retract! kb @h) (spelled-reading kb))
                                  cap)]
        (is (= 1 (count (:rows held))) "the mark holds the pair as one row")
        (is (every? true? (:drawn held)) "and both spellings of it are drawn from")
        (is (= never retract) "retracting it leaves what a KB that never held it holds"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-retracted-permuting-mark-leaves-each-spelling-as-written
  ;; a sample of each scenario's orderings; the ^:slow twin walks every one
  (a-retracted-permuting-mark-hands-back-the-spellings ordering-sample))

(deftest ^:slow every-ordering-of-a-retracted-permuting-mark-leaves-each-spelling-as-written
  (a-retracted-permuting-mark-hands-back-the-spellings nil))

;; The same claims for a compound below the literal: `(sn_holds (SnPairFn Bea Ada))` under
;; `(commutative SnPairFn)` is stored as `(sn_holds (SnPairFn Ada Bea))`.

(def ^:private nested-spelled-shapes
  "`spelled-shapes` with the permuted application one level below the literal."
  {:one-spelling  [#(v/assert % '(sn_holds (SnPairFn Bea Ada)) 'CxUniverse)]
   :two-spellings [#(v/assert % '(sn_holds (SnPairFn Bea Ada)) 'CxUniverse)
                   #(v/assert % '(sn_holds (SnPairFn Ada Bea)) 'CxUniverse {:strength :monotonic})]
   :a-firing      [#(v/assert % '(snClaim Ada Bea) 'CxUniverse)]})

(defn- nested-spelled-ops
  "`spelled-ops` over `sn_holds`, whose argument is an application of `SnPairFn`, and the
  `commutative` mark of `SnPairFn` when `mark?`.  With `reifiable?`, `SnPairFn` is a
  `reifiable_function`, so each application is stored as its constant."
  [facts mark? h & [reifiable?]]
  (cond-> (into [#(do (v/assert % '(binary_function SnPairFn) 'CxUniverse)
                      (when reifiable? (v/assert % '(reifiable_function SnPairFn) 'CxUniverse))
                      (v/assert % '(implies (sn_holds ?p) (sn_noted ?p)) 'CxUniverse
                                {:direction :forward})
                      (v/assert % '(implies (snClaim ?x ?y) (sn_holds (SnPairFn ?y ?x))) 'CxUniverse
                                {:direction :forward}))]
                facts)
    mark? (conj #(reset! h (v/assert % '(commutative SnPairFn) 'CxUniverse)))))

(defn- nested-spelled-reading
  "`spelled-reading` over `sn_holds`."
  [kb]
  {:rows    (set (map :sentence (v/sentexes-matching kb '(sn_holds ?p) 'CxUniverse)))
   :written (vec (for [g '[(sn_holds (SnPairFn Bea Ada)) (sn_holds (SnPairFn Ada Bea))]
                       :let [h (v/handle-of kb g 'CxUniverse)]]
                   [(v/ask? kb g 'CxUniverse) (boolean (and h (v/premise? kb h)))
                    (when h (v/defeat-class kb h))]))
   :drawn   (mapv #(v/ask? kb % 'CxUniverse)
                  '[(sn_noted (SnPairFn Bea Ada)) (sn_noted (SnPairFn Ada Bea))])})

(deftest a-mark-on-a-function-below-the-literal-folds-and-hands-back-in-every-order
  (doseq [[shape facts] nested-spelled-shapes]
    (testing (str shape)
      (let [h       (atom nil)
            never   (one-outcome! (str shape ", never stated")
                                  (nested-spelled-ops facts false h) nested-spelled-reading)
            held    (one-outcome! (str shape ", held")
                                  (nested-spelled-ops facts true h) nested-spelled-reading)
            retract (one-outcome! (str shape ", retracted")
                                  (nested-spelled-ops facts true h)
                                  (fn [kb] (v/retract! kb @h) (nested-spelled-reading kb)))]
        (is (= 1 (count (:rows held))) "the mark holds the pair as one row")
        (is (every? true? (:drawn held)) "and both spellings of it are drawn from")
        (is (= never retract) "retracting it leaves what a KB that never held it holds"))))
  (tu/clear-kb! (tu/test-kb)))

(defn- reified-spelled-reading
  "`nested-spelled-reading` and the `natFormula` maps of `SnPairFn`'s constants."
  [kb]
  (assoc (nested-spelled-reading kb)
         :maps (into #{} (comp (map :sentence) (filter #(= 'SnPairFn (first (nth % 2)))))
                     (v/sentexes-matching kb '(natFormula ?k ?e) 'CxUniverse))))

(deftest a-commutative-reifiable-function-mints-one-constant-and-hands-each-back-in-every-order
  (doseq [[shape facts] nested-spelled-shapes]
    (testing (str shape)
      (let [h       (atom nil)
            never   (one-outcome! (str shape ", never stated")
                                  (nested-spelled-ops facts false h true) reified-spelled-reading)
            held    (one-outcome! (str shape ", held")
                                  (nested-spelled-ops facts true h true) reified-spelled-reading)
            retract (one-outcome! (str shape ", retracted")
                                  (nested-spelled-ops facts true h true)
                                  (fn [kb] (v/retract! kb @h) (reified-spelled-reading kb)))]
        (is (= [1 1] [(count (:rows held)) (count (:maps held))]) "the mark mints the pair one constant")
        (is (every? true? (:drawn held)) "and both spellings of it are drawn from")
        (is (= never retract) "retracting it leaves what a KB that never held it holds"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-recover-moves-the-uses-of-a-constant-minted-unsorted-to-the-sorted-one
  (doseq [[shape facts] nested-spelled-shapes]
    (testing (str shape)
      (let [ops (nested-spelled-ops facts true (atom nil) true)
            now (run-ops ops reified-spelled-reading)
            kb  (tu/fresh)]
        (with-redefs [nat-read/sorted-expression (fn [_ E] E)]
          (doseq [op ops] (op kb)))
        (is (not= (:maps now) (:maps (reified-spelled-reading kb)))
            "with the sort bound to the identity, the store names the written order's constant")
        (is (= now (reified-spelled-reading (doto (tu/test-kb) (v/recover))))
            "and a restart over it reads what a KB written now reads"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-defeated-permuting-mark-leaves-each-spelling-as-written
  ;; The mark's other way of going: a known-true denial defeats it, which relabels
  ;; rather than removes, and the store answers as though it were never stated — then
  ;; lifting the denial folds the pair back into one row.
  (let [h      (atom nil)
        denial (atom nil)
        facts  (:two-spellings spelled-shapes)
        never  (one-outcome! "never stated" (spelled-ops facts nil h) spelled-reading)
        denied (conj (spelled-ops facts '[symmetric] h)
                     #(reset! denial (v/assert % '(not (symmetric swRel)) 'CxUniverse
                                               {:strength :monotonic})))
        result (one-outcome! "a defeated mark" denied
                             (fn [kb]
                               (let [defeated (spelled-reading kb)]
                                 (v/retract! kb @denial)
                                 [defeated (spelled-reading kb)]))
                             ordering-sample)]
    (is (= never (first result)) "defeated, the mark leaves what a KB never told it holds")
    (is (= 1 (count (:rows (second result)))) "and revived, it folds the pair again"))
  (tu/clear-kb! (tu/test-kb)))

(defn- reader-reading
  "What `reader` answers about the `swRel` pair: each spelling asked, the bindings
  `(swRel ?x ?y)` answers, and what a rule drew from each spelling."
  [kb reader]
  {:asked   (mapv #(v/ask? kb % reader) '[(swRel Bea Ada) (swRel Ada Bea)])
   :answers (set (v/query kb '(swRel ?x ?y) reader))
   :drawn   (mapv #(v/ask? kb % reader) '[(swNoted Bea Ada) (swNoted Ada Bea)])})

(deftest a-permuting-mark-defeated-below-the-facts-is-read-per-reader
  ;; `(symmetric swRel)` and the facts in CxUniverse, a known-true denial in CxSwD below
  ;; it: CxUniverse believes the mark and reads what a KB holding it reads, and CxSwD
  ;; reads what a KB never told it reads, so the store holds the written spelling beside
  ;; the fold.
  (doseq [shape [:one-spelling :two-spellings]]
    (testing (name shape)
      (let [h     (atom nil)
            facts (get spelled-shapes shape)
            edge  #(v/assert % '(genlCx CxSwD CxUniverse) 'CxUniverse {:strength :monotonic})
            deny  #(v/assert % '(not (symmetric swRel)) 'CxSwD {:strength :monotonic})
            read2 (fn [kb] (mapv #(reader-reading kb %) '[CxUniverse CxSwD]))
            never (one-outcome! "never stated" (into [edge] (spelled-ops facts nil h)) read2
                                ordering-sample)
            held  (one-outcome! "held" (into [edge] (spelled-ops facts '[symmetric] h)) read2
                                ordering-sample)
            split (one-outcome! "denied below" (conj (into [edge] (spelled-ops facts '[symmetric] h)) deny)
                                read2 ordering-sample)]
        (is (= (first held) (first split)) "the context above the denial reads the mark")
        (is (= (second never) (second split)) "the context below it reads each spelling as written"))))
  (tu/clear-kb! (tu/test-kb)))

(defn- nested-reader-reading
  "`reader-reading` over `sn_holds`, whose argument applies `SnPairFn`."
  [kb reader]
  {:asked   (mapv #(v/ask? kb % reader) '[(sn_holds (SnPairFn Bea Ada)) (sn_holds (SnPairFn Ada Bea))])
   :answers (set (v/query kb '(sn_holds ?p) reader))
   :drawn   (mapv #(v/ask? kb % reader) '[(sn_noted (SnPairFn Bea Ada)) (sn_noted (SnPairFn Ada Bea))])})

(deftest a-mark-on-a-function-defeated-below-the-facts-is-read-per-reader
  (doseq [[shape facts] nested-spelled-shapes]
    (testing (str shape)
      (let [h     (atom nil)
            edge  #(v/assert % '(genlCx CxSnD CxUniverse) 'CxUniverse {:strength :monotonic})
            deny  (fn [ctx] #(v/assert % '(not (commutative SnPairFn)) ctx {:strength :monotonic}))
            read2 (fn [kb] (mapv #(nested-reader-reading kb %) '[CxUniverse CxSnD]))
            ops   (fn [mark?] (into [edge] (nested-spelled-ops facts mark? h)))
            never (one-outcome! (str shape ", never stated") (ops false) read2 ordering-sample)
            held  (one-outcome! (str shape ", held") (ops true) read2 ordering-sample)
            split (one-outcome! (str shape ", denied below") (conj (ops true) (deny 'CxSnD)) read2
                                ordering-sample)
            above (one-outcome! (str shape ", denied above") (conj (ops true) (deny 'CxUniverse)) read2
                                ordering-sample)]
        (is (= (first held) (first split)) "the context above the denial reads the mark")
        (is (= (second never) (second split)) "the context below it reads each spelling as written")
        (is (= never above) "denied where the facts are, the mark spells nothing"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-permuting-mark-on-a-reifiable-function-defeated-below-the-facts-is-read-per-reader
  (doseq [[shape facts] nested-spelled-shapes]
    (testing (str shape)
      (let [h     (atom nil)
            edge  #(v/assert % '(genlCx CxSnD CxUniverse) 'CxUniverse {:strength :monotonic})
            deny  (fn [ctx] #(v/assert % '(not (commutative SnPairFn)) ctx {:strength :monotonic}))
            read2 (fn [kb] [(nested-reader-reading kb 'CxUniverse)
                            (assoc (nested-reader-reading kb 'CxSnD)
                                   :payload (set (v/query kb '(natFormula ?k (SnPairFn Bea ?x)) 'CxSnD)))])
            ops   (fn [mark?] (into [edge] (nested-spelled-ops facts mark? h true)))
            never (one-outcome! (str shape ", never stated") (ops false) read2 ordering-sample)
            held  (one-outcome! (str shape ", held") (ops true) read2 ordering-sample)
            split (one-outcome! (str shape ", denied below") (conj (ops true) (deny 'CxSnD)) read2
                                ordering-sample)
            above (one-outcome! (str shape ", denied above") (conj (ops true) (deny 'CxUniverse)) read2
                                ordering-sample)]
        (is (= (first held) (first split)) "the context above the denial reads the mark")
        (is (= (second never) (second split)) "the context below it reads the written order's constant")
        (is (= never above) "denied where the facts are, the mark sorts no application"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest an-open-application-under-a-permuting-mark-defeated-below-reads-its-corresponding-predicate-per-reader
  (let [h     (atom nil)
        ops   (fn [mark?] (into [#(v/assert % '(genlCx CxSnD CxUniverse) 'CxUniverse {:strength :monotonic})
                                 #(v/assert % '(functionCorrespondingPredicate SnPairFn snPairOf 3) 'CxUniverse)]
                                (nested-spelled-ops (:one-spelling nested-spelled-shapes) mark? h true)))
        read2 (fn [kb] (mapv #(set (v/query kb '(sn_holds (SnPairFn Ada ?x)) %)) '[CxUniverse CxSnD]))
        never (one-outcome! "never stated" (ops false) read2 ordering-sample)
        held  (one-outcome! "held" (ops true) read2 ordering-sample)
        split (one-outcome! "denied below"
                            (conj (ops true) #(v/assert % '(not (commutative SnPairFn)) 'CxSnD
                                                        {:strength :monotonic}))
                            read2 ordering-sample)]
    (is (= (first held) (first split)) "the context above the denial reads the other order")
    (is (= (second never) (second split)) "the context below it reads the written order alone"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-reifiable-mark-denied-below-a-firing-is-read-per-reader
  (let [h     (atom nil)
        edge  #(v/assert % '(genlCx CxSnD CxUniverse) 'CxUniverse {:strength :monotonic})
        read2 (fn [kb] (mapv #(nested-reader-reading kb %) '[CxUniverse CxSnD]))
        ops   (fn [reifiable?] (into [edge] (nested-spelled-ops (:a-firing nested-spelled-shapes) false h
                                                                reifiable?)))
        never (one-outcome! "never declared" (ops false) read2 ordering-sample)
        held  (one-outcome! "held" (ops true) read2 ordering-sample)
        split (one-outcome! "denied below"
                            (conj (ops true) #(v/assert % '(not (reifiable_function SnPairFn)) 'CxSnD
                                                        {:strength :monotonic}))
                            read2 ordering-sample)]
    (is (= (first held) (first split)) "the context above the denial reads the constant")
    (is (= (second never) (second split)) "the context below it reads the application"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-guard-defeat-lands-at-a-reader-hiding-a-reifiable-mark-as-with-no-mark
  (let [h        (atom nil)
        base     [#(v/assert % '(genlCx CxGd CxGa) 'CxUniverse {:strength :monotonic})
                  #(v/assert % '(exceptWhen (gd_blocked ?q)
                                            (set/forwardRule (implies (gdSaid ?a ?q) (gd_asserter ?a))))
                             'CxGa)
                  #(v/assert % '(gdSaid Tom (Quote Muffet)) 'CxGa)
                  #(v/assert % '(gd_blocked (Quote Muffet)) 'CxGd)]
        mark     #(reset! h (v/assert % '(reifiable_function Quote) 'CxGa))
        read2    (fn [kb] (mapv #(v/ask? kb '(gd_asserter Tom) %) '[CxGa CxGd]))
        never    (one-outcome! "never stated" base read2)
        denied   (one-outcome! "denied below"
                               (conj base mark #(v/assert % '(not (reifiable_function Quote)) 'CxGd
                                                          {:strength :monotonic}))
                               read2 ordering-sample)
        excepted (one-outcome-under! "excepted below"
                                     (conj (mapv vector base)
                                           [mark #(v/assert % (list 'except (list 'sentexHandle @h)) 'CxGd)])
                                     read2 ordering-sample)]
    (testing "CxGa binds the constant and CxGd reads the blocker as written"
      (is (= [true false] never) "the blocker at CxGd defeats the firing there")
      (is (= never denied) "a denial of the mark at CxGd leaves the defeat there")
      (is (= never excepted) "an except of the mark at CxGd leaves the defeat there")))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-guard-defeat-lands-at-a-reader-hiding-a-merge-as-with-no-merge
  (let [h      (atom nil)
        base   [#(v/assert % '(genlCx CxGm CxGk) 'CxUniverse {:strength :monotonic})
                #(v/assert % '(exceptWhen (gm_blocked ?q)
                                          (set/forwardRule (implies (gmSaid ?a ?q) (gm_asserter ?a))))
                           'CxGk)
                #(v/assert % '(gmSaid Tom Robert) 'CxGk)
                #(v/assert % '(gm_blocked Robert) 'CxGm)]
        merge  #(reset! h (v/assert % '(sameAs Robert Bob) 'CxGk))
        read2  (fn [kb] (mapv #(v/ask? kb '(gm_asserter Tom) %) '[CxGk CxGm]))
        never  (one-outcome! "never merged" base read2)
        hidden (one-outcome-under! "merged, hidden below"
                                   (conj (mapv vector base)
                                         [merge #(v/assert % (list 'except (list 'sentexHandle @h)) 'CxGm)])
                                   read2 ordering-sample)]
    (is (= [true false] never) "the blocker at CxGm defeats the firing there")
    (is (= never hidden) "an except of the merge at CxGm leaves the defeat there"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-genlcx-edge-bringing-a-defeat-under-the-facts-splits-their-spellings
  ;; The denial and its defeat sit in CxSwD, the fact in CxSwF, both under CxUniverse
  ;; where the mark is: CxSwD reads the fact only once `(genlCx CxSwD CxSwF)` arrives, and
  ;; then reads it as written while CxSwF reads the fold, whichever arrived last.
  (let [wire   #(doseq [c '[CxSwD CxSwF]]
                  (v/assert % (list 'genlCx c 'CxUniverse) 'CxUniverse {:strength :monotonic}))
        ops    (fn [mark?]
                 (cond-> [#(v/assert % '(implies (swRel ?x ?y) (swNoted ?x ?y)) 'CxUniverse
                                     {:direction :forward})
                          #(v/assert % '(swRel Bea Ada) 'CxSwF)
                          #(v/assert % '(genlCx CxSwD CxSwF) 'CxUniverse {:strength :monotonic})]
                   mark? (conj #(v/assert % '(symmetric swRel) 'CxUniverse)
                               #(v/assert % '(not (symmetric swRel)) 'CxSwD {:strength :monotonic}))))
        read2  (fn [kb] (mapv #(reader-reading kb %) '[CxSwF CxSwD]))
        run    (fn [label ops] (one-outcome! label (into [wire] ops) read2 ordering-sample))
        never  (run "never stated" (ops false))
        split  (run "denied below" (ops true))]
    (is (= [true true] (:asked (first split))) "the fact's own context reads the mark")
    (is (= (second never) (second split)) "the context the edge brings under it reads the fact as written"))
  (tu/clear-kb! (tu/test-kb)))

;; A default `(symmetric swRel)` and a known-true `(swRel Bea Ada)` in CxSwA, and a
;; known-true denial of the mark in CxSwLow below it.  The sorted row takes the fact's
;; class, so CxSwA reads it as a KB with no denial does, and CxSwLow reads the fact as
;; written.

(defn- a-defeat-below-a-split-fact
  "A default `(not (swRel Ada Bea))` beside the KB above: CxSwA reads the known-true
  sorted row over it, with or without the denial, and CxSwLow reads the fact as written
  beside the negation.  The mark retracted, or a rule's conclusion whose premise is
  retracted, leaves what a KB that never stated it reads.  Over `cap` of the orderings, or
  all of them."
  [cap]
  (let [h     (atom nil)
        wire  [#(v/assert % '(genlCx CxSwA CxUniverse) 'CxUniverse {:strength :monotonic})
               #(v/assert % '(genlCx CxSwLow CxSwA) 'CxUniverse {:strength :monotonic})]
        facts [#(v/assert % '(swRel Bea Ada) 'CxSwA {:strength :monotonic})
               #(v/assert % '(not (swRel Ada Bea)) 'CxSwA)]
        mark  #(reset! h (v/assert % '(symmetric swRel) 'CxSwA))
        rule  [#(v/assert % '(implies (sw_marked ?p) (symmetric ?p)) 'CxSwA {:direction :forward})
               #(reset! h (v/assert % '(sw_marked swRel) 'CxSwA))]
        deny  #(v/assert % '(not (symmetric swRel)) 'CxSwLow {:strength :monotonic})
        read1 (fn [kb reader]
                (mapv #(v/ask? kb % reader)
                      '[(swRel Bea Ada) (swRel Ada Bea) (not (swRel Ada Bea))]))
        read2 (fn [kb] (mapv #(read1 kb %) '[CxSwA CxSwLow]))
        gone  (fn [kb] (v/retract! kb @h) (read2 kb))
        run   (fn ([label ops] (one-outcome! label (into wire ops) read2 cap))
                ([label ops observe] (one-outcome! label (into wire ops) observe cap)))
        never (run "never stated" facts)
        held  (run "held" (conj facts mark))
        split (run "denied below" (conj facts mark deny))]
    (is (= [true true false] (first held)) "the known-true fold beats the default negation")
    (is (= (first held) (first split)) "the context above the denial reads as with no denial")
    (is (= (second never) (second split)) "the context below it reads each spelling as written")
    (is (= split (run "derived, denied below" (-> facts (into rule) (conj deny)))))
    (is (= never (run "retracted" (conj facts mark deny) gone)))
    (is (= never (run "derived, premise retracted" (-> facts (into rule) (conj deny)) gone))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-defeat-below-a-split-fact-moves-no-class-above-it
  ;; a sample of each scenario's 120 or 720 orderings; the ^:slow twin walks every one
  (a-defeat-below-a-split-fact ordering-sample))

(deftest ^:slow every-ordering-of-a-defeat-below-a-split-fact-moves-no-class-above-it
  (a-defeat-below-a-split-fact nil))

(defn- a-firing-over-a-split-fact
  "A known-true rule `swRel -> swLinked`, a default `(swLinked Ada Bea)` and a default
  `(not (swLinked Ada Bea))` beside the KB above.  The firing over the sorted row is
  known-true, so CxSwA reads `(swLinked Ada Bea)` over its negation with or without the
  denial.  CxSwLow reads no sorted row, so its two default `swLinked` facts are a
  dilemma there.  Over `cap` of the orderings, or all of them."
  [cap]
  (let [wire  #(do (v/assert % '(genlCx CxSwA CxUniverse) 'CxUniverse {:strength :monotonic})
                   (v/assert % '(genlCx CxSwLow CxSwA) 'CxUniverse {:strength :monotonic}))
        facts [#(v/assert % '(implies (swRel ?x ?y) (swLinked ?x ?y)) 'CxSwA
                          {:direction :forward :strength :monotonic})
               #(v/assert % '(swRel Bea Ada) 'CxSwA {:strength :monotonic})
               #(v/assert % '(swLinked Ada Bea) 'CxSwA)
               #(v/assert % '(not (swLinked Ada Bea)) 'CxSwA)
               #(v/assert % '(symmetric swRel) 'CxSwA)]
        deny  #(v/assert % '(not (symmetric swRel)) 'CxSwLow {:strength :monotonic})
        read1 (fn [kb reader]
                (mapv #(v/ask? kb % reader)
                      '[(swRel Ada Bea) (swLinked Ada Bea) (not (swLinked Ada Bea))]))
        read2 (fn [kb] (mapv #(read1 kb %) '[CxSwA CxSwLow]))
        run   (fn [label ops] (one-outcome! label (into [wire] ops) read2 cap))]
    (is (= [[true true false] [true true false]] (run "held" facts)))
    (is (= [[true true false] [false true true]] (run "denied below" (conj facts deny)))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-firing-over-a-split-fact-takes-its-class-per-reader
  ;; a sample of each scenario's 720 or 5040 orderings; the ^:slow twin walks every one
  (a-firing-over-a-split-fact ordering-sample))

(deftest ^:slow every-ordering-of-a-firing-over-a-split-fact-takes-its-class-per-reader
  (a-firing-over-a-split-fact nil))

;; ---- the forward chaining depth bound -------------------------------------
;;
;; A run's `:max-depth` refuses a firing whose conclusion would sit deeper than it, and the
;; depth is read off the conclusion's antecedents.  A premise mark that came and went, or
;; landed after the chain below it, must leave the depth a KB without that history would
;; hold.  The bounded assert runs last in every ordering, inside `observe`, because which
;; assert carries a bound is the caller's choice and not part of the knowledge.

(deftest a-premise-mark-that-came-and-went-leaves-the-depth-bound-order-independent
  ;; `(dbB DbX DbY)` is derived at depth 1 from `(dbA DbX DbY)`, asserted as a premise and
  ;; retracted.  The retraction keeps it on its justification, so a firing over it and
  ;; `(dbD DbX DbY)` sits at depth 2 and a run bounded at 1 refuses it — as it does in the
  ;; orderings where the premise mark came and went before the derivation.
  (let [rule-ab  #(v/assert-rule % '[(dbA ?x ?y)] '(dbB ?x ?y) 'CxUniverse {:direction :forward})
        rule-bdc #(v/assert-rule % '[(dbB ?x ?y) (dbD ?x ?y)] '(dbC ?x ?y) 'CxUniverse
                                 {:direction :forward})
        fact-a   #(v/assert % '(dbA DbX DbY) 'CxUniverse)
        mark-b   #(v/assert % '(dbB DbX DbY) 'CxUniverse)
        unmark-b #(v/retract! % (v/handle-of % '(dbB DbX DbY) 'CxUniverse))
        observe  (fn [kb]
                   (v/assert kb '(dbD DbX DbY) 'CxUniverse {:max-depth 1})
                   {:concluded (boolean (seq (v/sentexes-matching kb '(dbC DbX DbY) 'CxUniverse)))
                    :derived   (boolean (seq (v/sentexes-matching kb '(dbB DbX DbY) 'CxUniverse)))})]
    (is (= {:concluded false :derived true}
           (one-outcome-under! "a premise mark that came and went"
                               [[mark-b unmark-b] [fact-a] [rule-ab] [rule-bdc]] observe))
        "the bound refuses the depth-2 firing in every ordering"))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-premise-mark-landing-on-a-derived-sentex-leaves-the-depth-bound-order-independent
  ;; The mirror image: `(dbB DbX DbY)` held as a premise sits at depth 0, so `(dbC DbX DbY)`
  ;; sits at 1 and `(dbG DbX DbY)` at 2, whether the mark arrived before the chain or
  ;; after it.  A mark arriving after re-fires the rules over `(dbB DbX DbY)` and so
  ;; re-derives `(dbC DbX DbY)`, but nothing re-derives `(dbG DbX DbY)`: its depth falls
  ;; only as the network pushes the fall down.  A firing over it and `(dbE DbX DbY)` sits
  ;; at depth 3 and passes a run bounded at 3.
  (let [rule-ab  #(v/assert-rule % '[(dbA ?x ?y)] '(dbB ?x ?y) 'CxUniverse
                                 {:direction :forward})
        rule-bdc #(v/assert-rule % '[(dbB ?x ?y) (dbD ?x ?y)] '(dbC ?x ?y) 'CxUniverse
                                 {:direction :forward})
        rule-cg  #(v/assert-rule % '[(dbC ?x ?y)] '(dbG ?x ?y) 'CxUniverse
                                 {:direction :forward})
        fact-a   #(v/assert % '(dbA DbX DbY) 'CxUniverse)
        fact-d   #(v/assert % '(dbD DbX DbY) 'CxUniverse)
        mark-b   #(v/assert % '(dbB DbX DbY) 'CxUniverse)
        observe  (fn [kb]
                   (v/assert-rule kb '[(dbG ?x ?y) (dbE ?x ?y)] '(dbF ?x ?y) 'CxUniverse
                                  {:direction :forward})
                   (v/assert kb '(dbE DbX DbY) 'CxUniverse {:max-depth 3})
                   (boolean (seq (v/sentexes-matching kb '(dbF DbX DbY) 'CxUniverse))))]
    ;; the three rules keep one order, which the depths do not read: 120 orderings
    ;; rather than 720
    (is (true? (one-outcome-under! "a premise mark landing on a derived sentex"
                                   [[rule-ab rule-bdc rule-cg] [fact-a] [fact-d] [mark-b]]
                                   observe))
        "the bound admits the depth-3 firing in every ordering"))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a bounded backward search ------------------------------------------

(deftest a-capped-proof-answers-the-same-whichever-rule-arrived-first
  ;; Three backward rules conclude one goal with a witness each, so a cap of one answer is a
  ;; choice among them.  The candidates come off the consequent index in handle order, which
  ;; is assertion order, and both executors truncate on that list: the DFS stops partway
  ;; through its frames and the node engine pops a frontier ordered by an estimate that ties
  ;; three ways.  The test asks both engines through a `binding`, not
  ;; `tu/query-engine-override`, because it drives the choice instead of standing aside.
  (doseq [engine [:dfs :inference]]
    (binding [v/*query-engine* engine]
      (let [ops     [#(v/assert-rule % '[(p_src_a ?x)] '(p_reach ?x) 'CxUniverse
                                     {:direction :backward})
                     #(v/assert-rule % '[(p_src_b ?x)] '(p_reach ?x) 'CxUniverse
                                     {:direction :backward})
                     #(v/assert-rule % '[(p_src_c ?x)] '(p_reach ?x) 'CxUniverse
                                     {:direction :backward})
                     #(v/assert % '(p_src_a PrA) 'CxUniverse)
                     #(v/assert % '(p_src_b PrB) 'CxUniverse)
                     #(v/assert % '(p_src_c PrC) 'CxUniverse)]
            reached (fn [kb budget]
                      (into #{} (map #(get % '?x))
                            (:results (v/prove-within kb '(p_reach ?x) 'CxUniverse budget))))
            observe (fn [kb]
                      {:capped (reached kb {:max-results 1 :max-depth 3})
                       :whole  (reached kb {:max-depth 3})})
            result  (one-outcome-necessarily! (str "capped proof under " engine) ops observe 24)]
        (testing (str "and the reading is the sensible one under " engine)
          (is (= 1 (count (:capped result)))
              "a cap of one really is a choice among the three rules")
          (is (contains? (:whole result) (first (:capped result)))
              "and the answer it chose is one of the answers")
          (is (= '#{PrA PrB PrC} (:whole result))
              "while the uncapped run still reaches every witness")))))
  (tu/clear-kb! (tu/test-kb)))

(defn- capped-reading
  "What a capped read of `goal` is held to across orderings: whether every answer of the
  first bounded step is an answer of the uncapped read, that step's `:status` and `:count`,
  and how many times each answer appears across every step `resume` returns until the
  search is exhausted.  Which answer the first step holds is left out: `docs/anytime.md`
  states that a stored literal's matches arrive in index order, so the choice follows
  arrival order."
  [run goal]
  (let [answers (fn [r] (mapv #(get % '?x) (:results r)))
        whole   (set (answers (run goal {})))
        capped  (run goal {:max-results 1})
        steps   (take-while some? (iterate #(when (:resume %) (v/resume % {:max-results 1}))
                                           capped))]
    {:whole   whole
     :member? (every? whole (answers capped))
     :status  (:status capped)
     :count   (:count capped)
     :resumed (frequencies (mapcat answers steps))}))

(deftest a-capped-answer-is-one-of-the-answers-whichever-fact-arrived-first
  ;; Three stored facts answer one goal, so a cap of one is the index's choice: a literal's
  ;; matches stream in the order the index holds their handles, which follows arrival order,
  ;; and sorting first would realize the whole extent that `:max-results` bounds.  This
  ;; asserts the contract of `docs/anytime.md` for a capped read ("Which node it stops
  ;; *on*") on `ask-within` and on `prove-within` under both executors: the capped answer is
  ;; one of the answers, the step reports `:capped` with a count of one, and the steps
  ;; `resume` returns hold every answer exactly once, the same in every ordering.  The rule
  ;; half of the choice is content-first and asserted above.
  (doseq [engine [:dfs :inference]]
    (binding [v/*query-engine* engine]
      (let [ops     [#(v/assert % '(awp AwA) 'CxUniverse)
                     #(v/assert % '(awp AwB) 'CxUniverse)
                     #(v/assert % '(awp AwC) 'CxUniverse)]
            observe (fn [kb]
                      {:ask   (capped-reading (fn [g b] (v/ask-within kb g 'CxUniverse b))
                                              '(awp ?x))
                       :prove (capped-reading (fn [g b] (v/prove-within kb g 'CxUniverse
                                                                        (assoc b :max-depth 3)))
                                              '(awp ?x))})
            result  (one-outcome-necessarily! (str "capped read under " engine) ops observe)]
        (testing (str "and the reading is the sensible one under " engine)
          (doseq [k [:ask :prove]]
            (is (= '#{AwA AwB AwC} (get-in result [k :whole])) (str k " reaches every fact"))
            (is (true? (get-in result [k :member?]))
                (str k ": the capped answer is one of the answers"))
            (is (= [:capped 1] ((juxt :status :count) (get result k)))
                (str k ": a cap of one is a choice among three"))
            (is (= '{AwA 1 AwB 1 AwC 1} (get-in result [k :resumed]))
                (str k ": resuming hands back each answer once")))))))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a generator's generated rules -----------------------------------------

(deftest an-arity-declared-after-the-facts-reads-the-same-in-every-order
  ;; The declaration arrives in the reading, after every fact, so each ordering meets a
  ;; binding arriving over stored tuples.  Each tuple is inert at either strength, and
  ;; `conflicts` reports one `:arity` conflict per tuple, the same in every order.
  (let [facts   '[(oiarity Aa Bb Cc) (oiarity Dd Ee Ff) (oiarity Gg Hh Ii) (oiarity Jj Kk Ll)]
        ops     (mapv (fn [f] #(v/assert % f 'CxUniverse {:strength :monotonic})) facts)
        observe (fn [kb]
                  (v/assert kb '(binary_predicate oiarity) 'CxUniverse)
                  (into #{} (comp (filter #(= :arity (:kind %))) (map :sentence))
                        (v/conflicts kb)))]
    (is (= (into #{} (map #(list 'contradicts %)) facts)
           (one-outcome! "the inert tuples" ops observe))))
  (tu/clear-kb! (tu/test-kb)))

(defn- generator!
  "The miniature generator: the two member types made forced-monotonic, and the rule writing an
  arity rule per `typeArity` mapping fact."
  [kb]
  (doseq [t '[binary_thing ternary_thing]]
    (v/assert kb (list 'forced_monotonic_predicate t) 'CxUniverse))
  (v/assert kb '(implies (typeArity ?type ?n) (implies (?type ?relation) (arity ?relation ?n)))
            'CxUniverse {:direction :forward}))

(deftest a-generator-and-its-generated-rules-are-order-independent
  ;; The shape CxUniverse's arity vocabulary uses (docs/generators.md), over a miniature:
  ;; one rule whose consequent is itself a rule, a mapping fact that fills the hole, and
  ;; members of the type the hole names.  The generated rule is minted when its mapping fact
  ;; arrives, before, after or between the members it fires on.  120 orderings.  It concludes
  ;; a forced-monotonic arity binding only from forced-monotonic antecedents, so the
  ;; generator's op declares the two types forced-monotonic, as the engine's baseline holds
  ;; CxUniverse's exact-arity classes.
  (let [ops [#(generator! %)
             #(v/assert % '(typeArity binary_thing 2) 'CxUniverse)
             #(v/assert % '(typeArity ternary_thing 3) 'CxUniverse)
             #(v/assert % '(binary_thing pairOf) 'CxUniverse)
             #(v/assert % '(ternary_thing tripleOf) 'CxUniverse)]
        observe (fn [kb]
                  {:pair   (boolean (seq (v/sentexes-matching kb '(arity pairOf 2) 'CxUniverse)))
                   :triple (boolean (seq (v/sentexes-matching kb '(arity tripleOf 3) 'CxUniverse)))
                   ;; the hole is filled per mapping fact, so one type's rule must not
                   ;; conclude for a member of the other
                   :crossed (boolean (seq (v/sentexes-matching kb '(arity pairOf 3) 'CxUniverse)))
                   :rows    (count (v/sentexes-matching kb '(arity ?r ?n) 'CxUniverse))
                   :conflicts (count (v/conflicts kb))})
        result (one-outcome-necessarily! "generator generating" ops observe)]
    (testing "and the one reading is one arity per member, from its own type's rule"
      (is (true? (:pair result)))
      (is (true? (:triple result)))
      (is (false? (:crossed result)))
      (is (= 2 (:rows result)))
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

(deftest withdrawing-a-generators-premise-is-order-independent
  ;; The withdrawal half.  A generated rule is justified by the fact that minted it, so
  ;; retracting the fact must take the rule's conclusions with it and leave every other
  ;; type's alone — whenever in the sequence the retraction lands.  The retract names the
  ;; handle its own assert allocated, so the two are one chain; 5!/2! = 60 orderings.
  (let [handle (volatile! nil)
        chains [[#(generator! %)]
                [#(vreset! handle (v/assert % '(typeArity binary_thing 2) 'CxUniverse))
                 #(v/retract! % @handle)]
                [#(v/assert % '(typeArity ternary_thing 3) 'CxUniverse)]
                [#(v/assert % '(binary_thing pairOf) 'CxUniverse)]
                [#(v/assert % '(ternary_thing tripleOf) 'CxUniverse)]]
        observe (fn [kb]
                  {:pair    (boolean (seq (v/sentexes-matching kb '(arity pairOf 2) 'CxUniverse)))
                   :triple  (boolean (seq (v/sentexes-matching kb '(arity tripleOf 3) 'CxUniverse)))
                   :member  (boolean (seq (v/sentexes-matching kb '(binary_thing pairOf) 'CxUniverse)))
                   :mapping (boolean (seq (v/sentexes-matching kb '(typeArity binary_thing 2)
                                                               'CxUniverse)))
                   :rows    (count (v/sentexes-matching kb '(arity ?r ?n) 'CxUniverse))
                   :conflicts (count (v/conflicts kb))})
        result (one-outcome-under! "generator withdrawal" chains observe)]
    (testing "the withdrawn fact takes its own conclusion and nothing else"
      (is (false? (:pair result)) "the generated rule's conclusion goes with its premise")
      (is (false? (:mapping result)))
      (is (true? (:member result)) "the membership was asserted and stands on its own")
      (is (true? (:triple result)) "the other type's rule is untouched")
      (is (= 1 (:rows result)))
      (is (zero? (:conflicts result))))
    (tu/clear-kb! (tu/test-kb))))

;; ---- the entry point stores the clash in every order ---------------------

(defn- lattice-cell!
  "Write the three sentences of CxB in `order` into a fresh lattice, catching the entry
  point's refusal, and read back what the KB holds and believes.

  The lattice is prompt 03's and prompt 08's:

      CxUniverse   (genl chi thing) (genl dog thing) (genl cat thing)  (genl chi dog)
       └─ CxA      (disjoint dog cat)             :default
            └─ CxB (not (disjoint dog cat))       :monotonic
                   (chi Kit)  (cat Kit)

  CxB disbelieves the separation, so from CxB `chi` and `cat` are not disjoint and the two
  memberships of `Kit` clash with nothing.  Everything in CxUniverse is known-true; the
  one defeasible ingredient is the separation, which is what the denial withdraws."
  [cat-strength order]
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [CxA CxB chi_t dog_t cat_t Kit]
      (doseq [t [chi_t dog_t cat_t]]
        (v/assert kb (list 'genl t 'thing) 'CxUniverse {:strength :monotonic}))
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'genlCx CxB CxA) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'genl chi_t dog_t) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'disjoint dog_t cat_t) CxA)
      (let [refused (atom 0)
            write!  {:chi    #(v/assert kb (list chi_t Kit) CxB)
                     :cat    #(v/assert kb (list cat_t Kit) CxB {:strength cat-strength})
                     :denial #(v/assert kb (list 'not (list 'disjoint dog_t cat_t)) CxB
                                        {:strength :monotonic})}]
        (doseq [k order]
          (try ((write! k)) (catch clojure.lang.ExceptionInfo _ (swap! refused inc))))
        {:refused @refused
         :stored  (count (filter some?
                                 [(v/handle-of kb (list chi_t Kit) CxB)
                                  (v/handle-of kb (list cat_t Kit) CxB)
                                  (v/handle-of kb (list 'not (list 'disjoint dog_t cat_t)) CxB)]))
         :chi?    (v/ask? kb (list chi_t Kit) CxB)
         :cat?    (v/ask? kb (list cat_t Kit) CxB)
         :contra  (count (v/contradictions kb))}))))

(def ^:private lattice-orders
  (into [] (permutations [:chi :cat :denial])))

(deftest a-definitional-clash-is-stored-whatever-the-write-order
  ;; Six write orders, both strengths of `(cat Kit)`.  When `(chi Kit)` is offered in two of
  ;; them, CxB still reads the separation and `(cat Kit)` may be known-true.  A refusal that
  ;; turned on arrival order would be one the writer cannot predict, so the entry point
  ;; stores the sentence in every order.
  ;;
  ;; The separation is `:default` in CxA and reaches `chi` over the known-true `(genl chi
  ;; dog)`, and the denial in CxB takes the separation out of CxB's view.  One outcome, all
  ;; six orders, both strengths.
  (doseq [cat-strength [:monotonic :default]]
    (testing (str "(cat Kit) " cat-strength)
      (let [readings (mapv #(lattice-cell! cat-strength %) lattice-orders)]
        (is (= 1 (count (distinct readings)))
            (str "one reading over six orders — " (pr-str (frequencies readings))))
        (let [r (first readings)]
          (is (zero? (:refused r)) "nothing is turned away in any order")
          (is (= 3 (:stored r))    "and all three sentences are held")
          (is (true? (:chi? r)))
          (is (true? (:cat? r))    "both memberships stand at CxB")
          (is (zero? (:contra r))  "and no pair is reported to a reader that reads none")))))
  (tu/clear-kb! (tu/test-kb)))

;; ---- the taxonomy's scoped reads answer what a fresh memo answers -------------

(def ^:private wo-contexts '[CxUniverse CxWoTop CxWoA CxWoB CxWoAA])

(def ^:private wo-rule
  "A rule concluding a membership of the second separation from one of the first, so a
  loser of one nogood withdraws a member of another."
  '(set/forwardRule (implies (wo_kc ?x) (wo_kd ?x))))

(defn- wo-setup!
  "`CxWoA` and `CxWoB` under `CxWoTop`, `CxWoAA` under `CxWoA`, an `irreflexive` mark,
  an argument-preservation declaration, two separations the stream's writes form nogoods
  under, and `wo-rule` between them."
  [kb]
  (let [m {:strength :monotonic}]
    (doseq [[sub sup] '[[CxWoTop CxUniverse] [CxWoA CxWoTop] [CxWoB CxWoTop] [CxWoAA CxWoA]]]
      (v/assert kb (list 'genlCx sub sup) 'CxUniverse m))
    (doseq [s '[(irreflexive woSelf) (binary_predicate woCarries)
                (transitiveInArgInverse woCarries 1 genl) (genl woHauler animal) (genl woCart woHauler)
                (genl wo_ka animal) (genl wo_kb animal) (genl wo_kc animal)
                (disjoint wo_kb wo_kc) (genl wo_kd animal) (genl wo_ke animal)
                (disjoint wo_kd wo_ke)]]
      (v/assert kb s 'CxUniverse m))
    (v/assert kb wo-rule 'CxWoTop m)))

(defn- wo-op
  "One write of a stream over every route a reader's decision reads: a self tuple, a
  predicate edge bringing a predicate under the mark, a length binding and the tuples it
  breaks, an inherited claim and the denials it convicts, a fact no nogood reads, a
  `genl` edge into a separated type its denial withdraws at `CxWoA`, an `except` of the
  denial below it, a membership of the separated type at the `except`'s reader, a rule
  concluding a membership of a second separation from one of the first, so a loser of
  one nogood withdraws a member of another, the same through a guarded firing, an
  equality merging two individuals, an `except` of a membership, `genlCx` edges that
  widen `CxWoB`'s and `CxWoAA`'s ancestor sets, each stated in `CxUniverse` or in a
  context the widened reader does not see, and retractions of each.  An op `[:except s c
  in]` excepts `s` in `c` from context `in`."
  [^java.util.Random rng]
  (let [ctx  #(nth (subvec wo-contexts 1) (.nextInt rng (dec (count wo-contexts))))
        ind  #(nth '[WoA WoB WoC] (.nextInt rng 3))
        bone #(nth '[WoBone0 WoBone1] (.nextInt rng 2))
        str8 #(if (zero? (.nextInt rng 3)) {:strength :monotonic} {})
        m    {:strength :monotonic}]
    (case (.nextInt rng 35)
      (0 1)  (let [x (ind)] [:assert (list 'woSelf x x) (ctx) (str8)])
      2      (let [x (ind)] [:retract (list 'woSelf x x) (ctx)])
      3      [:assert '(genl woSub woSelf) (ctx) m]
      4      [:retract '(genl woSub woSelf) (ctx)]
      5      (let [x (ind)] [:assert (list 'woSub x x) (ctx) (str8)])
      6      [:assert '(arity woLen 2) (ctx) m]
      7      [:retract '(arity woLen 2) (ctx)]
      (8 9)  [:assert (list 'woLen (ind) (ind) (ind)) (ctx) (str8)]
      10     [:assert (list 'woCarries 'woHauler (bone)) (ctx) m]
      (11 12) [:assert (list 'not (list 'woCarries 'woCart (bone))) (ctx) (str8)]
      13     [:retract (list 'not (list 'woCarries 'woCart (bone))) (ctx)]
      14     [:assert (list 'woLedger (ind) (ind)) (ctx) (str8)]
      15     [:retract (list 'woCarries 'woHauler (bone)) (ctx)]
      16     [:assert '(genl wo_ka wo_kb) 'CxWoA {}]
      17     [:assert '(not (genl wo_ka wo_kb)) 'CxWoA m]
      18     [:retract '(not (genl wo_ka wo_kb)) 'CxWoA]
      19     [:assert (list (if (zero? (.nextInt rng 2)) 'wo_ka 'wo_kc) (ind)) (ctx) (str8)]
      20     [:except '(not (genl wo_ka wo_kb)) 'CxWoA 'CxWoAA]
      21     [:assert (list 'wo_kc (ind)) 'CxWoAA {}]
      22     [:assert (list 'wo_kb (ind)) (ctx) (str8)]
      23     [:assert (list 'wo_kc (ind)) (ctx) (str8)]
      (24 25) [:assert (list 'wo_ke (ind)) (ctx) (str8)]
      26     [:assert wo-rule 'CxWoTop m]
      27     [:retract wo-rule 'CxWoTop]
      28     [:assert '(set/forwardRule (implies (and (wo_ka ?x) (unknown (wo_ke ?x))) (wo_kd ?x)))
              'CxWoA m]
      29     (if (zero? (.nextInt rng 2))
               [:assert '(sameAs WoB WoC) 'CxWoB m]
               [:retract '(sameAs WoB WoC) 'CxWoB])
      30     [:except (list 'wo_kb (ind)) 'CxWoA 'CxWoAA]
      31     [:assert '(genlCx CxWoB CxWoA) (nth '[CxUniverse CxWoA] (.nextInt rng 2)) m]
      32     [:retract '(genlCx CxWoB CxWoA) (nth '[CxUniverse CxWoA] (.nextInt rng 2))]
      33     [:assert '(genlCx CxWoAA CxWoB) (nth '[CxUniverse CxWoB] (.nextInt rng 2)) m]
      34     [:retract '(genlCx CxWoAA CxWoB) (nth '[CxUniverse CxWoB] (.nextInt rng 2))])))

(defn- tx-except
  "Assert, in `ctx`, an `except` of the sentex `sentence` holds in `in`."
  [kb sentence in ctx]
  (v/assert kb (list 'except (sx/sentex-handle (v/handle-of kb sentence in))) ctx
            {:strength :monotonic}))

(def ^:private tx-types '[wo_ka wo_kb wo_kc wo_kd wo_ke woSub woSelf woHauler animal])

(defn- tx-op
  "One write of `wo-op`'s stream, or of the writes that put a taxonomy supporter in the
  supporter entries (`exc/supporter-entries`) without moving an edge: an `except` of
  a `genlCx` or a `genl` edge, an edge asserted beside a rule that concludes it from a
  nogood candidate, and an `except` of a candidate."
  [^java.util.Random rng]
  (let [m {:strength :monotonic}]
    (if (zero? (.nextInt rng 2))
      (wo-op rng)
      (case (.nextInt rng 13)
        0  [:except '(genlCx CxWoAA CxWoB) 'CxUniverse 'CxWoAA]
        1  [:except '(genlCx CxWoB CxWoA) 'CxUniverse 'CxWoB]
        2  [:except '(genlCx CxWoB CxWoA) 'CxWoA 'CxWoB]
        3  [:assert '(set/forwardRule (implies (wo_kb WoA) (genl woSub woSelf))) 'CxWoTop m]
        4  [:retract '(set/forwardRule (implies (wo_kb WoA) (genl woSub woSelf))) 'CxWoTop]
        5  [:assert '(set/forwardRule (implies (wo_kc WoB) (genlCx CxWoAA CxWoB))) 'CxUniverse m]
        6  [:assert '(genl woSub woSelf) 'CxWoA {}]
        7  [:retract '(genl woSub woSelf) 'CxWoA]
        8  [:except '(genl woSub woSelf) 'CxWoA 'CxWoAA]
        9  [:except '(genl wo_ka wo_kb) 'CxWoA 'CxWoB]
        10 [:assert '(set/forwardRule (implies (wo_kc ?x) (genl wo_ka wo_ke))) 'CxWoA m]
        11 [:assert '(genlCx CxWoAA CxWoB) 'CxUniverse m]
        12 [:except '(wo_kc WoB) 'CxWoTop 'CxWoAA]))))

(defn- tx-reads
  "What every reader of `wo-contexts` reads of the taxonomy `tx` through its memos: whether
  each relation needs its supporters asked, each context's ancestor and descendant sets,
  `sees?` for each pair, and the `genls` and `specs` of each type of `tx-types`."
  [tx]
  (let [t @tx]
    {:filter-active [(#'tax/relation-filter-active? t :genl) (#'tax/relation-filter-active? t :genlCx)]
     :up    (into {} (for [c wo-contexts] [c (tax/context-up tx c)]))
     :down  (into {} (for [c wo-contexts] [c (tax/context-down tx c)]))
     :sees  (into {} (for [a wo-contexts b wo-contexts] [[a b] (boolean (tax/sees? tx a b))]))
     :genls (into {} (for [c wo-contexts a tx-types] [[c a] (tax/genls tx a c)]))
     :specs (into {} (for [c wo-contexts a tx-types] [[c a] (tax/specs tx a c)]))}))

(defn- tx-stream-mismatch
  "The first `[step op read]` after which a read of `tx-reads` through the KB's taxonomy,
  whose memos the reads after every earlier write filled, differs from the same read
  through a detached copy, whose memos are empty (`tax/detached-copy`), over `steps`
  writes of `seed`'s stream, or nil."
  [seed steps]
  (let [kb  (tu/fresh)
        rng (java.util.Random. (long seed))]
    (wo-setup! kb)
    (loop [step 0]
      (when (< step steps)
        (let [[kind s c opts :as op] (tx-op rng)]
          (try (case kind
                 :assert  (v/assert kb s c opts)
                 :retract (some->> (v/handle-of kb s c) (v/retract! kb))
                 :except  (when (v/handle-of kb s c) (tx-except kb s c opts)))
               (catch clojure.lang.ExceptionInfo _ nil))
          (let [tx    (reasoning/taxonomy kb)
                memo  (tx-reads tx)
                fresh (tx-reads (tax/detached-copy tx))]
            (if-let [k (first (filter #(not= (memo %) (fresh %)) (keys memo)))]
              [step op k]
              (recur (inc step)))))))))

(deftest the-taxonomy-s-scoped-reads-answer-what-a-fresh-memo-answers-over-a-random-stream
  ;; two seeds of the `^:slow` sweep, so `:default` runs the harness; both read a
  ;; supporter of each relation through the supporter entries for most of their writes.  The
  ;; stream moves the entries by writes that move no edge, which the `:filter-active` memo and the
  ;; closures under a map scope see only through the change clock.
  (is (nil? (tx-stream-mismatch 2 40)))
  (is (nil? (tx-stream-mismatch 11 40)))
  (tu/clear-kb! (tu/test-kb)))

(deftest ^:slow the-taxonomy-s-scoped-reads-answer-what-a-fresh-memo-answers-over-random-streams
  (doseq [seed (range 12 36)]
    (is (nil? (tx-stream-mismatch seed 60)) (str "seed " seed)))
  (tu/clear-kb! (tu/test-kb)))

;; ---- every scoped read under every reading answers what a fresh read answers ---

(def ^:private tx-readings
  "Every reading a scoped taxonomy read is asked under, `[tax/*network-belief* tax/*search*]`."
  [[false nil] [false :withdrawn] [false :belief] [true nil] [true :withdrawn] [true :belief]])

(def ^:private tx-rules
  "Three rules concluding a `genl` edge in `CxWoA`: one from a membership a defeat or an
  except can hide, one from a fact a denial can defeat, and one guarded by a blocker."
  '[(set/forwardRule (implies (wo_kc ?x) (genl wo_ka wo_ke)))
    (set/forwardRule (implies (woBreedOf ?b ?s) (genl ?b ?s)))
    (set/forwardRule (implies (and (woKindOf ?b ?s) (unknown (woblk ?b))) (genl ?b ?s)))])

(defn- tx-setup!
  "`wo-setup!`, `tx-rules` in `CxWoA`, and an arity for the `functional` mark a second
  `genlCx` firing rests on."
  [kb]
  (let [m {:strength :monotonic}]
    (wo-setup! kb)
    (v/assert kb '(arity woRel 2) 'CxUniverse m)
    (doseq [r tx-rules] (v/assert kb r 'CxWoA m))))

(defn- tx-op-moving
  "One write of `tx-op`'s stream, or of the writes that move a scoped read while no edge
  and no supporter entry moves: a second justification joining and leaving a `genl` edge a
  defeat or an except hides (`(wo_kc WoA)` beside `(wo_kc WoB)`), the same for a `genlCx`
  edge an except hides, a denial placing a defeat of a derived edge's antecedent, and a
  guard defeat of a derived edge with a defeat of its blocker."
  [^java.util.Random rng]
  (let [m {:strength :monotonic}]
    (if (pos? (.nextInt rng 3))
      (tx-op rng)
      (case (.nextInt rng 19)
        0  [:assert '(wo_kc WoA) 'CxWoA {}]
        1  [:retract '(wo_kc WoA) 'CxWoA]
        2  [:assert '(wo_kc WoB) 'CxWoA {}]
        3  [:assert '(wo_kb WoB) 'CxWoA m]
        4  [:retract '(wo_kb WoB) 'CxWoA]
        5  [:except '(wo_kc WoB) 'CxWoAA 'CxWoA]
        6  [:assert '(set/forwardRule (implies (irreflexive woSelf) (genlCx CxWoAA CxWoB))) 'CxUniverse m]
        7  [:assert '(set/forwardRule (implies (functional woRel) (genlCx CxWoAA CxWoB))) 'CxUniverse m]
        8  [:assert '(functional woRel) 'CxUniverse m]
        9  [:retract '(functional woRel) 'CxUniverse]
        10 [:except '(irreflexive woSelf) 'CxUniverse 'CxWoAA]
        11 [:assert '(woBreedOf wo_ke wo_ka) 'CxWoA {}]
        12 [:assert '(not (woBreedOf wo_ke wo_ka)) (nth '[CxWoB CxWoA] (.nextInt rng 2)) m]
        13 [:retract '(not (woBreedOf wo_ke wo_ka)) (nth '[CxWoB CxWoA] (.nextInt rng 2))]
        14 [:assert '(woKindOf wo_kd wo_ka) 'CxWoA {}]
        15 [:assert '(woblk wo_kd) 'CxWoB {}]
        16 [:retract '(woblk wo_kd) 'CxWoB]
        17 [:assert '(not (woblk wo_kd)) 'CxWoAA m]
        18 [:retract '(not (woblk wo_kd)) 'CxWoAA]))))

(defn- tx-reads-under
  "`tx-reads` under `reading`, with `genl?` for each pair of `tx-types`, the direct
  neighbours and the separable cuts of each type, at each context."
  [tx [net? search]]
  (binding [tax/*network-belief* net? tax/*search* search]
    (assoc (tx-reads tx)
           :genl?     (into {} (for [c wo-contexts a tx-types b tx-types] [[c a b] (tax/genl? tx a b c)]))
           :direct    (into {} (for [c wo-contexts a tx-types]
                                 [[c a] [(tax/direct-genls tx a c) (tax/direct-specs tx a c)]]))
           :separable (into {} (for [c wo-contexts a tx-types] [[c a] (#'tax/separable-genls-at tx a c)])))))

(defn- tx-readings-mismatch
  "The first `[step op reading read]` after which a read of `tx-reads-under` through the
  KB's taxonomy differs from the same read under the same reading through a detached copy
  (`tax/detached-copy`), over `steps` writes of `seed`'s `tx-op-moving` stream.  After each
  write the six readings are read through the KB's taxonomy in an order the seed shuffles,
  so a memo one reading fills is offered to the readings after it."
  [seed steps]
  (let [kb  (tu/fresh)
        rng (java.util.Random. (long seed))]
    (tx-setup! kb)
    (loop [step 0]
      (when (< step steps)
        (let [[kind s c opts :as op] (tx-op-moving rng)]
          (try (case kind
                 :assert  (v/assert kb s c opts)
                 :retract (some->> (v/handle-of kb s c) (v/retract! kb))
                 :except  (when (v/handle-of kb s c) (tx-except kb s c opts)))
               (catch clojure.lang.ExceptionInfo _ nil))
          (let [tx    (reasoning/taxonomy kb)
                order (let [l (java.util.ArrayList. ^java.util.Collection tx-readings)]
                        (java.util.Collections/shuffle l rng)
                        (vec l))
                memo  (into {} (map (fn [rd] [rd (tx-reads-under tx rd)])) order)
                diff  (first (for [rd tx-readings
                                   :let [fresh (tx-reads-under (tax/detached-copy tx) rd)]
                                   k (keys fresh)
                                   :when (not= (get-in memo [rd k]) (get fresh k))]
                               [step op rd k]))]
            (or diff (recur (inc step)))))))))

(deftest every-scoped-read-under-every-reading-answers-what-a-fresh-read-answers-over-a-random-stream
  ;; two seeds of the `^:slow` sweep below, so `:default` runs the harness
  (is (nil? (tx-readings-mismatch 2 40)))
  (is (nil? (tx-readings-mismatch 11 40)))
  (tu/clear-kb! (tu/test-kb)))

(deftest ^:slow every-scoped-read-under-every-reading-answers-what-a-fresh-read-answers-over-random-streams
  (doseq [seed (range 12 36)]
    (is (nil? (tx-readings-mismatch seed 60)) (str "seed " seed)))
  (tu/clear-kb! (tu/test-kb)))

;; ---- the candidate journal answers what a recompute answers ------------------

(def ^:private jo-contexts '[CxJoTop CxJoA CxJoB CxJoAA])

(defn- jo-setup!
  "`CxJoA` and `CxJoB` under `CxJoTop`, `CxJoAA` under `CxJoA`, a mark of each tuple
  family, the arguments of an inherited claim, two types under a third, two rules
  concluding from a self tuple, so a candidate has consequences, and two fillers of one
  determinant no context sees together."
  [kb]
  (let [m {:strength :monotonic}]
    (doseq [[sub sup] '[[CxJoTop CxUniverse] [CxJoA CxJoTop] [CxJoB CxJoTop] [CxJoAA CxJoA]]]
      (v/assert kb (list 'genlCx sub sup) 'CxUniverse m))
    (doseq [s '[(irreflexive joSelf) (anti_symmetric joAnti) (functional joFun)
                (anti_transitive joChain) (asymmetric joAsym) (binary_predicate joCarries)
                (transitiveInArgInverse joCarries 1 genl) (genl joHauler animal) (genl joCart joHauler)
                (genl jo_dog jo_animal) (genl jo_cat jo_animal) (genl joLenSub joLen)
                (disjoint jo_pet jo_cat)]]
      (v/assert kb s 'CxUniverse m))
    (doseq [r '[(set/forwardRule (implies (joSelf ?x ?x) (jo_tagged ?x)))
                (set/forwardRule (implies (jo_tagged ?x) (jo_tag_two ?x)))]]
      (v/assert kb r 'CxJoTop m))
    ;; two fillers a context edge the stream writes makes visible together
    (v/assert kb '(joFun JoA JoB) 'CxJoAA)
    (v/assert kb '(joFun JoA JoC) 'CxJoB)))

(defn- jo-op
  "One write of a stream over every family's candidates: the tuples each mark reads, a
  predicate edge bringing a predicate under a mark, two length bindings a `genl` edge
  pairs and the tuples they break, both polarities of a body, memberships and the
  declarations over them, a type edge relating a separation's two types, a metatype and
  its members in both polarities, an inherited
  claim and its denials, an `except`, a context edge, and retractions.  A retraction
  takes the sentence in whichever context holds it."
  [^java.util.Random rng]
  (let [ctx  #(nth jo-contexts (.nextInt rng (count jo-contexts)))
        ind  #(nth '[JoA JoB JoC] (.nextInt rng 3))
        str8 #(if (zero? (.nextInt rng 3)) {:strength :monotonic} {})
        bin  (fn [f] (list f (ind) (ind)))
        m    {:strength :monotonic}
        op   (fn [s] [(if (zero? (.nextInt rng 3)) :retract :assert) s (ctx) (str8)])]
    (case (.nextInt rng 19)
      0  (op (let [x (ind)] (list 'joSelf x x)))
      1  (op (bin 'joAnti))
      2  (op (bin 'joFun))
      3  (op (bin 'joChain))
      4  (op (bin 'joAsym))
      5  [(if (.nextBoolean rng) :assert :retract) '(genl joSub joSelf) (ctx) m]
      6  (op (let [x (ind)] (list 'joSub x x)))
      7  [(if (.nextBoolean rng) :assert :retract)
          (if (.nextBoolean rng) '(arity joLen 2) '(arity joLenSub 3)) (ctx) m]
      8  (op (list 'joLen (ind) (ind) (ind)))
      9  (op (let [b (list 'jo_neg (ind))] (if (.nextBoolean rng) b (list 'not b))))
      10 (op (list (if (.nextBoolean rng) 'jo_dog 'jo_cat) (ind)))
      11 [(if (.nextBoolean rng) :assert :retract)
          (nth '[(disjoint jo_dog jo_cat) (disjoint jo_dog jo_animal) (covering jo_animal jo_dog jo_cat)
                 (covering jo_pet jo_dog jo_cat) (disjoint jo_pet jo_dog)]
               (.nextInt rng 5))
          (ctx) m]
      12 (if (.nextBoolean rng)
           [:assert '(joCarries joHauler JoBone) (ctx) m]
           (op '(not (joCarries joCart JoBone))))
      13 [:except (list 'joSelf (ind) (ind)) (ctx)]
      14 [(if (.nextBoolean rng) :assert :retract) '(genlCx CxJoAA CxJoB) 'CxUniverse m]
      15 [(if (.nextBoolean rng) :assert :retract) '(genl jo_cat jo_pet) (ctx) m]
      16 (op (list 'joLenSub (ind) (ind)))
      ;; a metatype's members support its clique with no write of their own
      17 [(if (.nextBoolean rng) :assert :retract) '(disjoint_metatype jo_kind) 'CxUniverse m]
      18 (op (let [b (list 'jo_kind (if (.nextBoolean rng) 'jo_dog 'jo_cat))]
               (if (.nextBoolean rng) b (list 'not b)))))))

(defn- jo-apply!
  [kb [kind s c opts]]
  (try (case kind
         :assert  (v/assert kb s c opts)
         :retract (some->> (some #(v/handle-of kb s %) (cons 'CxUniverse jo-contexts)) (v/retract! kb))
         :except  (when-let [h (some #(v/handle-of kb s %) jo-contexts)]
                    (v/assert kb (list 'except (sx/sentex-handle h)) c {:strength :monotonic})))
       (catch clojure.lang.ExceptionInfo _ nil)))

(defn- jo-by-context
  "The candidates of `kb` by the context of their records, as `journal/indexed` keeps
  them."
  [kb]
  (let [recs (:records kb)]
    (reduce (fn [m h] (update m (:context (p/get-sentex recs h)) (fnil conj #{}) h))
            {} (decide/candidate-handles kb))))

(defn- jo-stream-mismatch
  "The first `[step op what]` after which the candidates kept off the candidate journal,
  or the candidates by context kept off it (`journal/indexed`), differ from a recompute,
  over `steps` writes of `seed`'s stream, or nil.  The candidates are read from the last
  position and the handles the journal names since."
  [seed steps]
  (let [kb  (tu/fresh)
        rng (java.util.Random. (long seed))]
    (jo-setup! kb)
    (loop [step 0, cands (set (decide/candidate-handles kb)), at (journal/position (decide/synced kb))]
      (when (< step steps)
        (let [op (jo-op rng)
              _  (jo-apply! kb op)
              [c at' moved] (decide/moves kb at)
              cands' (if moved
                       (reduce #(if (decide/candidate? kb c %2) (conj %1 %2) (disj %1 %2)) cands moved)
                       (set (decide/candidate-handles kb)))
              bad    (cond
                       (not= cands' (set (decide/candidate-handles kb)))                 :candidates
                       (not= (:by (::journal/at (decide/synced kb))) (jo-by-context kb)) :by-context)]
          (if bad [step op bad] (recur (inc step) cands' at')))))))

(deftest the-candidate-journal-answers-what-a-recompute-answers-over-a-random-stream
  ;; one seed of the `^:slow` sweep, so `:default` runs the harness; the second run
  ;; holds the journal to a few handles, so a position falls out of it and the
  ;; candidates are read whole again
  (is (nil? (jo-stream-mismatch 0 40)))
  (with-redefs [journal/bound 3]
    (is (nil? (jo-stream-mismatch 0 40)) "with the journal restarted past three handles"))
  (tu/clear-kb! (tu/test-kb)))

(deftest ^:slow the-candidate-journal-answers-what-a-recompute-answers-over-random-streams
  (doseq [seed (range 1 25)]
    (is (nil? (jo-stream-mismatch seed 60)) (str "seed " seed)))
  (with-redefs [journal/bound 3]
    (doseq [seed (range 25 31)]
      (is (nil? (jo-stream-mismatch seed 60)) (str "seed " seed " with the journal restarted past three handles"))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-bulk-load-leaves-the-negation-candidates-and-nogoods-single-writes-leave
  ;; Lattice: CxA and CxB under CxUniverse, CxD under both.  `(warm Sun)` in CxA and
  ;; `(not (warm Sun))` in CxB form a negation pair at CxD.  The opposed family reads the
  ;; trie when the second polarity is stored (`kv/opposed-adds`), so a bulk load
  ;; whose reads missed its own writes would store both and keep no candidate.  On a
  ;; backend with no bulk path, `with-bulk-writes` runs its body unchanged.
  (tu/with-terms [warm Sun CxA CxB CxD]
    (let [lattice! (fn [kb]
                     (doseq [c [CxA CxB]] (v/assert kb (list 'genlCx c 'CxUniverse) 'CxUniverse))
                     (doseq [c [CxA CxB]] (v/assert kb (list 'genlCx CxD c) 'CxUniverse)))
          content  (fn [kb h] (let [s (v/sentex kb h)] [(:sentence s) (:context s)]))
          observe  (fn [kb]
                     (let [bs (reads/as-stored-opposed-bodies (:index kb))]
                       {:candidates (into #{} (comp (mapcat #(reads/as-stored-opposed-members-global (:index kb) %))
                                                    (map #(content kb %)))
                                          bs)
                        :bodies     bs
                        :placed     (into #{} (map #(tu/handle-free kb [(:sentence %) (:context %)]))
                                          (v/sentexes-with-functor kb 'contradicts))}))
          single   (let [kb (tu/fresh)]
                     (lattice! kb)
                     (v/assert kb (list warm Sun) CxA)
                     (v/assert kb (list 'not (list warm Sun)) CxB)
                     (observe kb))
          bulk     (let [kb (tu/fresh)]
                     (lattice! kb)
                     (mem/with-bulk-writes (:backend (:index kb))
                       (v/bulk-assert-facts! kb [(list warm Sun)] CxA)
                       (v/bulk-assert-facts! kb [(list 'not (list warm Sun))] CxB))
                     (observe kb))]
      (testing "single writes keep the pair and place it, so the comparison is not vacuous"
        (is (= #{[(list warm Sun) CxA] [(list 'not (list warm Sun)) CxB]} (:candidates single)))
        (is (seq (:placed single))))
      (is (= single bulk))))
  (tu/clear-kb! (tu/test-kb)))

;; ---- a cover refuted through a separation's denial ------------------------

(deftest a-cover-a-separation-denies-every-part-of-is-one-nogood-in-every-order
  ;; https://github.com/vaelii/vaelii/issues/183: `(covering ww aa bb)` with `(ww Ex)`, and
  ;; each part denied by a membership in a type separated from it.  The settle places the
  ;; cover nogood over the three memberships, so `contradictions` lists the nogood
  ;; behind `argue`'s `:contradiction` on a part, in all 720 orders, and each write is
  ;; needed for it.
  (tu/with-terms [ww aa bb ss tt Ex]
    (let [observe (fn [kb]
                    {:clashes (into #{} (map (fn [r] [(:kind r) (set (map :sentence (:sides r)))]))
                                    (v/contradictions kb))
                     :aa      (:verdict (v/argue kb (list aa Ex) 'CxUniverse))})
          outcome (one-outcome-necessarily!
                   "cover refuted through separations"
                   (mapv assert-op [(list 'covering ww aa bb) (list 'disjoint ss aa)
                                    (list 'disjoint tt bb) (list ww Ex) (list ss Ex)
                                    (list tt Ex)])
                   observe)]
      (is (= {:clashes #{[:cover #{(list ww Ex) (list ss Ex) (list tt Ex)}]}
              :aa      :contradiction}
             outcome))))
  (tu/clear-kb! (tu/test-kb)))

(deftest a-separation-s-denial-re-checks-a-negated-condition-in-every-order
  ;; https://github.com/vaelii/vaelii/issues/183: `(qc Xy)` with `(disjoint qc qb)` answers
  ;; `(not (qb Xy))`, so a rule blocked by that denial, through an `unknown` antecedent or
  ;; an `exceptWhen`, holds no firing for `Xy` whichever write comes last: the membership,
  ;; the separation or the rule.
  (doseq [[label rule] [["unknown" '(set/forwardRule
                                     (implies (and (qa ?x) (unknown (not (qb ?x)))) (flagged ?x)))]
                        ["exceptWhen" '(exceptWhen (not (qb ?x))
                                                   (set/forwardRule (implies (qa ?x) (flagged ?x))))]]]
    (testing label
      (tu/with-terms [qa qb qc flagged Xy]
        (let [rule    (walk/postwalk-replace {'qa qa 'qb qb 'flagged flagged} rule)
              observe (fn [kb] {:flagged (v/ask? kb (list flagged Xy) 'CxUniverse)})]
          (is (= {:flagged false}
                 (one-outcome! (str label ": a separation's denial blocks the firing")
                               (mapv assert-op [rule (list 'disjoint qc qb) (list qa Xy)
                                                (list qc Xy)])
                               observe)))
          (is (= {:flagged true}
                 (one-outcome! (str label ": no membership denies, so the rule fires")
                               (mapv assert-op [rule (list 'disjoint qc qb) (list qa Xy)])
                               observe)))))))
  (tu/clear-kb! (tu/test-kb)))

(defn- retractions-read-as-never-stated
  "Each premise of `stated`, a map of a key to a fn that asserts it and returns its handle,
  retracted at any point of `cap` of the orderings, reads by `read` as the KB that never
  stated it."
  [stated read cap]
  (doseq [k (keys stated)]
    (let [h         (atom nil)
          others    (vals (dissoc stated k))
          without   (one-outcome-under! (str "without " k) (mapv vector others) read cap)
          retracted (one-outcome-under! (str k " retracted")
                                        (conj (mapv vector others)
                                              [#(reset! h ((stated k) %)) #(v/retract! % @h)])
                                        read cap)]
      (is (= without retracted) (str k " retracted, against a KB without it")))))

(defn- stored-naming
  "Every stored sentex naming one of `terms`, as `[context sentence premise?]`."
  [kb terms]
  (let [tms (reasoning/tms kb)]
    (into #{} (comp (mapcat #(v/find-sentexes kb %))
                    (map (fn [sx] [(:context sx) (v/sentence-of sx) (jtms/premise? tms (:id sx))])))
          terms)))

(defn- assert-in-universe [s] #(v/assert % s 'CxUniverse))

(deftest a-retracted-result-declaration-reads-as-never-declared
  (let [K      (nat/constant-for nat-read/nat-namespace '(RjFn RjX))
        stated {:mark   (assert-in-universe '(reifiable_function RjFn))
                :result (assert-in-universe '(result RjFn rjgadget))
                :use1   (assert-in-universe '(rjpRel RjA (RjFn RjX)))
                :use2   (assert-in-universe '(rjqRel RjB (RjFn RjX)))}
        read   (fn [kb] {:rows  (stored-naming kb [K 'rjgadget])
                         :asked (mapv #(v/ask? kb % 'CxUniverse) [(list 'rjgadget K) '(rjgadget (RjFn RjX))])})]
    (retractions-read-as-never-stated stated read ordering-sample))
  (tu/clear-kb! (tu/test-kb)))

(deftest unmentioned-reads-the-stored-vocabulary-in-any-arrival-order
  "`:unmentioned` answers from the stored vocabulary, so the contexts it names do not
  depend on which fact arrived first.  The list is sorted by name, and the scan bound is
  the posting count, so the answer at the boundary is one value whichever position the
  visible posting arrived in.  At exactly the bound every order scans every posting and
  finds the visible one; one past it every order answers `:unscanned`, even where the
  visible posting arrived first."
  (tu/with-terms [linkOf Ann Bob CxLeft CxRight CxReader]
    (let [goal    (list linkOf Ann Bob)
          edges   [(list 'genlCx CxLeft 'CxUniverse)
                   (list 'genlCx CxRight 'CxUniverse)
                   (list 'genlCx CxReader 'CxUniverse)]
          build   (fn []
                    (let [kb (tu/fresh)]
                      (doseq [e edges] (v/assert kb e 'CxUniverse))
                      kb))
          observe (fn [kb] (quality/unmentioned kb goal CxReader))]
      (testing "two facts in two sibling contexts name both, sorted by name"
        (let [outcome (one-outcome-under!
                       "unmentioned contexts"
                       [[#(v/assert % (list linkOf Ann Bob) CxLeft)]
                        [#(v/assert % (list linkOf Bob Ann) CxRight)]]
                       observe nil build)]
          (is (= [{:predicate linkOf :stored-in [CxLeft CxRight]}] outcome))))
      (testing "retracting one leaves the other's context, as a KB built without it reads"
        (let [outcome (one-outcome-under!
                       "unmentioned after a retraction"
                       [[#(v/assert % (list linkOf Ann Bob) CxLeft)]
                        [#(v/assert % (list linkOf Bob Ann) CxRight)
                         #(v/retract! % (v/handle-of % (list linkOf Bob Ann) CxRight))]]
                       observe nil build)]
          (is (= [{:predicate linkOf :stored-in [CxLeft]}] outcome))
          (let [kb (build)]
            (v/assert kb (list linkOf Ann Bob) CxLeft)
            (is (= outcome (observe kb)) "the KB that never held the retracted fact agrees"))))
      (testing "the bound is the posting count, so the boundary answers one way"
        (let [seen  (tu/fresh-term :individual "Seen")
              chunk (fn [xs]
                      (fn [kb]
                        (v/assert-many kb (mapv (fn [f] (list linkOf f Ann)) xs) CxLeft)))
              see   (fn [kb] (v/assert kb (list linkOf seen Ann) CxReader))
              halves (fn [n]
                       (let [xs (mapv (fn [i] (tu/fresh-term :individual (symbol (str "Filler" i))))
                                      (range n))
                             h  (quot n 2)]
                         [[(chunk (subvec xs 0 h))] [(chunk (subvec xs h))]]))]
          (testing "exactly the bound: the visible fact is found in every order"
            (let [outcome (one-outcome-under!
                           "unmentioned at the bound"
                           (conj (halves (dec quality/unmentioned-scan-limit)) [see])
                           observe nil build)]
              (is (= [] outcome))))
          (testing "one past the bound: every order answers :unscanned"
            (let [outcome (one-outcome-under!
                           "unmentioned past the bound"
                           (conj (halves quality/unmentioned-scan-limit) [see])
                           observe nil build)]
              (is (= [{:predicate linkOf :stored-in :unscanned}] outcome)))))))))
