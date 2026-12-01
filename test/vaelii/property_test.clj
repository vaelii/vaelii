;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.property-test
  "test.check properties for order independence: the same knowledge in any order yields
  the same beliefs (docs/nmtms.md).

  A scenario is a random sub-multiset of a fixed pool of chains and two random linear
  extensions of it (`gen-linearization`).  A chain keeps its own order, so a `retract!`
  runs after the assertion whose handle it names, and chains interleave freely.  Every
  chain runs without throwing in every linear extension, so a failing property is an order
  dependence and not a bad input.  A `genl` edge drawn after the rule and the fact it
  connects re-fires the rule over the stored fact (`special/subsumption-seeds`).

  Each step also checks the touched-set contract: a belief that moved lies inside
  `jtms/touched` (docs/defenses.md).  The region half of that containment is
  `jtms_dense_oracle_test`'s.

  The `:default` run fixes the seed and draws 40 scenarios, so a red reproduces on any
  machine; the `^:slow` run takes its seed from the clock and draws 300."
  (:require [clojure.set :as set]
            [clojure.test :refer [use-fixtures]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [vaelii.core :as v]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

;; Flush the scratch space after this namespace's generated runs, so the KB content
;; the last generated ordering left behind does not leak into a later namespace.
(use-fixtures :once (fn [f] (f) (tu/clear-kb! (tu/test-kb))))

(defn- default-rule [antes conseq]
  (list 'set/defaultRule (list 'implies (cons 'and antes) conseq)))

;; Each entry is a **chain**: [label op] pairs that must run in the order written, `op`
;; applying one operation to a KB.  Most chains are one op long and constrain nothing.
;; Labelled so a shrunk counterexample prints the operations, not opaque closures.
(def ^:private chain-pool
  [[[:default-birds-fly
     #(v/assert % (default-rule '[(bird ?x)] '(flies ?x)) 'CxUniverse)]]
   [[:penguins-dont-fly
     #(v/assert-rule % '[(penguin ?x)] '(not (flies ?x)) 'CxUniverse)]]
   [[:tweety-is-a-penguin
     #(v/assert % '(penguin Tweety) 'CxUniverse {:strength :monotonic})]]
   [[:tweety-is-a-bird
     #(v/assert % '(bird Tweety) 'CxUniverse)]]
   [[:robin-is-a-bird
     #(v/assert % '(bird Robin) 'CxUniverse)]]
   [[:flight-enables-travel
     #(v/assert-rule % '[(flies ?x)] '(can_travel ?x) 'CxUniverse)]]
   ;; The edge that makes the penguin a bird by inheritance rather than by assertion,
   ;; so `default-birds-fly` reaches Tweety through the type hierarchy and
   ;; `penguins-dont-fly` meets it there.  Drawn in any position, including after both
   ;; the rule and the fact it connects.
   [[:penguins-are-birds
     #(v/assert % '(genl penguin bird) 'CxUniverse)]]
   ;; ---- the chains that end where they began ----
   ;; A fact learned and forgotten.  While it stands it feeds the default and whatever
   ;; the default feeds, so the retraction has a cascade to sweep; afterwards the KB
   ;; must give the impression that Sparrow was never mentioned, wherever the other operations
   ;; landed between the two halves.
   [[:sparrow-is-a-bird
     #(v/assert % '(bird Sparrow) 'CxUniverse)]
    [:forget-the-sparrow
     #(v/retract! % (v/handle-of % '(bird Sparrow) 'CxUniverse))]]
   ;; A doubt raised and withdrawn.  This one defeats rather than adds: while it stands
   ;; Robin's flight is OUT, and lifting it has to bring the conclusion back — by
   ;; relabelling if the conclusion is still stored, by re-deriving if the operations
   ;; that landed in between mean it never was.
   [[:doubt-robins-flight
     #(v/assert % '(not (flies Robin)) 'CxUniverse {:strength :monotonic})]
    [:withdraw-the-doubt
     #(v/retract! % (v/handle-of % '(not (flies Robin)) 'CxUniverse))]]])

(defn- believed? [kb sentence]
  (boolean (seq (v/sentexes-matching kb sentence 'CxUniverse))))

(defn- observe
  "A whole-KB reading, compared as one value across orderings.  Beliefs plus the
  defeat-class of each flight literal plus the dilemma/conflict counts — the same
  breadth `order_independence_test` settled on, so an order-dependent defeat, a
  double-counted contradiction, or a flipped class all surface as a diff."
  [kb]
  (let [tw (v/handle-of kb '(flies Tweety) 'CxUniverse)
        rb (v/handle-of kb '(flies Robin) 'CxUniverse)]
    {:tweety-flies       (believed? kb '(flies Tweety))
     :tweety-grounded    (believed? kb '(not (flies Tweety)))
     :tweety-travels     (believed? kb '(can_travel Tweety))
     :robin-flies        (believed? kb '(flies Robin))
     :robin-travels      (believed? kb '(can_travel Robin))
     :sparrow-flies      (believed? kb '(flies Sparrow))
     :sparrow-travels    (believed? kb '(can_travel Sparrow))
     :tweety-isa-bird    (v/isa? kb 'Tweety 'bird 'CxUniverse)
     :flies-classes      [(v/defeat-class kb tw) (v/defeat-class kb rb)]
     :contradictions     (count (v/contradictions kb))
     :conflicts          (count (v/conflicts kb))
     ;; The two content sets read what a removal left behind without naming a sentence.
     ;; They hold sentences, not handles or records: the stored set depends on order (a
     ;; conclusion drawn and then defeated stays stored OUT), and the believed set does not.
     :believed-set       (into #{} (comp (filter #(v/believed? kb %))
                                         (map #(v/sentence-of (v/sentex kb %))))
                               (tu/sentex-ids kb))
     :premise-set        (into #{} (map #(v/sentence-of (v/sentex kb %)))
                               (tu/premise-ids kb))}))

(defn- believed-handles
  "The believed datums of the KB's network — what a step's flips are read off.  The TMS
  rather than a query, because the claim is about labels and a retrieval would filter them
  again by context."
  [kb]
  (set (jtms/in-datums (reasoning/tms kb))))

(defn- run-ops
  "Apply `ops` (op fns) to a freshly cleared KB and return both readings the property
  compares: `observe`'s whole-KB answer, and every step whose belief moved outside the
  touched set its settles published.

  The touched set is only visible from outside a settle by taking it as it is **cleared** —
  `settle-finish` reads it and then calls `jtms/reset-touched!`, so by the time `assert`
  returns there is nothing left to read.  One step may settle more than once (a retraction
  inside a batch, a re-derivation), so every touched set the step published is unioned: the
  claim is about the step, and each settle publishes its own part of it."
  [ops]
  (let [kb      (tu/fresh)
        orig    jtms/reset-touched!
        escaped (atom [])]
    (doseq [[i op] (map-indexed vector ops)]
      (let [before (believed-handles kb)
            touched (atom #{})]
        (with-redefs [jtms/reset-touched!
                      (fn [tms] (swap! touched into (jtms/touched tms)) (orig tms))]
          (op kb))
        (let [after   (believed-handles kb)
              flipped (set/union (set/difference before after) (set/difference after before))
              missed  (set/difference flipped @touched)]
          (when (seq missed)
            (swap! escaped conj {:step i :handles missed})))))
    {:reading (observe kb) :outside-the-touched-set @escaped}))

(defn- gen-linearization
  "A generator of one random linear extension of `chains`: at each step pick a chain that
  still has operations left and take its head, so every chain keeps its own order while
  the chains interleave freely.  The generative counterpart of `order_independence_test`'s
  exhaustive `interleavings`, and the reason a chain in the pool may contain a
  `retract!` — a permutation generator would put the retraction before its own assert.

  Written out rather than taken from a test.check `shuffle` combinator, for the reason
  the permutation generator it replaces was: this stays fixed across versions of the
  library."
  [chains]
  (let [chains (into [] (remove empty?) chains)]
    (if (empty? chains)
      (gen/return [])
      (gen/let [i    (gen/choose 0 (dec (count chains)))
                tail (gen-linearization (update chains i rest))]
        (into [(first (nth chains i))] tail)))))

(def ^:private gen-scenario
  "A non-empty sub-multiset of the chain pool and two independent orderings of it.

  Two generated orderings rather than the chains as written against one reordering: with
  chains the written order is just one linear extension among many and has no claim to be
  the reference, and drawing both makes the property symmetric in what it compares."
  (gen/let [picks (gen/not-empty (gen/vector (gen/elements chain-pool) 1 (count chain-pool)))
            a     (gen-linearization picks)
            b     (gen-linearization picks)]
    {:picks picks :a a :b b}))

(defn- orderings-agree-and-stay-in-the-touched-set
  "The property both runs below check: two orderings of one scenario read the same, and
  neither moved a belief the settle's touched set did not name.  A shrunk counterexample prints
  the chain **labels**, so a failure names the operations rather than a closure."
  [a b]
  (let [ra (run-ops (map second a))
        rb (run-ops (map second b))]
    (and (empty? (:outside-the-touched-set ra))
         (empty? (:outside-the-touched-set rb))
         (= (:reading ra) (:reading rb)))))

(defspec order-independence-holds-over-a-seeded-sweep
  {:num-tests 40 :seed 20260824}
  (prop/for-all [{:keys [a b]} gen-scenario]
                (orderings-agree-and-stay-in-the-touched-set a b)))

(defspec ^:slow order-independence-holds-over-generated-scenarios 300
  (prop/for-all [{:keys [a b]} gen-scenario]
                (orderings-agree-and-stay-in-the-touched-set a b)))
