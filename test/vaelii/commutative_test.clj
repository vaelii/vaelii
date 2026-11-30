;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.commutative-test
  "The three commutativity marks — `commutative`, `commutativeInArgs` and
  `commutativeInArgAndRest` — which say that named arguments of a relation may be
  permuted without changing the proposition.

  `symmetric` is the case that already existed: a binary predicate whose two arguments
  interchange, sorted into canonical order so the two spellings of a ground fact are one
  sentex.  These state the same licence at any arity, over a tail from a position or over
  a named set of positions, and reduce to one runtime group descriptor the canonicalizer
  reads (`sentex/commuting-components`).

  **Canonicalization is the feature.**  Every row below that asks about a query, a rule,
  a retraction or a recovery is asking the same question one step downstream: did the
  permitted permutations resolve to *one* stored sentex.  So the storage rows come first
  and the rest rest on them.

  Three places the engine can be wrong here, and a row for each:

  - **Unbounded arity conflated.**  A `:rest` group is closed by the literal's own arity,
    so `(covering W A B)` and `(covering W A B C)` are two claims and no permutation moves
    an argument between them.
  - **Multiplicity lost.**  Sorting a sequence is not deduping one: `(P W a b b)` keeps
    three tail arguments.
  - **One spelling leaning on the other.**  `commutative` and `commutativeInArgAndRest … 1`
    state one licence, and each installs it at its own arm rather than deriving the other.
    Each has to licence the permutation alone, withdraw it alone, and survive `recover`
    alone.  The CxUniverse bridges between the marks carry the directions that are not a
    backward cycle — two `set/inertRule`s for the equivalence, `set/forwardOnlyRule` for
    the arity bridge to `symmetric` — and a row below asserts each one."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

;; The KB is built per test because `restarted` opens a second KB over the same store
;; and writes through it, which a KB shared with later tests would not see.
(use-fixtures :each (tu/neutral-fresh #(doto (tu/empty-kb) (tu/load-core!))))

(def ^:private U 'CxUniverse)

(defn- stored
  "The sentence each believed match of `pattern` is stored under, as a set — what the
  store actually holds, rather than what the goal asked for."
  [kb pattern]
  (into #{} (map :sentence) (v/sentexes-matching kb pattern U)))

(defn- handles
  "The handles believed to match `pattern` in CxUniverse, as a set."
  [kb pattern]
  (into #{} (map :id) (v/sentexes-matching kb pattern U)))

;; ---- the pure reduction: declarations to components ----------------------
;;
;; No KB, so a failure here is the descriptor algebra and not the plumbing above it.

(tu/deftest-kb components-close-a-tail-at-the-literals-own-arity
  (is (= [[2 3 4]] (sx/commuting-components #{[:rest 2]} 4)))
  (is (= [[2 3]]   (sx/commuting-components #{[:rest 2]} 3)))
  (testing "a tail reaching one position licences nothing, so no component forms"
    (is (nil? (sx/commuting-components #{[:rest 2]} 2)))
    (is (nil? (sx/commuting-components #{[:rest 3]} 2))))
  (testing "a unary relation marked commutative is identity-only, without a special case"
    (is (nil? (sx/commuting-components #{[:rest 1]} 1)))))

(tu/deftest-kb overlapping-groups-merge-into-one-component
  ;; 1 and 2 interchange, 2 and 3 interchange, so 1 and 3 interchange through 2.  Applying
  ;; the two in sequence would make the stored form depend on which ran first, which is an
  ;; order dependence in the storage key.
  (is (= [[1 2 3]] (sx/commuting-components #{[:args [1 2]] [:args [2 3]]} 3)))
  (testing "disjoint groups stay two components"
    (is (= [[1 2] [3 4]] (sx/commuting-components #{[:args [1 2]] [:args [3 4]]} 4)))))

(tu/deftest-kb the-arrangement-fan-is-pruned-to-what-a-stored-fact-can-hold
  ;; Storage sorts the ground arguments inside a component, so an arrangement holding
  ;; them out of order matches nothing and is not probed.  With `v` variables among `g`
  ;; positions that is `g!/(g-v)!` probes rather than `g!`.
  (let [tail2 (fn [_ _] #{[:rest 2]})
        all   (fn [_ _] #{[:rest 1]})]
    (is (= 1 (count (sx/commuting-arrangements '(covering W A B C) tail2)))
        "a ground tail probes once, however long it is")
    (is (= 3 (count (sx/commuting-arrangements '(covering W A ?x C) tail2)))
        "one variable among three positions: 3!/2! = 3")
    (is (= 6 (count (sx/commuting-arrangements '(covering W ?a ?b C) tail2)))
        "two variables among three: 3!/1! = 6")
    (testing "a repeated variable writes one literal, so it is one probe"
      (is (= 1 (count (sx/commuting-arrangements '(sib ?a ?a) all)))))
    (testing "an unmarked predicate contributes no fan at all"
      (is (= ['(foo a b)] (sx/commuting-arrangements '(foo a b) (constantly nil)))))))

;; ---- storage: every permitted permutation is one sentex -----------------

(tu/deftest-kb every-permutation-of-a-marked-ternary-is-one-handle
  (tu/with-terms [mixes A B C]
    (v/assert kb (list 'commutative mixes) U)
    (let [hs (into #{} (for [args [[A B C] [A C B] [B A C] [B C A] [C A B] [C B A]]]
                         (v/assert kb (apply list mixes args) U)))]
      (is (= 1 (count hs))
          "all six ground permutations canonicalize to one sentex and one handle")
      (is (= 1 (count (handles kb (list mixes '?x '?y '?z))))
          "and the store holds one row, not six"))))

(tu/deftest-kb an-unnamed-position-stays-where-it-was-written
  (tu/with-terms [spans A B D E]
    ;; only the first two positions interchange; the third is fixed
    (v/assert kb (list 'commutativeInArgs spans 1 2) U)
    (let [h1 (v/assert kb (list spans A B D) U)
          h2 (v/assert kb (list spans B A D) U)
          h3 (v/assert kb (list spans A D B) U)]
      (is (= h1 h2) "the two named positions interchange")
      (is (not= h1 h3) "moving an argument out of the component is a different claim")
      (is (= 2 (count (handles kb (list spans '?x '?y '?z))))
          "so the store holds two rows")
      (is (not= h1 (v/assert kb (list spans A B E) U))
          "and the fixed position still distinguishes claims"))))

(tu/deftest-kb a-tail-commutes-and-the-whole-stays-in-position-one
  (tu/with-terms [covering W A B C]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (let [h (v/assert kb (list covering W A B C) U)]
      (is (= h (v/assert kb (list covering W C B A) U)) "the parts commute")
      (is (= h (v/assert kb (list covering W B A C) U)) "in any order")
      (is (not= h (v/assert kb (list covering A W B C) U))
          "moving the whole out of position 1 is a different claim"))))

(tu/deftest-kb two-runtime-arities-stay-two-claims
  ;; The sharp edge of unbounded arity: the component is closed by the *literal's* arity,
  ;; so a permutation can never move an argument between one arity's claim and another's.
  (tu/with-terms [covering W A B C]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (let [three (v/assert kb (list covering W A B) U)
          four  (v/assert kb (list covering W A B C) U)]
      (is (not= three four) "three arguments and four are two propositions")
      (is (= three (v/assert kb (list covering W B A) U)))
      (is (= four  (v/assert kb (list covering W C A B) U)))
      (is (= 2 (count (into (handles kb (list covering '?w '?a '?b))
                            (handles kb (list covering '?w '?a '?b '?c)))))))))

(tu/deftest-kb repeated-arguments-keep-their-multiplicity
  (tu/with-terms [covering W A B]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (let [h (v/assert kb (list covering W A B B) U)]
      (is (= (list covering W A B B) (:sentence (v/sentex kb h)))
          "commutativity changes order, never content or arity — the repeat is still there")
      (is (= h (v/assert kb (list covering W B A B) U)) "and the repeat permutes like any other")
      (is (not= h (v/assert kb (list covering W A B) U))
          "dropping the repeat is a different claim"))))

;; ---- lookup: a goal in any order finds the one row ----------------------

(tu/deftest-kb a-goal-naming-the-parts-in-any-order-finds-the-stored-row
  (tu/with-terms [covering W A B C]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (v/assert kb (list covering W A B C) U)
    (doseq [args [[W A B C] [W C B A] [W B C A]]]
      (is (v/ask? kb (apply list covering args) U)
          (str "ground goal " args " answers off the one stored row")))
    (is (not (v/ask? kb (list covering A W B C) U))
        "but a goal moving the whole out of position 1 does not")
    (testing "and a partly-bound goal binds the variable at every tail position"
      (is (= #{A B C} (into #{} (map '?x) (v/ask kb (list covering W '?x '?y '?z) U)))
          "?x reaches each of the three parts across the arrangements"))))

(tu/deftest-kb a-rule-antecedent-matches-a-permuted-fact-in-either-arrival-order
  ;; The arrival order is the whole point, and each half reaches the fact by a different
  ;; route.  **Fact first**: the rule's initial scan runs the matcher, which fans the
  ;; arrangements.  **Rule first**: the fact arrives as a datum and forward chaining runs
  ;; `res/match1`, a plain unify against the antecedent as written — so without
  ;; `trigger-bindings`' own fan the same two ingredients derive a conclusion or not
  ;; depending on which was written second, which is `symmetric-mirror`'s argument at a
  ;; longer arity.
  (testing "the fact is stored before the rule"
    (tu/with-terms [covering W A B C flagged]
      (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
      (v/assert kb (list covering W A B C) U)
      ;; the antecedent names the parts in an order the stored row does not hold them in
      (v/assert-rule kb [(list covering '?w C A B)] (list flagged '?w)
                     U {:direction :forward})
      (is (v/ask? kb (list flagged W) U)
          "the rule's scan reaches the one stored row through a permitted permutation")))
  (testing "the rule is stored before the fact"
    (tu/with-terms [covering W A B C flagged]
      (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
      (v/assert-rule kb [(list covering '?w C A B)] (list flagged '?w)
                     U {:direction :forward})
      (v/assert kb (list covering W A B C) U)
      (is (v/ask? kb (list flagged W) U)
          "and the trigger reaches it the same way, so belief does not read the order"))))

(tu/deftest-kb two-rules-differing-only-by-a-permutation-are-one-rule
  ;; A rule's antecedent literal canonicalizes exactly as a fact does when it is ground,
  ;; so the two spellings of a permitted permutation are one rule and one handle.  A
  ;; literal holding a variable is a **pattern** and is never reordered — `symmetric`'s
  ;; rule and this one's — so two rules differing by a permutation of a *pattern* stay
  ;; two, which is the normal canonical-variable behaviour and not a gap here.
  (tu/with-terms [covering W A B C flagged]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (is (= (v/assert-rule kb [(list covering W A B C)] (list flagged W) U {:direction :forward})
           (v/assert-rule kb [(list covering W C A B)] (list flagged W) U {:direction :forward}))
        "two ground antecedents differing by a permitted permutation are one rule")))

;; ---- the retroactive half: a declaration reaching stored facts ----------

(tu/deftest-kb a-late-declaration-folds-the-facts-already-stored
  ;; The same claim `symmetrize-existing` makes for `symmetric`, and for the blunter
  ;; reason: the entry point sorts, so a declaration arriving second would otherwise leave
  ;; the store holding spellings no later assertion produces — and two rows for one
  ;; proposition where both spellings were written, each retractable without the other.
  (tu/with-terms [covering W A B C]
    (let [h1 (v/assert kb (list covering W A B C) U)
          h2 (v/assert kb (list covering W C B A) U)]
      (is (not= h1 h2) "before the declaration the two orders are two rows")
      (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
      (is (= 1 (count (handles kb (list covering '?w '?a '?b '?c))))
          "the declaration reaches back, and one proposition is one row")
      (is (= #{(list covering W A B C)} (stored kb (list covering '?w '?a '?b '?c)))
          "spelled the way every later assertion spells it"))))

(tu/deftest-kb a-late-mark-reaches-a-rule-over-facts-already-stored
  ;; A mark moves which tuples an antecedent reaches over facts already stored.  A fact
  ;; out of canonical order is re-spelled and reaches the rules as new content; a fact
  ;; already in canonical order is not, and only the mark's own re-join reaches it
  ;; (`chain/permuting-rejoin-rules`).  Both spellings of the fact against both rule
  ;; targets, so one combination is a canonical fact the rule reads only permuted.
  (doseq [[mark ternary?] [['commutative false] ['commutativeInArgs true]]
          [x y]           [[0 1] [1 0]]
          target          [0 1]]
    (let [results
          (vec (for [order (tu/orders [:rule :fact :mark])]
                 (tu/with-terms [rel A B C flagged]
                   (let [ab    [A B]
                         tail  (when ternary? [C])
                         other (nth ab (- 1 target))]
                     (doseq [step order]
                       (case step
                         :rule (v/assert-rule kb [(apply list rel '?v (nth ab target) tail)]
                                              (list flagged '?v) U {:direction :forward})
                         :fact (v/assert kb (apply list rel (nth ab x) (nth ab y) tail) U)
                         :mark (v/assert kb (if ternary? (list mark rel 1 2) (list mark rel)) U)))
                     [order (v/ask? kb (list flagged other) U)]))))]
      (is (every? second results)
          (str mark " fact " [x y] " target " target ": "
               (pr-str (mapv first (remove second results))))))))

(tu/deftest-kb the-mark-reads-the-exact-functor-and-not-the-subtype
  ;; `kb-sentex` reads the mark off the literal's own functor, so a `genl` edge below a
  ;; commutative predicate does not make the sub-predicate commutative — a row re-spelled
  ;; at the subtype would be one the entry point stores the other way round on the very
  ;; next write.  The same line `constraint_descension_test` holds for `symmetric`.
  (tu/with-terms [covering namedCovering W A B]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (v/assert kb (list 'genl namedCovering covering) U)
    (is (not= (v/assert kb (list namedCovering W A B) U)
              (v/assert kb (list namedCovering W B A) U))
        "the sub-predicate permutes nothing of its own")))

;; ---- the bridges ---------------------------------------------------------

(tu/deftest-kb a-symmetric-predicate-is-commutative-and-a-commutative-binary-is-symmetric
  ;; Forced to the entailing reading: `(arg arity 1 fixed_arity)` refuses `(arity P n)` for
  ;; a P nothing else classifies under the constraint-only reading.
  (tu/with-entailing
    (tu/with-terms [sibOf comm2]
      (v/assert kb (list 'symmetric sibOf) U)
      (is (v/ask? kb (list 'commutative sibOf) U)
          "(genl symmetric commutative) classifies every symmetric predicate")
      (v/assert kb (list 'predicate comm2) U)
      (v/assert kb (list 'commutative comm2) U)
      (v/assert kb (list 'arity comm2 2) U)
      (is (v/ask? kb (list 'symmetric comm2) U)
          "and the bridge rule reads the arity back the other way"))
    (testing "a commutative binary function is not symmetric, which classifies predicates only"
      (tu/with-terms [commFn2]
        (v/assert kb (list 'function commFn2) U)
        (v/assert kb (list 'commutative commFn2) U)
        (v/assert kb (list 'arity commFn2 2) U)
        (is (nil? (v/handle-of kb (list 'symmetric commFn2) U))
            "the bridge concludes no symmetric for the clash with function to defeat")
        (is (v/ask? kb (list 'function commFn2) U))))
    (testing "commutative at another arity implies neither symmetric nor arity 2"
      (tu/with-terms [comm3]
        (v/assert kb (list 'commutative comm3) U)
        (v/assert kb (list 'arity comm3 3) U)
        (is (not (v/ask? kb (list 'symmetric comm3) U)))
        (is (not (v/ask? kb (list 'arity comm3 2) U)))))))

(tu/deftest-kb either-spelling-licences-the-permutation-on-its-own
  ;; The two spellings state one licence and neither derives the other: each arm installs
  ;; the group `[:rest 1]` itself.  So the canonicalizer has to fold a permutation under
  ;; whichever spelling was written, with the other never asserted and never believed.
  (tu/with-terms [mixes tails A B C]
    (v/assert kb (list 'commutative mixes) U)
    (is (= (v/assert kb (list mixes A B C) U)
           (v/assert kb (list mixes C B A) U))
        "the sugar alone folds every permutation onto one handle")
    (v/assert kb (list 'commutativeInArgAndRest tails 1) U)
    (is (= (v/assert kb (list tails A B C) U)
           (v/assert kb (list tails C B A) U))
        "and the tail-at-1 spelling alone folds the same permutations")
    (testing "neither spelling is derived from the other"
      (is (not (v/ask? kb (list 'commutativeInArgAndRest mixes 1) U))
          "the equivalence is inert, so the sugar concludes no tail-at-1")
      (is (not (v/ask? kb (list 'commutative tails) U))
          "and a tail-at-1 concludes no sugar"))))

(tu/deftest-kb no-bridge-between-the-marks-is-walkable-backward
  ;; Four CxUniverse rules bridge these marks, and each concludes something another of them
  ;; needs.  `set/forwardRule` adds forward chaining *without* taking the backward use
  ;; away (its engines are `#{:forward :backward}`), so written that way all four answer
  ;; goals — and `provers/candidate-rules` carries no ancestor-goal guard to stop the
  ;; descent.  `(genl commutative relation)` puts `(commutative ?p)` under every open
  ;; `(relation ?x)` query, so the cost reached every caller of the inference engine:
  ;; `vaelii.arity-vocabulary-test` never finished under `VAELII_QUERY_ENGINE=inference`.
  ;;
  ;; The two directions of the equivalence are **inert** — each mark installs its group
  ;; at its own arm, so neither has to derive the other.  The arity bridge is
  ;; **forward-only** — it does derive, and only its backward direction is the cycle.
  ;; Either one written as `set/forwardRule` returns the stall, which is what this asserts.
  (doseq [[rule want]
          [['(implies (and (commutative ?p)) (commutativeInArgAndRest ?p 1))      #{}]
           ['(implies (and (commutativeInArgAndRest ?p 1) (arity ?p ?n) (greaterThan ?n 1))
                      (commutative ?p))                                           #{}]
           ['(implies (and (commutativeInArgAndRest ?p 1) (arityMin ?p ?n) (greaterThan ?n 1))
                      (commutative ?p))                                           #{}]
           ['(implies (and (commutative ?p) (predicate ?p) (arity ?p 2)) (symmetric ?p)) #{:forward}]]]
    (let [h (v/handle-of kb rule 'CxUniverse)]
      (is (some? h) (str "the bridge is still written down: " (pr-str rule)))
      (is (= want (:engines (v/sentex kb h)))
          (str "a backward-walkable bridge here is the cycle: " (pr-str rule))))))

(tu/deftest-kb retracting-the-sugar-withdraws-its-licence
  ;; The mark installs the group, so withdrawing the mark has to uninstall it: a
  ;; permutation written afterwards is a claim of its own.
  (tu/with-terms [mixes A B C]
    (let [h (v/assert kb (list 'commutative mixes) U)]
      (is (= (v/assert kb (list mixes A B C) U)
             (v/assert kb (list mixes C B A) U))
          "the licence holds while the mark is believed")
      (v/retract! kb h)
      (is (not (v/ask? kb (list 'commutative mixes) U))
          "the mark goes")
      (is (not= (v/assert kb (list mixes A C B) U)
                (v/assert kb (list mixes B C A) U))
          "and the licence goes with it"))))

;; ---- the refusals --------------------------------------------------------

(tu/deftest-kb a-malformed-declaration-is-refused-at-the-entry-point
  (tu/with-terms [p]
    (testing "positions are one-based positive integers"
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutativeInArgAndRest p 0) U))))
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutativeInArgAndRest p -1) U))))
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutativeInArgs p 1 0) U))))
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'distinctInArgAndRest p 0) U)))))
    (testing "a named set names at least two distinct positions, or it licences nothing"
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutativeInArgs p 1) U))))
      (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutativeInArgs p 1 1) U)))))))

(tu/deftest-kb a-function-spelled-fn-takes-each-commuting-mark-in-either-arrival-order
  ;; `…Fn` names a function by spelling, so the relation slot reads no declaration and the
  ;; arrival order of `binary_function` decides nothing.
  (let [groups #(tax/commuting-groups (reasoning/taxonomy kb) %)]
    (tu/with-terms [PairFn LateFn TailFn Ann]
      (v/assert kb (list 'binary_function PairFn) U)
      (v/assert kb (list 'commutative PairFn) U)
      (is (= #{[:rest 1]} (groups PairFn)))
      (v/assert kb (list 'commutative LateFn) U)
      (v/assert kb (list 'binary_function LateFn) U)
      (is (= #{[:rest 1]} (groups LateFn)))
      (v/assert kb (list 'commutativeInArgAndRest TailFn 2) U)
      (v/assert kb (list 'commutativeInArgs TailFn 1 2) U)
      (is (= #{[:rest 2] [:args [1 2]]} (groups TailFn)))
      (testing "an individual, a type slot and a predicate-only mark still refuse"
        (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'commutative Ann) U))))
        (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'genl PairFn 'thing) U))))
        (is (= :not-well-formed (tu/refusal-type #(v/assert kb (list 'symmetric PairFn) U))))))))

(tu/deftest-kb the-written-position-order-does-not-decide-the-entry
  ;; The three arms key on one descriptor however the author wrote the positions, or a
  ;; retraction would miss the entry its assertion installed.
  (tu/with-terms [spans A B D]
    (v/assert kb (list 'commutativeInArgs spans 2 1) U)
    (is (= (v/assert kb (list spans A B D) U)
           (v/assert kb (list spans B A D) U))
        "(commutativeInArgs P 2 1) installs what (commutativeInArgs P 1 2) installs")))

(tu/deftest-kb retracting-the-declaration-stops-the-licence
  (tu/with-terms [covering W A B]
    (let [d (v/assert kb (list 'commutativeInArgAndRest covering 2) U)]
      (is (= (v/assert kb (list covering W A B) U)
             (v/assert kb (list covering W B A) U)))
      (v/retract! kb d)
      (is (not (v/ask? kb (list 'commutativeInArgAndRest covering 2) U))
          "the declaration is gone")
      ;; the *spelling* the migration left is a spelling and not a claim, so the rows
      ;; already stored stay as they are — `commute-existing` says why the write is not
      ;; undone.  What stops is the licence over writes that follow.
      (tu/with-terms [D E]
        (is (not= (v/assert kb (list covering W D E) U)
                  (v/assert kb (list covering W E D) U))
            "and a later pair of orders is two claims again")))))

;; ---- symmetric does not move --------------------------------------------

(tu/deftest-kb symmetric-keeps-its-canonicalization-lookup-and-classification
  (tu/with-terms [sibOf Ann Bob]
    (v/assert kb (list 'symmetric sibOf) U)
    (let [h (v/assert kb (list sibOf Ann Bob) U)]
      (is (= h (v/assert kb (list sibOf Bob Ann) U)) "one sentex for the pair")
      (is (v/ask? kb (list sibOf Ann Bob) U))
      (is (v/ask? kb (list sibOf Bob Ann) U))
      (is (= 2 (count (v/ask kb (list sibOf '?a '?b) U)))
          "an all-variable pattern still binds the one stored fact both ways round"))))

;; ---- recovery -----------------------------------------------------------

(defn- restarted
  "A process restart: a second KB value over the same stores, whose in-memory taxonomy
  and JTMS start empty and are rebuilt from the records alone.  `tu/test-kb` opens with
  `:recover? false`, so the rebuild is this call's and nothing else's."
  []
  (doto (tu/test-kb) (v/recover)))

(tu/deftest-kb a-restart-reads-the-commuting-table-back-off-the-records
  ;; The `:commuting` table is in memory and nowhere stored, so the only durable trace is
  ;; the declaration sentexes and the `:rebuild` arm that replays them.  A restart that
  ;; lost the table would go on answering queries — the records are already spelled
  ;; canonically — and would start storing a second row for the next permutation written.
  (tu/with-terms [covering W A B C]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (v/assert kb (list 'commutativeInArgs covering 2 3) U)
    (let [live (v/assert kb (list covering W A B C) U)
          back (restarted)]
      (is (= 1 (count (handles back (list covering '?w '?a '?b '?c))))
          "the recovered store holds the one row the live KB holds")
      (is (v/ask? back (list covering W C A B) U)
          "and answers a permuted goal off it")
      (is (= live (v/assert back (list covering W B C A) U))
          "and a permutation written after the restart still resolves to that row"))))

(tu/deftest-kb a-restart-replays-the-sugars-group-too
  ;; `(commutative P)` installs `[:rest 1]` at its own arm, so its `:rebuild` arm has to
  ;; replay the group as well as the `:commutative` prop.  A rebuild that replayed only
  ;; the prop would answer queries — the records are already spelled canonically — and
  ;; start storing a second row for the next permutation written, which is the failure
  ;; `a-restart-reads-the-commuting-table-back-off-the-records` describes for the other
  ;; two spellings.
  (tu/with-terms [mixes A B C]
    (v/assert kb (list 'commutative mixes) U)
    (let [live (v/assert kb (list mixes A B C) U)
          back (restarted)]
      (is (v/ask? back (list 'commutative mixes) U)
          "the mark comes back")
      (is (= 1 (count (handles back (list mixes '?a '?b '?c))))
          "the recovered store holds the one row the live KB holds")
      (is (= live (v/assert back (list mixes C B A) U))
          "and a permutation written after the restart still resolves to that row"))))

(tu/deftest-kb a-restart-revives-no-withdrawn-licence
  ;; The mark's group is supported by the mark's own handle, so a retraction before the
  ;; restart has to stay retracted: a rebuild replays the stored declaration sentexes,
  ;; and a withdrawn one is not among them.
  (tu/with-terms [mixes A B C]
    (let [h (v/assert kb (list 'commutative mixes) U)]
      (v/retract! kb h)
      (let [back (restarted)]
        (is (not (v/ask? back (list 'commutative mixes) U))
            "the withdrawn mark stays withdrawn")
        ;; two rows for one proposition is the failure, so the probe has to write both
        ;; and then take them back — the fixture holds this namespace net-neutral.
        (let [one (v/assert back (list mixes A B C) U)
              two (v/assert back (list mixes C B A) U)]
          (is (not= one two)
              "and the licence it installed does not come back with the restart")
          (v/retract! back one)
          (v/retract! back two))))))

;; ---- bulk load ----------------------------------------------------------

(tu/deftest-kb a-bulk-load-dedups-a-permutation-the-caller-cannot-see
  ;; The bulk fast path skips the dedup probe, because a distinct corpus never hits an
  ;; existing sentex — except that a *permutation* of a stored row is not distinct, and
  ;; the caller cannot tell: separating `(covering W C A B)` from a stored `(covering W A
  ;; B C)` needs exactly the taxonomy read the fast path is avoiding.  So a commuting
  ;; functor keeps the probe, and the bulk result is what loading one-by-one gives.
  (tu/with-terms [covering W A B C]
    (v/assert kb (list 'commutativeInArgAndRest covering 2) U)
    (binding [v/*bulk-load?* true]
      (v/assert-many kb [(list covering W A B C)
                         (list covering W C A B)
                         (list covering W B C A)]
                     U))
    (is (= 1 (count (handles kb (list covering '?w '?a '?b '?c))))
        "three permutations bulk-loaded are one row")))

;; ---- Quote opacity and nested commutative canonicalization --------------
;;
;; A quoted term is opaque, so no inference or canonicalization reaches inside one: a
;; commutative licence for something quoted has to be stated outside the quote, on a
;; function term holding the quoted parts.  That is how an acknowledgedFinding
;; :rule-clash subject names a pair of rules, `(RulePairFn (Quote r1) (Quote r2))` with
;; RulePairFn commutative (core.txt, docs/integrity.md).
;;
;; One table, read by two tests.  Each row is one commutative application, in both
;; orders, held as an argument of a fact.  Unquoted, the mark licenses folding the two
;; facts onto one stored sentex; quoted, the two orders are two spellings and stay two
;; assertions.

(defn- handle-count
  "How many distinct handles asserting each of `forms` into `kb` gives."
  [kb forms]
  (count (into #{} (map #(v/assert kb % U)) forms)))

(defn- or-row
  "`(p (or (q A) (r A)))` and `(p (or (r A) (q A)))`, with `(commutative or)`."
  [kb]
  (tu/with-terms [p q r A]
    (v/assert kb (list 'commutative 'or) U)
    {:pair  [(list 'or (list q A) (list r A)) (list 'or (list r A) (list q A))]
     :embed #(list p %)}))

(defn- and-row
  "`(p (and (q A) (r A)))` and `(p (and (r A) (q A)))`, with `(commutative and)`."
  [kb]
  (tu/with-terms [p q r A]
    (v/assert kb (list 'commutative 'and) U)
    {:pair  [(list 'and (list q A) (list r A)) (list 'and (list r A) (list q A))]
     :embed #(list p %)}))

(defn- predicate-row
  "`(p (bordersOn Canada Mexico))` and `(p (bordersOn Mexico Canada))`, with a fresh
  binary predicate marked commutative."
  [kb]
  (tu/with-terms [p bordersOn Canada Mexico]
    (v/assert kb (list 'binary_predicate bordersOn) U)
    (v/assert kb (list 'commutative bordersOn) U)
    {:pair  [(list bordersOn Canada Mexico) (list bordersOn Mexico Canada)]
     :embed #(list p %)}))

(defn- rule-pair-fn-row
  "`(p (RulePairFn X Y))` and `(p (RulePairFn Y X))`, with `(commutative RulePairFn)`."
  [kb]
  (tu/with-terms [p X Y]
    (v/assert kb (list 'commutative 'RulePairFn) U)
    {:pair  [(list 'RulePairFn X Y) (list 'RulePairFn Y X)]
     :embed #(list p %)}))

(defn- quoted-rules-row
  "`(p (RulePairFn (Quote r1) (Quote r2)))` and the same with the quotes swapped: the
  application's only variables are quoted, so it sorts as a ground compound."
  [kb]
  (tu/with-terms [p bird_kind penguin_kind flies]
    (v/assert kb (list 'commutative 'RulePairFn) U)
    (let [r1 (list 'Quote (list 'implies (list bird_kind '?x) (list flies '?x)))
          r2 (list 'Quote (list 'implies (list penguin_kind '?x) (list 'not (list flies '?x))))]
      {:pair  [(list 'RulePairFn r1 r2) (list 'RulePairFn r2 r1)]
       :embed #(list p %)})))

(defn- deep-row
  "`(p (wrapOne (wrapTwo (h A B))))` and the same with `(h B A)`: a fresh commutative
  relation three levels down."
  [kb]
  (tu/with-terms [p wrapOne wrapTwo h A B]
    (v/assert kb (list 'commutative h) U)
    {:pair  [(list h A B) (list h B A)]
     :embed #(list p (list wrapOne (list wrapTwo %)))}))

(defn- symmetric-row
  "`(p (bordersOn Ann Bob))` and `(p (bordersOn Bob Ann))`, with `(symmetric bordersOn)`."
  [kb]
  (tu/with-terms [p bordersOn Ann Bob]
    (v/assert kb (list 'symmetric bordersOn) U)
    {:pair  [(list bordersOn Ann Bob) (list bordersOn Bob Ann)]
     :embed #(list p %)}))

(defn- commuting-group-row
  "`(p (coversAll Ann Bob Cid))` and `(p (coversAll Cid Ann Bob))`, with a fresh ternary
  predicate marked commutative."
  [kb]
  (tu/with-terms [p coversAll Ann Bob Cid]
    (v/assert kb (list 'commutative coversAll) U)
    {:pair  [(list coversAll Ann Bob Cid) (list coversAll Cid Ann Bob)]
     :embed #(list p %)}))

(defn- nested-function-row
  "`(p (PairFn (PairFn Bob Ann) Cid))` and `(p (PairFn Cid (PairFn Ann Bob)))`: one
  commutative function applied at two levels, each written out of order once."
  [kb]
  (tu/with-terms [p PairFn Ann Bob Cid]
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U)
    {:pair  [(list PairFn (list PairFn Bob Ann) Cid) (list PairFn Cid (list PairFn Ann Bob))]
     :embed #(list p %)}))

(def ^:private unordered-pair-rows
  "`[name row-fn]` pairs.  `row-fn` takes `kb`, installs the mark its row needs, and
  answers `{:pair [x y] :embed f}`: the two orders of one commutative application, and
  `f`, which builds the fact holding one of them as an argument.  `pair-facts` builds a
  row's two facts from that, unquoted or quoted."
  [["(commutative or), nested one level" or-row]
   ["(commutative and), nested one level" and-row]
   ["a commutative binary predicate, nested one level" predicate-row]
   ["RulePairFn, nested one level" rule-pair-fn-row]
   ["RulePairFn over two quoted rules, nested one level" quoted-rules-row]
   ["a commutative relation, nested three levels" deep-row]
   ["a symmetric predicate, nested one level" symmetric-row]
   ["a commuting group of three, nested one level" commuting-group-row]
   ["a commutative function inside its own application" nested-function-row]])

(defn- pair-facts
  "The two facts of a row: `embed` over each order of `pair`, wrapped in `Quote` first
  when `quoted?`."
  [{:keys [pair embed]} quoted?]
  (map #(embed (if quoted? (list 'Quote %) %)) pair))

(tu/deftest-kb a-quoted-commutative-pair-stays-two-assertions
  ;; A quoted term is syntax, and the two orders are two spellings, whatever the mark.
  (doseq [[name row-fn] unordered-pair-rows]
    (is (= 2 (handle-count kb (pair-facts (row-fn kb) true)))
        (str name ", quoted: two assertions"))))

(tu/deftest-kb an-unquoted-commutative-pair-folds-to-one-assertion
  ;; The two orders are one proposition under the mark, so they are one sentex.
  (doseq [[name row-fn] unordered-pair-rows]
    (is (= 1 (handle-count kb (pair-facts (row-fn kb) false)))
        (str name ", unquoted: one assertion"))))

(tu/deftest-kb a-quoted-equals-stays-two-assertions
  ;; `equals` is symmetric in what it means, and still a quoted (equals A B) and a quoted
  ;; (equals B A) are two spellings, so they are two assertions.
  (tu/with-terms [p A B]
    (is (= 2 (handle-count kb [(list p (list 'Quote (list 'equals A B)))
                               (list p (list 'Quote (list 'equals B A)))])))))

;; ---- compounds below the literal ----------------------------------------

(tu/deftest-kb a-bulk-load-dedups-a-permutation-below-the-literal
  (tu/with-terms [p PairFn A B]
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U)
    (binding [v/*bulk-load?* true]
      (v/assert-many kb [(list p (list PairFn A B)) (list p (list PairFn B A))] U))
    (is (= 1 (count (handles kb (list p '?x)))))))

(tu/deftest-kb a-goal-names-a-permuted-compound-in-either-order
  ;; The store holds the compound in its marks' order, and a ground goal is probed in it.
  (tu/with-terms [p PairFn A B]
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U)
    (v/assert kb (list p (list PairFn B A)) U)
    (is (v/ask? kb (list p (list PairFn A B)) U))
    (is (v/ask? kb (list p (list PairFn B A)) U))))

(tu/deftest-kb a-pattern-reads-a-permuted-compound-in-every-order-its-mark-allows
  (tu/with-terms [p PairFn A B]
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U)
    (v/assert kb (list p (list PairFn B A)) U)
    (is (= [{'?x B}] (v/ask kb (list p (list PairFn A '?x)) U)))
    (is (= [{'?x A}] (v/ask kb (list p (list PairFn B '?x)) U)))
    (is (= #{{'?x A '?y B} {'?x B '?y A}}
           (set (v/ask kb (list p (list PairFn '?x '?y)) U))))
    (is (= 1 (count (handles kb (list p (list PairFn '?x '?y))))))))

(tu/deftest-kb a-pattern-reads-a-symmetric-literal-inside-a-sentence-argument-either-way
  (tu/with-terms [believes bordersOn Ann Bob Cid]
    (v/assert kb (list 'symmetric bordersOn) U)
    (v/assert kb (list believes Ann (list bordersOn Cid Bob)) U)
    (is (= [{'?x Cid}] (v/ask kb (list believes Ann (list bordersOn Bob '?x)) U)))
    (is (= [{'?x Bob}] (v/ask kb (list believes Ann (list bordersOn Cid '?x)) U)))))

(defn- rule-over-permuted-compound
  "Asserts `(commutative PairFn)`, `(p (PairFn lo hi))` with `lo` the term the store orders
  first, and the forward rule `(implies (p (PairFn ?x lo)) (q ?x))`, whose antecedent names `lo` at the
  position the store does not hold it at, in `order`.  Answers the mark's handle."
  [kb order p q PairFn A B]
  (let [[lo hi] (sort-by str [A B])
        mark    (atom nil)
        steps   {:mark #(reset! mark (v/assert kb (list 'commutative PairFn) U))
                 :fact #(v/assert kb (list p (list PairFn lo hi)) U)
                 :rule #(v/assert kb (list 'set/forwardRule (list 'implies (list p (list PairFn '?x lo)) (list q '?x))) U)}]
    (v/assert kb (list 'binary_function PairFn) U)
    (doseq [s order] ((steps s)))
    @mark))

(tu/deftest-kb a-rule-fires-over-a-permuted-compound-while-the-mark-holds
  (doseq [order [[:mark :fact :rule] [:mark :rule :fact] [:rule :fact :mark]
                 [:fact :rule :mark] [:rule :mark :fact] [:fact :mark :rule]]]
    (tu/with-terms [p q PairFn A B]
      (let [hi   (second (sort-by str [A B]))
            mark (rule-over-permuted-compound kb order p q PairFn A B)]
        (is (v/ask? kb (list q hi) U) (str order ": the firing holds"))
        (v/retract! kb mark)
        (is (not (v/ask? kb (list q hi) U)) (str order ": the firing leaves with the mark"))))))

(defn- answers [kb goal context] (set (v/prove kb goal context)))

(tu/deftest-kb a-backward-rule-head-answers-every-order-its-stored-fact-twin-answers
  (tu/with-terms [listed bordersOn adjoins covers spans paired matched PairFn Ann Bob Cid]
    (v/assert kb (list listed Ann) U)
    (v/assert kb (list 'symmetric bordersOn) U {:strength :monotonic})
    (v/assert kb (list 'symmetric adjoins) U {:strength :monotonic})
    (doseq [p [covers spans]] (v/assert kb (list 'commutativeInArgAndRest p 1) U {:strength :monotonic}))
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U {:strength :monotonic})
    (v/assert-rule kb [(list listed '?y)] (list bordersOn '?y Bob) U {:direction :backward})
    (v/assert kb (list adjoins Ann Bob) U)
    (v/assert-rule kb [(list listed '?y)] (list covers '?y Bob Cid) U {:direction :backward})
    (v/assert kb (list spans Ann Bob Cid) U)
    (v/assert-rule kb [(list listed '?y)] (list paired (list PairFn '?y Bob)) U {:direction :backward})
    (v/assert kb (list matched (list PairFn Ann Bob)) U)
    (let [rows [[bordersOn adjoins
                 (fn [p] [(list p Ann '?x) (list p '?x Ann) (list p Bob '?x) (list p '?x Bob)
                          (list p Ann Bob) (list p Bob Ann) (list p '?a '?b)])]
                [covers spans
                 (fn [p] [(list p Ann '?x Cid) (list p Cid Ann '?x) (list p '?x Ann Bob)
                          (list p '?x Bob Ann) (list p Cid Bob Ann) (list p '?a '?b '?c)])]
                [paired matched
                 (fn [p] (for [args [[Ann '?x] ['?x Ann] [Bob '?x] ['?x Bob] [Ann Bob] [Bob Ann] ['?a '?b]]]
                           (list p (apply list PairFn args))))]]]
      (doseq [[concluded stated goals] rows
              [rg fg] (map vector (goals concluded) (goals stated))]
        (is (= (answers kb fg U) (answers kb rg U)) (str rg " answers as " fg))))
    (is (= 1 (count (answers kb (list paired '?z) U)))
        "a goal variable meets the head's compound in its one written order")))

(tu/deftest-kb a-backward-rule-head-reads-the-mark-as-the-asking-context-believes-it
  (tu/with-terms [listed bordersOn adjoins Ann Bob CxW]
    (v/assert kb (list 'genlCx CxW U) U {:strength :monotonic})
    (v/assert kb (list listed Ann) U)
    (let [marks (mapv #(v/assert kb (list 'symmetric %) U {:strength :monotonic}) [bordersOn adjoins])]
      (v/assert-rule kb [(list listed '?y)] (list bordersOn '?y Bob) U {:direction :backward})
      (v/assert kb (list adjoins Ann Bob) U)
      (doseq [h marks] (v/assert kb (list 'except (sx/sentex-handle h)) CxW {:strength :monotonic}))
      (doseq [[c want] [[U #{{'?x Bob}}] [CxW #{}]]
              p [bordersOn adjoins]]
        (is (= want (answers kb (list p '?x Ann) c)) (str p " from " c))))))

(tu/deftest-kb a-compound-at-a-quoted-position-keeps-its-written-order
  (doseq [order [[:mark :decl :facts] [:mark :facts :decl] [:decl :facts :mark]
                 [:facts :decl :mark] [:decl :mark :facts] [:facts :mark :decl]]]
    (tu/with-terms [noteOf PairFn A B]
      (let [written #{(list noteOf (list PairFn A B) "n") (list noteOf (list PairFn B A) "n")}
            decl    (atom nil)
            steps   {:mark  #(v/assert kb (list 'commutative PairFn) U)
                     :decl  #(reset! decl (v/assert kb (list 'quotedArg noteOf 1 'expression) U))
                     :facts #(run! (fn [s] (v/assert kb s U)) (sort-by str written))}]
        (v/assert kb (list 'binary_function PairFn) U)
        (doseq [s order] ((steps s)))
        (is (= written (stored kb (list noteOf '?x "n"))) (str order ": two rows"))
        (v/retract! kb @decl)
        (is (= 1 (count (stored kb (list noteOf '?x "n")))) (str order ": one row after"))))))

(defn- mention-reads
  "What `context` answers, in order, to the sorted and the written spelling of
  `(noteOf (PairFn B A) n)` and to `(noteOf (PairFn A ?x) n)`."
  [kb context noteOf PairFn A B n]
  [(v/ask? kb (list noteOf (list PairFn A B) n) context)
   (v/ask? kb (list noteOf (list PairFn B A) n) context)
   (vec (v/ask kb (list noteOf (list PairFn A '?x) n) context))])

(tu/deftest-kb a-reader-the-mention-does-not-reach-reads-the-compound-under-its-marks
  (tu/with-terms [noteOf PairFn A B CxA CxB]
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list 'commutative PairFn) U)
    (doseq [c [CxA CxB]] (v/assert kb (list 'genlCx c U) U {:strength :monotonic}))
    (v/assert kb (list 'quotedArg noteOf 1 'expression) CxA)
    (doseq [c [CxA CxB]] (v/assert kb (list noteOf (list PairFn B A) "n") c))
    (is (= [true true [{'?x B}]] (mention-reads kb CxB noteOf PairFn A B "n"))
        "CxB, the declaring context's sibling, reads it under `(commutative PairFn)`")
    (is (= [false true []] (mention-reads kb CxA noteOf PairFn A B "n"))
        "CxA reads it as the store holds it, as written")))

(defn- mention-firing-reading
  "Over CxA and CxB under CxUniverse and CxW below both, with `(commutative PairFn)`, run
  `order`'s writes (`:decl`, `(quotedArg noteOf 1 expression)` in CxA; `:rule`, a CxB rule
  reading `(noteOf (PairFn A ?x) n)`, or under `ground?` the sorted spelling beside `(seed
  ?x)`, concluding `(hit ?x)`; `:fact`, `(noteOf (PairFn B A) n)` in CxB), then `late`.
  Answers `ask?` of the sorted spelling and of `(hit B)` at CxB, then the two at CxW.  CxB
  does not see the declaration and reads the compound sorted; CxW sees it and reads the
  compound as written."
  [kb ground? order late]
  (tu/with-terms [noteOf PairFn A B hit seed CxA CxB CxW]
    (doseq [[c up] [[CxA U] [CxB U] [CxW CxA] [CxW CxB]]]
      (v/assert kb (list 'genlCx c up) U {:strength :monotonic}))
    (v/assert kb (list 'binary_function PairFn) U)
    (v/assert kb (list seed B) CxB)
    (let [mark   (v/assert kb (list 'commutative PairFn) U)
          sorted (list noteOf (list PairFn A B) "n")
          decl   (atom nil)
          ops    {:decl #(reset! decl (v/assert kb (list 'quotedArg noteOf 1 'expression) CxA))
                  :rule #(v/assert kb (list 'set/forwardRule
                                            (list 'implies (if ground?
                                                             (list 'and sorted (list seed '?x))
                                                             (list noteOf (list PairFn A '?x) "n"))
                                                  (list hit '?x)))
                                   CxB)
                  :fact #(v/assert kb (list noteOf (list PairFn B A) "n") CxB)}]
      (run! #((ops %)) order)
      (case late
        nil       nil
        :universe (v/assert kb (list 'quotedArg noteOf 1 'expression) U)
        :edge     (v/assert kb (list 'genlCx CxB CxA) U {:strength :monotonic})
        :unmark   (v/retract! kb mark)
        :undecl   (v/retract! kb @decl)
        :except   (v/assert kb (list 'except (list 'sentexHandle @decl)) CxW {:strength :monotonic}))
      (vec (for [c [CxB CxW], s [sorted (list hit B)]] (v/ask? kb s c))))))

(defn- mention-firings-agree [kb every]
  (doseq [ground? [false true]
          late    [:universe :edge :unmark :undecl :except]
          order   (if every (tu/orders [:decl :rule :fact]) [[:decl :rule :fact]])
          :let    [[ab hb aw hw] (mention-firing-reading kb ground? order late)]]
    (is (= [ab aw] [hb hw]) (str "ground: " ground? ", " order ", then " late))))

(tu/deftest-kb a-forward-rule-reads-a-compound-at-a-mention-as-its-placement-reads-it
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (doseq [ground? [false true] order [[:decl :rule :fact] [:decl :fact :rule]]]
      (is (= [true true false false] (mention-firing-reading kb ground? order nil))
          (str "ground: " ground? ", " order)))
    (mention-firings-agree kb false)))

(tu/deftest-kb ^:slow a-forward-rule-reads-a-compound-at-a-mention-as-its-placement-reads-it-in-every-order
  (tu/with-neutral-kb [kb tu/isolated-fresh] (mention-firings-agree kb true)))

(tu/deftest-kb a-sub-predicate-row-answers-a-mention-the-reader-does-not-reach
  (doseq [edge ['genl 'genlInverse] declaration-first? [true false]]
    (tu/with-terms [noteOf subNoteOf PairFn A B CxA CxB]
      (let [declare #(v/assert kb (list 'quotedArg noteOf 1 'expression) CxA)
            label   (str edge (if declaration-first? ", declaration first" ", declaration last"))]
        (v/assert kb (list 'binary_function PairFn) U)
        (v/assert kb (list 'commutative PairFn) U)
        (doseq [c [CxA CxB]] (v/assert kb (list 'genlCx c U) U {:strength :monotonic}))
        (v/assert kb (list edge subNoteOf noteOf) U)
        (when declaration-first? (declare))
        (v/assert kb (if (= 'genl edge)
                       (list subNoteOf (list PairFn B A) "n")
                       (list subNoteOf "n" (list PairFn B A)))
                  CxB)
        (let [before (mention-reads kb CxB noteOf PairFn A B "n")]
          (when-not declaration-first? (declare))
          (is (= [true true [{'?x B}]] before (mention-reads kb CxB noteOf PairFn A B "n"))
              (str label ": CxB, which the declaration does not reach, reads the "
                   subNoteOf " row as a KB with no declaration does")))))))

(tu/deftest-kb a-super-predicate-reads-a-sub-predicate-row-kept-as-written-at-its-mention
  (doseq [edge ['genl 'genlInverse] [declared-in row-in] [[U U] [:a :a] [:a :b]]]
    (tu/with-terms [noteOf subNoteOf PairFn A B CxA CxB]
      (let [cx  #(get {:a CxA :b CxB} % %)
            row (if (= 'genl edge) (list subNoteOf (list PairFn B A) "n") (list subNoteOf "n" (list PairFn B A)))]
        (v/assert kb (list 'binary_function PairFn) U)
        (v/assert kb (list 'commutative PairFn) U)
        (doseq [c [CxA CxB]] (v/assert kb (list 'genlCx c U) U {:strength :monotonic}))
        (v/assert kb (list edge subNoteOf noteOf) U)
        (v/assert kb (list 'quotedArg subNoteOf (if (= 'genl edge) 1 2) 'expression) (cx declared-in))
        (v/assert kb row (cx row-in))
        (is (= [true true [{'?x B}]] (mention-reads kb (cx row-in) noteOf PairFn A B "n"))
            (str edge ", declared in " declared-in ", row in " row-in ": " noteOf
                 " declares no mention, so it reads the row's compound under its marks"))))))

(tu/deftest-kb a-reader-that-does-not-believe-the-mention-reads-the-compound-under-its-marks
  (doseq [deny-first? [false true]]
    (tu/with-terms [noteOf PairFn A B note_flag]
      (let [deny #(v/assert kb (list 'not (list note_flag noteOf)) U {:strength :monotonic})]
        (v/assert kb (list 'binary_function PairFn) U)
        (v/assert kb (list 'commutative PairFn) U)
        (v/assert kb (list 'set/forwardRule
                           (list 'implies (list note_flag '?p) (list 'quotedArg '?p 1 'expression)))
                  U)
        (v/assert kb (list note_flag noteOf) U)
        (when deny-first? (deny))
        (v/assert kb (list noteOf (list PairFn B A) "n") U)
        (when-not deny-first? (deny))
        (is (= [true true [{'?x B}]] (mention-reads kb U noteOf PairFn A B "n"))
            (str "the declaration rests on a default a monotonic denial defeats, so it stays"
                 " JTMS IN and the store keeps the compound as written; denial first: "
                 deny-first?))))))

(tu/deftest-kb a-mention-leaving-beside-a-second-one-on-its-predicate-respells-its-rows
  (doseq [shape [:retract-removes-the-position-2-declaration
                 :deny-leaves-it-jtms-in-and-believed-by-no-reader]
          facts-first? [true false]]
    (tu/with-terms [noteOf PairFn A B C D note_flag]
      (v/assert kb (list 'binary_function PairFn) U)
      (v/assert kb (list 'commutative PairFn) U)
      (v/assert kb (list 'quotedArg noteOf 1 'expression) U)
      (v/assert kb (list 'set/forwardRule
                         (list 'implies (list note_flag '?p) (list 'quotedArg '?p 2 'expression)))
                U)
      (let [flag     (v/assert kb (list note_flag noteOf) U)
            facts    #(v/assert kb (list noteOf (list PairFn C D) (list PairFn B A)) U)
            retract? (= shape :retract-removes-the-position-2-declaration)
            off      #(if retract?
                        (v/retract! kb flag)
                        (v/assert kb (list 'not (list note_flag noteOf)) U {:strength :monotonic}))
            label    (str shape (if facts-first? ", facts first" ", facts last"))]
        (if facts-first? (do (facts) (off)) (do (off) (facts)))
        (v/assert kb (list noteOf (list PairFn C D) (list PairFn A B)) U)
        (is (= (if retract? 1 2)
               (count (stored kb (list noteOf '?x '?y))))
            label)
        (is (= [{'?x B}] (vec (v/ask kb (list noteOf (list PairFn C D) (list PairFn A '?x)) U)))
            label)))))

;; ---- the term marks: a meet function's applications ----------------------
;;
;; `(meetFunctionOf MeetFn subintervalOf)` concludes the commutative, associative and
;; idempotent marks, and absorbs an argument by `subintervalOf`'s registered comparator.
;; Each row lists the spellings a fact is written in and the one sentence the store holds
;; for all of them.

(defn- meet-rows
  "`[name written stored]` rows over the term marks of `meet`, with `p` the predicate each
  fact applies to the term."
  [p meet A B C]
  (let [y2000 '(DatetimeFn "2000")
        march '(DatetimeFn "2000-03")]
    [["sorted" [(list p (list meet B A))] (list p (apply list meet (sort-by str [A B])))]
     ["flattened"
      [(list p (list meet A (list meet B C))) (list p (list meet (list meet C B) A))]
      (list p (apply list meet (sort-by str [A B C])))]
     ["a repeated argument dropped"
      [(list p (list meet A B A))]
      (list p (apply list meet (sort-by str [A B])))]
     ["an argument containing another absorbed"
      [(list p (list meet y2000 march)) (list p (list meet march y2000))]
      (list p march)]
     ["two spellings of one month absorbed to the least"
      [(list p (list meet '(MonthFn 2000 3) march)) (list p (list meet march '(MonthFn 2000 3)))]
      (list p march)]
     ["a Quote holds its argument as written"
      [(list p (list 'Quote (list meet B A A)))]
      (list p (list 'Quote (list meet B A A)))]]))

(defn- stored-under
  "The sentences stored under `p`, as a set."
  [kb p]
  (stored kb (list p '?x)))

(tu/deftest-kb a-meet-function-s-applications-canonicalize-in-either-arrival-order
  (doseq [decl-first? [true false]
          i (range 6)]
    (tu/with-terms [p MeetFn A B C]
      (let [[name written want] (nth (meet-rows p MeetFn A B C) i)
            decl                (list 'meetFunctionOf MeetFn 'subintervalOf)]
        (when decl-first? (v/assert kb decl U))
        (doseq [w written] (v/assert kb w U))
        (when-not decl-first? (v/assert kb decl U))
        (is (= #{want} (stored-under kb p))
            (str name (if decl-first? ", declaration first" ", facts first")))))))

(tu/deftest-kb a-named-time-pair-is-not-absorbed-by-a-stored-order-fact
  ;; Absorption reads the order's comparator, never a stored `(subintervalOf a b)`.
  (tu/with-terms [p MeetFn Jan Year]
    (v/assert kb (list 'subintervalOf Jan Year) U)
    (v/assert kb (list 'meetFunctionOf MeetFn 'subintervalOf) U)
    (v/assert kb (list p (list MeetFn Year Jan)) U)
    (is (= #{(list p (apply list MeetFn (sort-by str [Jan Year])))} (stored-under kb p)))))

(tu/deftest-kb an-order-with-no-registered-comparator-absorbs-nothing
  (tu/with-terms [p MeetFn withinOf]
    (v/assert kb (list 'meetFunctionOf MeetFn withinOf) U)
    (v/assert kb (list p (list MeetFn '(DatetimeFn "2000") '(DatetimeFn "2000-03"))) U)
    (is (= 1 (count (stored-under kb p))))
    (is (= 3 (count (second (first (stored-under kb p))))))))

(tu/deftest-kb a-late-meet-declaration-merges-two-stored-rows-into-one-handle
  (tu/with-terms [p MeetFn A B]
    (let [h1 (v/assert kb (list p (list MeetFn A B)) U)
          h2 (v/assert kb (list p (list MeetFn B A)) U)]
      (is (not= h1 h2))
      (v/assert kb (list 'meetFunctionOf MeetFn 'subintervalOf) U)
      (is (= #{(min h1 h2)} (handles kb (list p '?x))))
      (is (= #{(list p (apply list MeetFn (sort-by str [A B])))} (stored-under kb p))))))

(tu/deftest-kb a-retracted-meet-declaration-splits-the-merged-row-back
  (tu/with-terms [p MeetFn A B C]
    (let [d (v/assert kb (list 'meetFunctionOf MeetFn 'subintervalOf) U)]
      (v/assert kb (list p (list MeetFn A (list MeetFn B C))) U)
      (v/assert kb (list p (list MeetFn (list MeetFn A B) C)) U)
      (is (= 1 (count (handles kb (list p '?x)))))
      (v/retract! kb d)
      (is (= #{(list p (list MeetFn A (list MeetFn B C)))
               (list p (list MeetFn (list MeetFn A B) C))}
             (stored-under kb p))))))

(defn- distinct-rows
  "`[name declarations written stored]` rows over `F`, a `distinctInArgAndRest` function,
  with `p` the predicate each fact applies to the term: the declarations, the spellings a
  fact is written in, and the one sentence the store holds."
  [p F A B C]
  (let [set-decls [(list 'commutativeInArgAndRest F 1) (list 'distinctInArgAndRest F 1)]
        [a b]     (sort-by str [A B])]
    [["a repeat dropped after the sort" set-decls
      [(list p (list F B A A)) (list p (list F A B))]
      (list p (list F a b))]
     ["one argument stays an application" set-decls
      [(list p (list F A A)) (list p (list F A))]
      (list p (list F A))]
     ["a set holding a set is not flattened" set-decls
      [(list p (list F A (list F C B) A))]
      (list p (sx/canonical-subterm (list F A (list F B C))
                                    {:symmetric? (constantly false) :opaque? (constantly false)
                                     :groups-of  (fn [_ _] #{[:rest 1]})}))]
     ["an argument before the position stays a repeat" [(list 'distinctInArgAndRest F 2)]
      [(list p (list F A B A B))]
      (list p (list F A B A))]
     ["without commutativity the first occurrence keeps its place" [(list 'distinctInArgAndRest F 1)]
      [(list p (list F B A B))]
      (list p (list F B A))]
     ["a Quote holds its argument as written" set-decls
      [(list p (list 'Quote (list F B A A)))]
      (list p (list 'Quote (list F B A A)))]]))

(tu/deftest-kb a-distinct-function-s-applications-canonicalize-in-either-arrival-order
  (doseq [decl-first? [true false]
          i (range 6)]
    (tu/with-terms [p SetFn A B C]
      (let [[name decls written want] (nth (distinct-rows p SetFn A B C) i)]
        (when decl-first? (doseq [d decls] (v/assert kb d U)))
        (doseq [w written] (v/assert kb w U))
        (when-not decl-first? (doseq [d decls] (v/assert kb d U)))
        (is (= #{want} (stored-under kb p))
            (str name (if decl-first? ", declarations first" ", facts first")))))))

(tu/deftest-kb a-retracted-distinct-declaration-splits-the-merged-row-back
  (tu/with-terms [p SetFn A B]
    (let [d  (v/assert kb (list 'distinctInArgAndRest SetFn 1) U)
          h1 (v/assert kb (list p (list SetFn A B A)) U)
          h2 (v/assert kb (list p (list SetFn A B)) U)]
      (is (= h1 h2))
      (v/retract! kb d)
      (is (= #{(list p (list SetFn A B A)) (list p (list SetFn A B))} (stored-under kb p))))))

