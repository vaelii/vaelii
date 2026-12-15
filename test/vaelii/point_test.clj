;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.point-test
  "The point algebra over instants (`vaelii.impl.point`): the algebra alone, its table and
  converse derived a second time from numeric instants, then the prover over a KB.  The
  laws every algebra holds are `qcn_algebra_test`'s (docs/time.md)."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.point :as pt]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.qcn :as qcn]
            [vaelii.impl.qcn-kb :as qkb]
            [vaelii.test-util :as tu]))

;; One KB per namespace, with the opt-in prover registered; the algebra tests need none.
(use-fixtures :once (tu/loaded #(doto % (tu/load-core!)
                                      (v/add-prover (pt/point-prover)))))
(use-fixtures :each (tu/neutral))

(def ^:private C 'CxUniverse)

;; ---- the algebra, derived from numeric instants -------------------------

(def ^:private by-value
  "Each base relation as the comparison over two numeric instants that defines it."
  {:before (fn [a b] (< a b))
   :equal  (fn [a b] (= a b))
   :after  (fn [a b] (> a b))})

(def ^:private points
  "Enough distinct instants to realize any layout of three: a layout is a weak ordering of
  three values, so three distinct values suffice."
  [0 1 2])

(defn- holding [a b]
  (into #{} (keep (fn [[rel pred]] (when (pred a b) rel))) by-value))

(defn- relation-of [a b] (first (holding a b)))

(def ^:private derived-composition
  "The composition table computed from `by-value`: lay out three instants every way they can
  be laid out, read off the three relations, and record that r1 ∘ r2 admits r3."
  (delay
    (reduce (fn [tbl [a b c]]
              (update-in tbl [(relation-of a b) (relation-of b c)]
                         (fnil conj #{}) (relation-of a c)))
            {}
            (for [a points b points c points] [a b c]))))

(deftest the-three-relations-are-jointly-exhaustive-and-pairwise-disjoint
  (is (= 3 (count pt/all-relations)))
  (is (= pt/all-relations (set (keys by-value)))
      "the transcribed universe and the numeric definitions name the same relations")
  (testing "exactly one holds of any two instants"
    (doseq [a points b points]
      (is (= 1 (count (holding a b))) (str a " and " b " stand in " (holding a b)))))
  (testing "and every one of the three is realized, so none is vacuous"
    (is (= pt/all-relations (set (for [a points b points] (relation-of a b)))))))

(deftest the-composition-table-matches-the-numeric-definitions
  (let [derived @derived-composition]
    (testing "every pair of relations composes to something, and to the same something"
      (doseq [r1 pt/all-relations r2 pt/all-relations]
        (is (= (get-in derived [r1 r2]) (get-in pt/point-composition [r1 r2]))
            (str r1 " ∘ " r2))))
    (testing "and the table has no entry the derivation does not"
      (is (= pt/all-relations (set (keys pt/point-composition))))
      (doseq [[_ row] pt/point-composition]
        (is (= pt/all-relations (set (keys row)))))))
  (testing "the two unconstrained entries are the ones where the middle instant constrains nothing"
    (is (= #{[:before :after] [:after :before]}
           (set (for [[r1 row] pt/point-composition
                      [r2 rels] row
                      :when (= rels pt/all-relations)]
                  [r1 r2]))))))

(deftest the-converse-matches-the-numeric-definitions
  (is (= (into {} (for [a points b points] [(relation-of a b) (relation-of b a)]))
         (into {} (for [r pt/all-relations] [r (first (pt/converse-set #{r}))])))))

(deftest the-derived-predicates-are-the-complements-of-the-base-ones
  (doseq [[derived base] '{instantNotBefore instantBefore
                           instantNotAfter  instantAfter
                           instantNotEqual  instantEqual}]
    (is (= pt/all-relations
           (set/union (pt/instant-denotation derived) (pt/instant-denotation base)))
        (str derived " and " base " cover the universe"))
    (is (empty? (set/intersection (pt/instant-denotation derived)
                                  (pt/instant-denotation base)))
        (str derived " and " base " share nothing"))))

(deftest the-algebra-drives-the-engine-with-no-kb-in-sight
  (let [net '{[A B] #{:before} [B A] #{:after}
              [B D] #{:before} [D B] #{:after}}
        pc  (qcn/path-consistent net '#{A B D} pt/point-algebra)]
    (testing "path consistency composes the chain into the pair nobody recorded"
      (is (= #{:before} (qcn/constraint pc pt/point-algebra 'A 'D)))
      (is (= #{:after} (qcn/constraint pc pt/point-algebra 'D 'A))))
    (testing "and the diagonal is the algebra's identity"
      (is (= #{:equal} (qcn/constraint pc pt/point-algebra 'A 'A)))))
  (testing "a cycle of strict orderings empties a constraint"
    (is (= :inconsistent
           (qcn/path-consistent '{[A B] #{:before} [B A] #{:after}
                                  [B D] #{:before} [D B] #{:after}
                                  [D A] #{:before} [A D] #{:after}}
                                '#{A B D} pt/point-algebra)))))

;; ---- entailment over a KB -----------------------------------------------

(tu/deftest-kb composition-derives-an-unasserted-ordering
  (tu/with-terms [P Q R]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantBefore Q R) C)
    (testing "before∘before = before, so P precedes R though nobody said so"
      (is (v/ask? kb (list 'instantBefore P R) C))
      (is (= #{:before} (pt/possible-point-relations kb C P R)))
      (is (= :before (qkb/definite pt/instants kb C P R))))
    (testing "so a relation the network excludes is not answered"
      (is (not (v/ask? kb (list 'instantAfter P R) C)))
      (is (not (v/ask? kb (list 'instantEqual P R) C))))
    (testing "and the converse is read off the same constraint"
      (is (v/ask? kb (list 'instantAfter R P) C)))))

(tu/deftest-kb a-long-chain-stays-strict
  (tu/with-terms [P Q R S]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantBefore Q R) C)
    (v/assert kb (list 'instantBefore R S) C)
    (testing "strictness survives any number of links — every entry but the two loose ones
              is a singleton"
      (is (= #{:before} (pt/possible-point-relations kb C P S)))
      (is (v/ask? kb (list 'instantBefore P S) C)))))

(tu/deftest-kb coincidence-transports-an-ordering
  (tu/with-terms [P Q R]
    (v/assert kb (list 'instantEqual P Q) C)
    (v/assert kb (list 'instantBefore Q R) C)
    (testing "P and Q are one moment, so what holds of Q holds of P"
      (is (v/ask? kb (list 'instantBefore P R) C))
      (is (v/ask? kb (list 'instantEqual Q P) C) "coincidence is its own converse"))))

(tu/deftest-kb a-derived-predicate-is-entailed-by-denotation-subset
  (tu/with-terms [P Q R]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantBefore Q R) C)
    (testing "#{:before} sits inside every denotation that contains it"
      (is (v/ask? kb (list 'instantNotAfter P R) C))
      (is (v/ask? kb (list 'instantNotEqual P R) C)))
    (testing "and outside the ones that do not"
      (is (not (v/ask? kb (list 'instantNotBefore P R) C))))
    (testing "the converse derived predicate holds the other way round"
      (is (v/ask? kb (list 'instantNotBefore R P) C)))))

(tu/deftest-kb a-derived-assertion-constrains-without-determining
  (tu/with-terms [P Q]
    (v/assert kb (list 'instantNotAfter P Q) C)
    (is (= #{:before :equal} (pt/possible-point-relations kb C P Q)))
    (testing "the predicate asserted is entailed, and its converse"
      (is (v/ask? kb (list 'instantNotAfter P Q) C))
      (is (v/ask? kb (list 'instantNotBefore Q P) C)))
    (testing "but neither of the two base relations it leaves open is"
      (is (not (v/ask? kb (list 'instantBefore P Q) C)))
      (is (not (v/ask? kb (list 'instantEqual P Q) C))))
    (testing "and a second fact intersects it down to one"
      (v/assert kb (list 'instantNotEqual P Q) C)
      (is (= #{:before} (pt/possible-point-relations kb C P Q)))
      (is (v/ask? kb (list 'instantBefore P Q) C)))))

(tu/deftest-kb a-pair-nothing-reaches-is-unconstrained
  (tu/with-terms [P Q]
    (is (= pt/all-relations (pt/possible-point-relations kb C P Q)))
    (is (= :unknown (qkb/definite pt/instants kb C P Q)))
    (testing "and the two loose composition entries leave a real pair open too"
      (tu/with-terms [R]
        (v/assert kb (list 'instantBefore P Q) C)   ; P < Q
        (v/assert kb (list 'instantBefore R Q) C)   ; R < Q
        (is (= pt/all-relations (pt/possible-point-relations kb C P R))
            "both sit before Q, in either order")
        (is (not (v/ask? kb (list 'instantNotAfter P R) C)))))))

;; ---- inconsistency -------------------------------------------------------

(tu/deftest-kb a-cycle-of-strict-orderings-is-unsatisfiable
  (tu/with-terms [P Q R]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantBefore Q R) C)
    (v/assert kb (list 'instantBefore R P) C)
    (testing "no assignment of moments makes all three hold, and the pass proves it"
      (is (qkb/inconsistent? pt/instants kb C))
      (is (= #{} (pt/possible-point-relations kb C P R)))
      (is (= :inconsistent (qkb/definite pt/instants kb C P R))))
    (testing "and no goal over a term of the unsatisfiable component is answered"
      (is (not (v/ask? kb (list 'instantBefore P Q) C)))
      (is (empty? (v/ask kb (list 'instantBefore P '?y) C))))
    (testing "retracting one of the three gives the others their answers back"
      (v/retract! kb (v/handle-of kb (list 'instantBefore R P) C))
      (is (not (qkb/inconsistent? pt/instants kb C)))
      (is (v/ask? kb (list 'instantBefore P R) C)))))

;; ---- the default-strength arbitration ------------------------------------

(defn- believed-contradictions
  "The believed `(contradicts …)` sentexes."
  [kb]
  (filterv #(v/believed? kb (:id %)) (v/sentexes-with-functor kb 'contradicts)))

(defn- believed-defeats
  "The believed `(defeat (sentexHandle …))` sentexes."
  [kb]
  (filterv #(v/believed? kb (:id %)) (v/sentexes-with-functor kb 'defeat)))

(tu/deftest-kb a-default-cycle-stays-a-reported-dilemma
  ;; three equal-strength clues in a cycle: no member is weaker than the facts it
  ;; conflicts with, so the cycle stays a reported dilemma and every member is believed.
  ;; The constraint-only reading: with the entailment on, each instant fact mints a
  ;; (time_point …) membership, which the region names beside the cycle.
  (tu/without-entailing
   (tu/with-terms [P Q R X Y]
     (let [cycle [(list 'instantBefore P Q) (list 'instantBefore Q R) (list 'instantBefore R P)]]
       (run! #(v/assert kb % C) cycle)
       (v/assert kb (list 'instantBefore X Y) C)
       (let [hs (mapv #(v/handle-of kb % C) cycle)]
         (testing "one contradiction names the three, and no defeat breaks the tie"
           (let [cs (believed-contradictions kb)]
             (is (= 1 (count cs)))
             (is (= (set (map #(list 'sentexHandle %) hs)) (set (rest (:sentence (first cs)))))))
           (is (empty? (v/sentexes-with-functor kb 'defeat))))
         (testing "every member stays believed"
           (is (every? #(v/believed? kb %) hs)))
         (testing "the unrelated question answers"
           (is (v/ask? kb (list 'instantBefore X Y) C)))
         (testing "a goal whose answer reads a region member is withheld"
           (is (not (v/ask? kb (list 'instantBefore P R) C)) "composed from two members")
           (is (not (v/ask? kb (list 'instantBefore P Q) C)) "a member itself")))))))

(tu/deftest-kb a-default-cycle-is-arbitrated-against-its-weaker-member-in-four-arrival-orders
  ;; two monotonic facts and one default make the cycle; the default conflicts with
  ;; strictly stronger facts alone, so it is defeated and the rest of the network answers
  (tu/with-terms [P Q R X Y]
    (let [s1   (list 'instantBefore P Q)
          s2   (list 'instantBefore Q R)
          weak (list 'instantBefore R P)
          u    (list 'instantBefore X Y)
          strength #(if (or (= % s1) (= % s2)) :monotonic :default)
          rest-facts [s1 s2 u]]
      (doseq [pos (range 4)]
        (testing (str "the weaker member arrives at position " pos)
          (let [order (vec (concat (take pos rest-facts) [weak] (drop pos rest-facts)))]
            (run! #(v/assert kb % C {:strength (strength %)}) order)
            (let [hw (v/handle-of kb weak C)]
              (testing "the weaker member is defeated, and the sentence names it"
                (let [ds (believed-defeats kb)]
                  (is (= 1 (count ds)))
                  (is (= (list 'defeat (list 'sentexHandle hw)) (:sentence (first ds))))))
              (testing "the region sentence names the three cycle facts"
                (let [cs (believed-contradictions kb)]
                  (is (= 1 (count cs)))
                  (is (= (set (map #(list 'sentexHandle %)
                                   (mapv #(v/handle-of kb % C) [s1 s2 weak])))
                         (set (rest (:sentence (first cs))))))))
              (testing "the weaker member is not believed; the stronger facts and the unrelated one are"
                (is (not (v/believed? kb hw)))
                (is (every? #(v/believed? kb (v/handle-of kb % C)) [s1 s2 u])))
              (testing "the read answers from the facts outside the region and withholds the loser"
                (is (not (v/ask? kb weak C)))
                (is (v/ask? kb s1 C))
                (is (v/ask? kb u C)))
              (testing "retracting the loser drops the defeat and the region"
                (v/retract! kb hw)
                (is (empty? (believed-defeats kb)))
                (is (empty? (believed-contradictions kb)))
                (is (v/ask? kb s1 C))
                (is (v/ask? kb u C))
                (v/assert kb weak C)
                (is (= 1 (count (believed-defeats kb))))
                (is (not (v/ask? kb weak C))))
              (testing "retracting a cycle premise leaves what a KB without it answers"
                (doseq [s [s1 s2 weak]]
                  (v/retract! kb (v/handle-of kb s C))
                  (is (empty? (believed-defeats kb)) (str "without " s))
                  (is (empty? (believed-contradictions kb)) (str "without " s))
                  (v/assert kb s C {:strength (strength s)})))
              (testing "retracting the unrelated fact leaves the region and its verdict"
                (v/retract! kb (v/handle-of kb u C))
                (is (= 1 (count (believed-defeats kb))))
                (is (= 1 (count (believed-contradictions kb))))
                (is (not (v/ask? kb weak C))))
              (run! #(v/retract! kb (v/handle-of kb % C)) [s1 s2 weak]))))))))

(tu/deftest-kb a-default-fact-beside-a-stronger-cycle-is-not-defeated
  ;; A < B, B <= C and C <= A are monotonic and already a strict cycle.  The default
  ;; B < C narrows one pair of it, but the stronger facts alone are unsatisfiable, so the
  ;; default does not decide the conflict and no defeat is placed.
  (tu/without-entailing
   (tu/with-terms [P Q R]
     (let [s1   (list 'instantBefore P Q)
           s2   (list 'instantNotAfter Q R)
           s3   (list 'instantNotAfter R P)
           weak (list 'instantBefore Q R)
           strong [s1 s2 s3]]
       (doseq [pos (range 4)]
         (testing (str "the default arrives at position " pos)
           (let [order (vec (concat (take pos strong) [weak] (drop pos strong)))]
             (run! #(v/assert kb % C {:strength (if (= % weak) :default :monotonic)}) order)
             (testing "the stronger facts alone are a strict cycle, so no member is defeated"
               (is (empty? (believed-defeats kb)))
               (is (every? #(v/believed? kb (v/handle-of kb % C)) [s1 s2 s3 weak])))
             (testing "the region stays one reported contradiction over the four facts"
               (let [cs (believed-contradictions kb)]
                 (is (= 1 (count cs)))
                 (is (= (set (map #(list 'sentexHandle (v/handle-of kb % C)) [s1 s2 s3 weak]))
                        (set (rest (:sentence (first cs))))))))
             (testing "a read withholds a goal that reads a region member"
               (is (not (v/ask? kb weak C)))
               (is (not (v/ask? kb s1 C))))
             (testing "retracting the default leaves the stronger cycle reported"
               (v/retract! kb (v/handle-of kb weak C))
               (is (empty? (believed-defeats kb)))
               (is (not (v/ask? kb s1 C))))
             (run! #(v/retract! kb (v/handle-of kb % C)) [s1 s2 s3]))))))))

(tu/deftest-kb ^:slow a-default-cycle-is-arbitrated-against-its-weaker-member-in-every-order
  (tu/with-terms [P Q R X Y]
    (let [s1   (list 'instantBefore P Q)
          s2   (list 'instantBefore Q R)
          weak (list 'instantBefore R P)
          u    (list 'instantBefore X Y)]
      (doseq [order (tu/permutations [s1 s2 weak u])]
        (run! #(v/assert kb % C {:strength (if (or (= % s1) (= % s2)) :monotonic :default)})
              order)
        (is (= 1 (count (believed-defeats kb))) (str order))
        (is (not (v/believed? kb (v/handle-of kb weak C))) (str order))
        (is (not (v/ask? kb weak C)) (str order))
        (is (v/ask? kb u C) (str order))
        (run! #(v/retract! kb (v/handle-of kb % C)) order)))))

(tu/deftest-kb a-default-membership-conflicting-through-its-equalities-is-defeated
  ;; The two monotonic facts conflict only through the membership's six equalities, which
  ;; the narrowing reads rather than the stored sentence.  The membership is the region's
  ;; only default member, so it is defeated and both facts answer.
  (tu/with-terms [Noon X]
    (let [c  (tu/tmp-ctx "Moment")
          m  (list 'time_point Noon)
          f1 (list 'instantBefore (list 'StartFn Noon) X)
          f2 (list 'instantAfter (list 'EndFn Noon) X)]
      (v/assert kb (list 'genlCx c 'CxUniverse) 'CxUniverse)
      (v/assert kb f1 c {:strength :monotonic})
      (v/assert kb f2 c {:strength :monotonic})
      (v/assert kb m c)
      (let [hm (v/handle-of kb m c)]
        (testing "the membership is defeated and the defeat names it"
          (is (not (v/believed? kb hm)))
          (is (some #(= (list 'defeat (list 'sentexHandle hm)) (:sentence %))
                    (believed-defeats kb))))
        (testing "the strictly stronger facts answer"
          (is (v/ask? kb f1 c))
          (is (v/ask? kb f2 c)))))))

(tu/deftest-kb a-default-fact-against-the-extent-is-defeated-beside-a-default-membership
  ;; X's extent, (StartFn X) < (EndFn X), rests on the forced-monotonic arg declarations,
  ;; so a default fact denying it conflicts with strictly stronger facts even when the
  ;; temporal membership is default too.
  (tu/with-terms [X]
    (let [c   (tu/tmp-ctx "Extent")
          m   (list 'instantNotBefore (list 'StartFn X) (list 'EndFn X))
          ext (list 'temporal X)]
      (v/assert kb (list 'genlCx c 'CxUniverse) 'CxUniverse)
      (v/assert kb ext c)
      (v/assert kb m c)
      (let [hm (v/handle-of kb m c)]
        (is (not (v/believed? kb hm)) "the default fact loses to the extent")
        (is (some #(= (list 'defeat (list 'sentexHandle hm)) (:sentence %))
                  (believed-defeats kb)))
        (testing "the extent still answers"
          (is (v/ask? kb (list 'instantBefore (list 'StartFn X) (list 'EndFn X)) c)))))))

(tu/deftest-kb an-equal-strength-default-contradiction-leaves-both-facts-believed
  ;; instantBefore P Q and instantAfter P Q are both :default and conflict outright, with
  ;; no stronger fact to decide either, so the pair is a reported dilemma.
  (tu/with-terms [P Q]
    (let [c  (tu/tmp-ctx "Dilemma")
          f1 (list 'instantBefore P Q)
          f2 (list 'instantAfter P Q)]
      (v/assert kb (list 'genlCx c 'CxUniverse) 'CxUniverse)
      (v/assert kb f1 c)
      (v/assert kb f2 c)
      (is (every? #(v/believed? kb (v/handle-of kb % c)) [f1 f2]))
      (is (empty? (believed-defeats kb)))
      (testing "the region is reported"
        (is (seq (believed-contradictions kb)))))))

(tu/deftest-kb a-transitive-chain-answers-beside-a-contradictory-component-on-both-routes
  ;; a rule concluding `instantBefore` sends its goals down the union path, where
  ;; `TransitivePredicateProver` chains the stored facts beside the calculus.
  ;; The constraint-only reading: with the entailment on, a moment's six points are equal
  ;; to it, so an open argument enumerates the points beside the symbol.
  (tu/without-entailing
   (doseq [rule? [false true]]
     (tu/with-terms [P Q R X Y Z marker]
       (v/assert kb (list 'instantBefore P Q) C)
       (v/assert kb (list 'instantBefore Q R) C)
       (v/assert kb (list 'instantBefore X Y) C)
       (v/assert kb (list 'instantAfter X Y) C)
       (v/assert kb (list 'instantBefore Y Z) C)
       (when rule?
         (v/assert kb (list 'set/backwardRule
                            (list 'implies (list marker '?x '?y) (list 'instantBefore '?x '?y)))
                   C))
       (testing (if rule? "union path" "sole-prover path")
         (is (= (if rule? #{:rules} #{})
                (provers/shadowing-channels kb (list 'instantBefore P R) C)))
         (is (qkb/inconsistent? pt/instants kb C))
         (is (v/ask? kb (list 'instantBefore P R) C) "the chain outside the clash")
         (is (= #{{'?y Q} {'?y R}} (set (v/ask kb (list 'instantBefore P '?y) C))))
         (is (not (v/ask? kb (list 'instantBefore X Z) C)) "the chain through the clash")
         (is (not-any? #{{'?y Z}} (v/ask kb (list 'instantBefore X '?y) C))))))))

(tu/deftest-kb two-facts-about-one-pair-can-contradict-outright
  (tu/with-terms [P Q]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantAfter P Q) C)
    (is (= #{} (pt/possible-point-relations kb C P Q)))
    (is (qkb/inconsistent? pt/instants kb C))))

;; ---- open enumeration ----------------------------------------------------

(tu/deftest-kb an-open-argument-enumerates-the-entailed-instants
  ;; The constraint-only reading: with the entailment on, each instant fact mints a
  ;; (time_point …) membership and a symbol moment's six points are equal to it, so the
  ;; enumeration below would list the points too.
  (tu/without-entailing
   (tu/with-terms [P Q R]
     (v/assert kb (list 'instantBefore P Q) C)
     (v/assert kb (list 'instantBefore Q R) C)
     (testing "(instantBefore P ?y) — every instant P is entailed to precede"
       (is (= #{Q R} (set (map #(get % '?y) (v/ask kb (list 'instantBefore P '?y) C))))))
     (testing "(instantNotAfter ?x R) — every instant entailed to fall no later than R,
                R included: its denotation holds :equal, and the diagonal is :equal"
       (is (= #{P Q R} (set (map #(get % '?x) (v/ask kb (list 'instantNotAfter '?x R) C))))))
     (testing "while the strict form leaves R out"
       (is (= #{P Q} (set (map #(get % '?x) (v/ask kb (list 'instantBefore '?x R) C))))))
     (testing "both arguments open enumerates the entailed pairs, off the diagonal"
       (is (= #{[P Q] [P R] [Q R]}
              (set (map (juxt #(get % '?x) #(get % '?y))
                        (v/ask kb (list 'instantBefore '?x '?y) C))))))
     (testing "one variable twice is the diagonal, where only coincidence holds"
       (is (= #{P Q R}
              (set (map #(get % '?x) (v/ask kb (list 'instantNotAfter '?x '?x) C)))))
       (is (empty? (v/ask kb (list 'instantBefore '?x '?x) C)))
       (is (empty? (v/ask kb (list 'instantNotEqual '?x '?x) C)))))))

;; ---- context and belief --------------------------------------------------

(tu/deftest-kb the-network-follows-belief-and-visibility
  (tu/with-terms [P Q R CxInner CxOuter]
    (v/assert kb (list 'genlCx CxInner CxOuter) C)
    (v/assert kb (list 'instantBefore P Q) CxOuter)
    (v/assert kb (list 'instantBefore Q R) CxInner)
    (testing "the inner context sees both facts, so it composes the chain"
      (is (v/ask? kb (list 'instantBefore P R) CxInner)))
    (testing "the outer sees only its own, so it composes nothing"
      (is (not (v/ask? kb (list 'instantBefore P R) CxOuter))))
    (testing "retracting a link breaks the chain — the network is read, not cached"
      (v/retract! kb (v/handle-of kb (list 'instantBefore Q R) CxInner))
      (is (not (v/ask? kb (list 'instantBefore P R) CxInner))))))

;; ---- registration --------------------------------------------------------

(tu/deftest-kb the-prover-ships-opt-in
  (is (not-any? #(qkb/prover-for? :point %) provers/default-provers)
      "nothing about instants is in the default registry, so a KB pays for the network
       only once it asks for it"))

(tu/deftest-kb without-the-prover-only-the-declared-transitivity-answers
  ;; CxUniverse declares `(transitive instantBefore)`, so the default registry composes a
  ;; chain of strict orderings by walking it.  What the network adds is everything the
  ;; walk cannot reach: an ordering through an *equality*, and the derived relations that
  ;; name a disjunction of the base ones.
  (tu/with-terms [P Q R S]
    (v/assert kb (list 'instantBefore P Q) C)
    (v/assert kb (list 'instantBefore Q S) C)
    (v/assert kb (list 'instantEqual Q R) C)
    (let [without (fn [g] (provers/solve-goal-with kb provers/default-provers g C))]
      (testing "an asserted relation is retrievable as an ordinary fact"
        (is (seq (without (list 'instantBefore P Q)))))
      (testing "and a chain of strict orderings composes, the declaration being a walk"
        (is (seq (without (list 'instantBefore P S)))))
      (testing "but a chain through an equality is not a chain of edges"
        (is (empty? (without (list 'instantBefore P R)))))
      (testing "nor is a derived relation, which names a disjunction rather than an edge"
        (is (empty? (without (list 'instantNotAfter P Q)))))
      (testing "the registered prover on the very same facts answers both"
        (is (v/ask? kb (list 'instantBefore P R) C))
        (is (v/ask? kb (list 'instantNotAfter P Q) C))))))
