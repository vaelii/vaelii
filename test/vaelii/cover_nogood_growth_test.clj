;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.cover-nogood-growth-test
  "The cover nogoods of a term holding one type through many memberships.  Two memberships
  of one type deny the same cover parts through the same routes, so a member set holding
  both convicts nothing a member set holding either does not, unless a
  `siblingDisjointException` exempts the type from the held one.  A held and a denied
  membership of one type can deny different parts, so a set holding those two stands.

  Every world: CxUniverse holds (partition whole open merged closed) and genl ready→open,
  all :monotonic.  X holds `whole` and `ready` in CxR and `closed` in CxC0, CxC1, …"
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.membership :as membership]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(def ^:private M {:strength :monotonic})
(def ^:private U 'CxUniverse)

(defn- declare-world! [kb whole open merged closed ready]
  (v/assert kb (list 'partition whole open merged closed) U M)
  (v/assert kb (list 'genl ready open) U M))

(defn- context! [kb c supers]
  (doseq [s supers] (v/assert kb (list 'genlCx c s) U M)))

(tu/deftest-kb a-term-s-cover-nogoods-grow-with-its-memberships-and-not-with-their-pairs
  (testing "each closed membership joins the ready one in the same number of nogoods, so
            doubling the closed memberships doubles the nogoods"
    (tu/with-terms [whole open merged closed ready X CxR]
      (declare-world! kb whole open merged closed ready)
      (context! kb CxR [U])
      (v/assert kb (list whole X) CxR)
      (v/assert kb (list ready X) CxR)
      (let [cxs   (mapv #(symbol (str "CxGrowthClosed" %)) (range 8))
            count-at (fn [from to]
                       (doseq [c (subvec cxs from to)]
                         (context! kb c [U])
                         (v/assert kb (list closed X) c))
                       (count (membership/nogoods-of (decide/synced kb) X)))
            two   (count-at 0 2)
            four  (count-at 2 4)
            eight (count-at 4 8)]
        (is (pos? two))
        (is (= [(* 2 two) (* 4 two)] [four eight]))))))

(tu/deftest-kb no-membership-nogood-holds-two-memberships-of-one-type
  (tu/with-terms [whole open merged closed ready X CxR CxA CxB]
    (declare-world! kb whole open merged closed ready)
    (doseq [c [CxR CxA CxB]] (context! kb c [U]))
    (v/assert kb (list ready X) CxR)
    (v/assert kb (list whole X) CxR)
    (doseq [c [CxA CxB]] (v/assert kb (list closed X) c))
    (let [ngs   (membership/nogoods-of (decide/synced kb) X)
          types (fn [ng] (map #(first (:sentence (v/sentex kb %))) (:members ng)))]
      (is (seq ngs))
      (is (every? #(apply distinct? (types %)) ngs)))))

(tu/deftest-kb a-conflict-stands-while-either-of-two-memberships-of-one-type-does
  ;; CxAll under CxR, CxA and CxB
  (testing "withdrawing one closed membership leaves the conflict through the other;
            withdrawing the other clears it, in either order"
    (doseq [first-out [0 1]]
      (tu/with-terms [whole open merged closed ready X CxR CxA CxB CxAll]
        (declare-world! kb whole open merged closed ready)
        (doseq [c [CxR CxA CxB]] (context! kb c [U]))
        (context! kb CxAll [CxR CxA CxB])
        (let [hr  (v/assert kb (list ready X) CxR M)
              hs  (mapv #(v/assert kb (list closed X) %) [CxA CxB])
              out (hs first-out)
              in  (hs (- 1 first-out))
              seen #(mapv (fn [h] (boolean (v/believed? kb h CxAll))) %)]
          (is (= [true false false] (seen [hr out in])) "the monotonic ready membership wins over both")
          (v/retract! kb out)
          (is (= [true false] (seen [hr in])) "the conflict stands through the other")
          (v/retract! kb hr)
          (is (= [true] (seen [in])) "with no ready membership, the closed one is believed")
          (let [hr2 (v/assert kb (list ready X) CxR M)]
            (is (= [true false] (seen [hr2 in])) "and it returns when ready is restored")
            (v/retract! kb in)
            (is (= [true] (seen [hr2])))
            (is (empty? (membership/nogoods-of (decide/synced kb) X)))))))))

;; CxUniverse: (covering whole p1 p2), genl p1→deny, (disjoint deny p2).  The denial of
;; `deny` denies p1 and the membership of `deny` denies p2, so refuting the cover takes both.
(tu/deftest-kb a-held-and-a-denied-membership-of-one-type-refute-a-cover-together
  (doseq [order [[:held :denied :whole] [:whole :denied :held] [:denied :whole :held]]]
    (tu/with-terms [whole p1 p2 deny X CxA CxB CxW CxAll]
      (doseq [s [(list 'covering whole p1 p2) (list 'genl p1 deny) (list 'disjoint deny p2)]]
        (v/assert kb s U M))
      (doseq [c [CxA CxB CxW]] (context! kb c [U]))
      (context! kb CxAll [CxA CxB CxW])
      (let [put {:held   #(v/assert kb (list deny X) CxA M)
                 :denied #(v/assert kb (list 'not (list deny X)) CxB M)
                 :whole  #(v/assert kb (list whole X) CxW)}
            hs  (into {} (for [k order] [k ((put k))]))]
        (testing (str order)
          (is (contains? (into #{} (map :members) (membership/nogoods-of (decide/synced kb) X))
                         (set (vals hs))))
          (is (false? (boolean (v/believed? kb (:whole hs) CxAll)))))))))

;; CxUniverse: (partition whole ess tee), (covering ess p1 p2), (disjoint tee p1), and with
;; `refuted?` (disjoint tee p2), all :monotonic.  X holds `ess` at :default in CxUniverse and
;; `tee` in CxA and CxB, which CxSees and CxBlind both see.  (siblingDisjointException ess tee)
;; is in CxExc, which CxSees alone sees.
(tu/deftest-kb an-exception-arriving-after-a-repeated-membership-reads-the-cover-it-refutes
  (doseq [refuted? [true false]
          order    [[:sees :blind] [:blind :sees]]]
    (tu/with-terms [whole ess tee p1 p2 X CxA CxB CxExc CxSees CxBlind]
      (doseq [s (cond-> [(list 'partition whole ess tee) (list 'covering ess p1 p2) (list 'disjoint tee p1)]
                  refuted? (conj (list 'disjoint tee p2)))]
        (v/assert kb s U M))
      (doseq [c [CxA CxB CxExc]] (context! kb c [U]))
      (context! kb CxSees [CxA CxB CxExc])
      (context! kb CxBlind [CxA CxB])
      (let [h    (v/assert kb (list ess X) U)
            _    (doseq [c [CxA CxB]] (v/assert kb (list tee X) c M))
            read (fn [] (into {} (for [r order] [r (boolean (v/believed? kb h ({:sees CxSees :blind CxBlind} r)))])))
            put! #(v/assert kb (list 'siblingDisjointException ess tee) CxExc M)
            with {:sees (not refuted?) :blind false}
            none {:sees false :blind false}]
        (testing (str "refuted? " refuted? ", read " order)
          (is (= none (read)) "the partition separates the two types at both readers")
          (let [exc (put!)]
            (is (= with (read)) "the exception holds where it is seen and the cover is not refuted")
            (v/retract! kb exc)
            (is (= none (read)) "withdrawn, it exempts nothing"))
          (put!)
          (is (= with (read)) "restored, it reads as before"))))))

;; CxAll under CxR, CxA and CxB.  `ready` ties the weaker closed membership at :default, and
;; the stronger at :monotonic.
(tu/deftest-kb withdrawing-the-stronger-of-two-memberships-of-one-type-leaves-the-weaker-in-conflict
  (doseq [order [[:ready :strong :weak] [:weak :strong :ready] [:strong :ready :weak]]
          tie   [:default :monotonic]]
    (tu/with-terms [whole open merged closed ready X CxR CxA CxB CxAll]
      (declare-world! kb whole open merged closed ready)
      (doseq [c [CxR CxA CxB]] (context! kb c [U]))
      (context! kb CxAll [CxR CxA CxB])
      (v/assert kb (list whole X) CxR M)
      (let [put {:ready  #(v/assert kb (list ready X) CxR {:strength tie})
                 :strong #(v/assert kb (list closed X) CxA M)
                 :weak   #(v/assert kb (list closed X) CxB)}
            hs  (into {} (for [k order] [k ((put k))]))
            in? (fn [h] (boolean (v/believed? kb h CxAll)))
            ;; the member sets of the reports naming `h`
            of  (fn [reports h] (into #{} (comp (map (comp set :handles)) (filter #(contains? % h))) reports))]
        (testing (str order " ready " tie)
          (v/retract! kb (:strong hs))
          (is (true? (in? (:ready hs))))
          (if (= :default tie)
            (do (is (true? (in? (:weak hs))) "a tie at :default leaves both believed")
                (is (contains? (of (v/contradictions kb) (:ready hs)) #{(:ready hs) (:weak hs)})
                    "and the contradiction names the surviving denier"))
            (is (false? (in? (:weak hs))) "a :monotonic ready membership still wins"))
          (let [strong ((:strong put))]
            (is (= (= :monotonic tie) (in? (:ready hs))) "restored, the stronger defeats a :default one")
            (is (true? (in? strong)))
            (when (= :monotonic tie)
              (is (contains? (of (v/conflicts kb) (:ready hs)) #{(:ready hs) strong})
                  "and is a hard clash with a :monotonic one"))))))))

(deftest one-overlapping-slice-conflicts-beside-one-that-only-comes-near
  ;; Slices of CxM: closed ends at 00:59:59 (near) and at 01:00:00 (over), ready starts at
  ;; 01:00:00, and `probe` is the second they share.  The probe fact names that slice, so
  ;; a context sees the overlap.
  (doseq [order [[:near :over :ready] [:over :near :ready] [:ready :near :over] [:ready :over :near]]]
    (tu/with-terms [whole open merged closed ready other X Y CxM]
      (let [kb (doto (tu/isolated-fresh) (tu/load-core!))]
        (try
          (declare-world! kb whole open merged closed ready)
          (doseq [t [whole open merged closed ready]]
            (v/assert kb (list 'time_varying_relation t) U M))
          (context! kb CxM [U])
          (let [slice (fn [a b] (list 'CxTimeFn CxM (list 'DatetimeRangeFn a b)))
                put   {:near  #(v/assert kb (list closed X) (slice "2026-12-30T00:00:00" "2026-12-30T00:59:59"))
                       :over  #(v/assert kb (list closed X) (slice "2026-12-30T00:30:00" "2026-12-30T01:00:00"))
                       :ready #(v/assert kb (list ready X) (slice "2026-12-30T01:00:00" "2026-12-30T02:00:00") M)}
                _     (v/assert kb (list whole X) CxM)
                probe (v/assert kb (list other Y) (slice "2026-12-30T01:00:00" "2026-12-30T01:00:00"))
                at    (:context (v/sentex kb probe))
                hs    (into {} (for [k order] [k ((put k))]))
                in?   (fn [h c] (boolean (v/believed? kb h c)))
                own   (fn [h] (:context (v/sentex kb h)))]
            (testing (str order)
              (is (= [true false] [(in? (:ready hs) at) (in? (:over hs) at)]) "the shared second conflicts")
              (is (true? (in? (:near hs) (own (:near hs)))) "the near slice keeps its membership")
              (is (true? (in? (:over hs) (own (:over hs)))) "and so does the overlapping one at its own slice")
              (v/retract! kb (:over hs))
              (is (true? (in? (:ready hs) at)))
              (is (empty? (filter #(some #{(:ready hs)} (:handles %)) (concat (v/conflicts kb) (v/contradictions kb))))
                  "withdrawn, the near slice alone conflicts with nothing")
              (let [again ((:over put))]
                (is (= [true false] [(in? (:ready hs) at) (in? again at)]) "restored, the conflict returns"))))
          (finally (tu/clear-kb! kb)))))))
