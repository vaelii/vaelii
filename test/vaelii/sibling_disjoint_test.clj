;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.sibling-disjoint-test
  "sibling_disjoint — a collection's genl-specializations are pairwise disjoint unless
  one is a genl of the other — and the contradiction detection it drives, through the
  same JTMS/ASP path as disjoint."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.membership :as membership]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- assert-outcome
  "`:ok`, or the `:type` of the refusal — so a case is a value rather than the
  presence or absence of a throw."
  [kb sentence context]
  (try (v/assert kb sentence context) :ok
       (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))

(tu/deftest-kb siblings-under-a-marked-parent-become-disjoint
  (let [collection (tu/tmp-type) dog (tu/tmp-type) cat (tu/tmp-type)
        muffet (tu/tmp-ind) whiskers (tu/tmp-ind)]
    (v/assert kb (list 'genl dog collection) 'CxUniverse)
    (v/assert kb (list 'genl cat collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list dog muffet) 'CxUniverse)
    (testing "two specializations of the marked parent are disjoint, no pair asserted"
      (is (v/disjoint? kb dog cat)))
    (testing "a membership that violates it is stored in a clash"
      (is (tu/stored-in-clash? kb (list cat muffet) 'CxUniverse)))
    (testing "an individual holding only one is unaffected"
      (is (v/assert kb (list cat whiskers) 'CxUniverse)))))

(tu/deftest-kb a-specialization-is-not-disjoint-from-its-supertype
  ;; the genl-relatedness exception: breed and sub_breed are both specializations of the
  ;; marked collection, but sub_breed is a subtype of breed, so the mark must not separate
  ;; them — a poodle is not disjoint from dog
  (let [collection (tu/tmp-type) breed (tu/tmp-type) sub_breed (tu/tmp-type)
        rex (tu/tmp-ind)]
    (v/assert kb (list 'genl breed collection) 'CxUniverse)
    (v/assert kb (list 'genl sub_breed breed) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (testing "a subtype is not disjoint from its own supertype"
      (is (not (v/disjoint? kb sub_breed breed)))
      (is (not (v/disjoint? kb breed sub_breed))))
    (testing "so one term can hold both"
      (v/assert kb (list breed rex) 'CxUniverse)
      (is (v/assert kb (list sub_breed rex) 'CxUniverse)))))

(tu/deftest-kb sibling-disjointness-is-inherited-through-genl
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type)
        sub_a (tu/tmp-type) sub_b (tu/tmp-type) x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'genl sub_a a) 'CxUniverse)
    (v/assert kb (list 'genl sub_b b) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (testing "subtypes of separated siblings are themselves disjoint"
      (is (v/disjoint? kb sub_a sub_b)))
    (testing "and a conflicting membership among the subtypes is stored in a clash"
      (v/assert kb (list sub_a x) 'CxUniverse)
      (is (tu/stored-in-clash? kb (list sub_b x) 'CxUniverse)))))

(deftest the-mark-reaches-back-over-memberships-stored-before-it
  ;; Both memberships are stored and believed before the mark.  The mark moves
  ;; `tax/separation-inputs`, and the sync re-reads the pair (`membership/sync-memberships`).
  ;; A default/default clash is a represented dilemma.
  (tu/with-kb [kb]
    (tu/with-terms [collection a b Muffet]
      (v/assert kb (list 'genl a collection) 'CxUniverse)
      (v/assert kb (list 'genl b collection) 'CxUniverse)
      (v/assert kb (list a Muffet) 'CxUniverse)
      (v/assert kb (list b Muffet) 'CxUniverse)
      (testing "before the mark, nothing separates them and nothing is wrong"
        (is (not (v/disjoint? kb a b)))
        (is (empty? (v/contradictions kb))))
      (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
      (testing "the mark arriving last separates the pair"
        (is (v/disjoint? kb a b)))
      (testing "and the pre-existing pair stands as a dilemma"
        (is (= [:disjoint] (mapv :kind (v/contradictions kb))))))))

(tu/deftest-kb retracting-the-mark-releases-every-pair-it-separated
  ;; the mark is the one supporter of every pair it separates
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type) x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list a x) 'CxUniverse)
    (is (v/disjoint? kb a b))
    (is (tu/stored-in-clash? kb (list b x) 'CxUniverse))
    (testing "retracting the one mark releases the separation and admits the membership"
      (v/retract! kb (v/handle-of kb (list 'sibling_disjoint collection) 'CxUniverse))
      (is (not (v/disjoint? kb a b)))
      (is (v/assert kb (list b x) 'CxUniverse)))))

(tu/deftest-kb a-genl-edge-into-a-marked-clique-reads-no-closure-of-the-parent
  ;; docs/taxonomy.md, "Disjointness", the `sibling_disjoint` entry
  (let [root (tu/tmp-type) benign (tu/tmp-type)
        spec (fn [i] (symbol (str root "_s" i)))
        add! (fn [i] (let [x (tu/tmp-ind)]
                       (v/assert kb (list benign x) 'CxUniverse)
                       (v/assert kb (list (spec i) x) 'CxUniverse)
                       (v/assert kb (list 'genl (spec i) root) 'CxUniverse)))
        asked (atom [])
        [specs specs-global] [tax/specs tax/specs-global]]
    (v/assert kb (list 'sibling_disjoint root) 'CxUniverse)
    (run! add! (range 4))
    (with-redefs [tax/specs        (fn [t c ctx] (swap! asked conj c) (specs t c ctx))
                  tax/specs-global (fn [t c] (swap! asked conj c) (specs-global t c))]
      (add! 4))
    (is (not-any? #{root} @asked))
    (is (v/disjoint? kb (spec 0) (spec 4)))))

(tu/deftest-kb the-mark-is-ill-formed-over-an-individual
  (let [fido (tu/tmp-ind)]
    (is (thrown? clojure.lang.ExceptionInfo
                 (v/assert kb (list 'sibling_disjoint fido) 'CxUniverse)))))

;;; ── context scoping: a general context may hold what a specific one forbids ──

(tu/deftest-kb a-general-context-may-hold-what-a-specific-siblingdisjoint-forbids
  ;; the mark lives in a specific context; a sibling above it that cannot see the mark is
  ;; not constrained, and the clash a general write creates for the specific context is
  ;; weighed at CxA — the only context that sees the mark and both memberships
  ;;
  ;;   CxUniverse
  ;;     └─ CxC        (t2 Pip) default, written second
  ;;          └─ CxA   (sibling_disjoint col), (t1 Pip) default   — the deciding vantage
  (tu/with-terms [CxA CxC col t1 t2 Pip]
    (v/assert kb (list 'genl t1 col) 'CxUniverse)
    (v/assert kb (list 'genl t2 col) 'CxUniverse)
    (v/assert kb (list 'genlCx CxC 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genlCx CxA CxC) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint col) CxA)      ; the mark in the specific context only
    (v/assert kb (list t1 Pip) CxA)

    (testing "the context that can see the mark separates the pair"
      (is (v/disjoint? kb t1 t2 CxA)))
    (testing "the general context cannot see the mark, so it does not"
      (is (not (v/disjoint? kb t1 t2 CxC)))
      (is (not (v/sees? kb CxC CxA))))
    (testing "the unscoped read still reports the separation the KB holds somewhere"
      (is (v/disjoint? kb t1 t2)))

    (testing "so the general context, blind to the mark, stores the conflicting membership"
      (is (= :ok (assert-outcome kb (list t2 Pip) CxC))))

    (testing "and the context that wrote the mark reads both"
      (is (= #{t1 t2} (set (v/types-of kb Pip CxA)))))

    (testing "the vantage decides the cross-context clash, so nothing reaches the ledger"
      (is (empty? (v/violations kb)))
      (let [cs (v/contradictions kb)]
        (is (= [:disjoint] (mapv :kind cs)))
        (is (= #{(list t1 Pip) (list t2 Pip)}
               (into #{} (map :sentence) (:sides (first cs)))))))

    (testing "two defaults are a dilemma, so belief is untouched"
      (is (empty? (v/conflicts kb)))
      (is (= #{t1 t2} (set (v/types-of kb Pip CxA)))))))

;;; ── siblingDisjointException: an exemption of one pair from the clique ──

(tu/deftest-kb an-exception-exempts-one-pair-and-only-that-pair
  ;; the exemption spares a,b, the mark separates every other pair, and the exception is
  ;; symmetric
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type) c (tu/tmp-type)
        pip (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'genl c collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (testing "before the exception every pair of specializations is disjoint"
      (is (v/disjoint? kb a b))
      (is (v/disjoint? kb a c)))
    (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
    (testing "the exempted pair is not separated, in either argument order"
      (is (not (v/disjoint? kb a b)))
      (is (not (v/disjoint? kb b a))))
    (testing "the mark separates every pair the exception does not name"
      (is (v/disjoint? kb a c))
      (is (v/disjoint? kb b c)))
    (testing "so one term may hold both exempted types"
      (v/assert kb (list a pip) 'CxUniverse)
      (is (v/assert kb (list b pip) 'CxUniverse)))
    (testing "but still not a non-exempted sibling"
      (is (tu/stored-in-clash? kb (list c pip) 'CxUniverse)))))

(tu/deftest-kb a-description-names-no-partner-an-exception-exempts
  ;; `describe` reads `tax/separating-partners` with no `disjoint?` test after it
  (tu/with-terms [whole aa bb cc]
    (doseq [s [aa bb cc]] (v/assert kb (list 'genl s whole) 'CxUniverse))
    (v/assert kb (list 'sibling_disjoint whole) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException aa bb) 'CxUniverse)
    (is (= [[cc] [cc]]
           (mapv #(:terms (% (v/describe kb aa 'CxUniverse))) [:disjoint :disjoint-maximal])))))

(tu/deftest-kb the-exception-canonicalizes-both-orders-to-one-handle
  ;; symmetric — as core.txt declares it — so (siblingDisjointException a b) and (… b a)
  ;; sort to one canonical sentence and share a handle (the bare test KB loads no upper
  ;; layer, so the mark is asserted here to stand in for it)
  (let [a (tu/tmp-type) b (tu/tmp-type)]
    (v/assert kb (list 'symmetric 'siblingDisjointException) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
    (is (= (v/handle-of kb (list 'siblingDisjointException a b) 'CxUniverse)
           (v/handle-of kb (list 'siblingDisjointException b a) 'CxUniverse)))))

(tu/deftest-kb an-exemption-does-not-leak-to-a-subtype
  ;; an exception on (a, b) must leave (sub_a, b) disjoint: each read tests the exact pair
  ;; drawn from the two genl closures, so nothing wider than the declared pair is spared
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type) sub_a (tu/tmp-type)
        x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'genl sub_a a) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
    (testing "the declared pair overlaps"
      (is (not (v/disjoint? kb a b))))
    (testing "a subtype of one side is still disjoint from the other"
      (is (v/disjoint? kb sub_a b))
      (is (v/disjoint? kb b sub_a)))
    (testing "and a term holding sub_a cannot also hold b"
      (v/assert kb (list sub_a x) 'CxUniverse)
      (is (tu/stored-in-clash? kb (list b x) 'CxUniverse)))))

(tu/deftest-kb an-exception-exempts-a-pair-from-every-mark-and-not-from-a-stated-disjoint
  ;; the marks are a sibling_disjoint parent, a partition (which keeps its cover), a
  ;; separating declaration and a disjoint_metatype; a stated disjoint names its pair, and the
  ;; exception lifts nothing there
  (doseq [[mark decls]
          {:sibling    (fn [w a b _] [(list 'genl a w) (list 'genl b w) (list 'sibling_disjoint w)])
           :partition  (fn [w a b _] [(list 'partition w a b)])
           :separating (fn [w a b _] [(list 'separating w a b)])
           :metatype   (fn [_ a b m] [(list m a) (list m b) (list 'disjoint_metatype m)])
           :disjoint   (fn [_ a b _] [(list 'disjoint a b)])}]
    (tu/with-terms [whole alpha beta kind_type]
      (doseq [d (decls whole alpha beta kind_type)] (v/assert kb d 'CxUniverse))
      (is (true? (v/disjoint? kb alpha beta)) (str mark ": separated before the exception"))
      (v/assert kb (list 'siblingDisjointException alpha beta) 'CxUniverse)
      (is (= (= :disjoint mark) (v/disjoint? kb alpha beta))
          (str mark (if (= :disjoint mark) ": still separated" ": exempted")))
      (when (= :partition mark)
        (is (true? (v/genl? kb alpha whole)) "the cover's part edges stand")))))

(tu/deftest-kb an-exempted-pair-of-parts-lifts-what-the-declaration-separated-below-it
  ;; a separating declaration names its parts, so the separated pair of supertypes is the exempted one; a
  ;; sibling_disjoint parent separates every pair of its specializations, so a subtype
  ;; stays separated there (an-exemption-does-not-leak-to-a-subtype)
  (tu/with-terms [whole upperA upperB subA subB]
    (v/assert kb (list 'partition whole upperA upperB) 'CxUniverse)
    (v/assert kb (list 'genl subA upperA) 'CxUniverse)
    (v/assert kb (list 'genl subB upperB) 'CxUniverse)
    (is (true? (v/disjoint? kb subA subB)))
    (v/assert kb (list 'siblingDisjointException upperA upperB) 'CxUniverse)
    (is (false? (v/disjoint? kb subA subB)))))

(tu/deftest-kb the-exemption-is-read-where-the-exception-is-seen
  (tu/with-terms [whole alpha beta CxBelow]
    (v/assert kb (list 'genlCx CxBelow 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genl alpha whole) 'CxUniverse)
    (v/assert kb (list 'genl beta whole) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint whole) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException alpha beta) CxBelow)
    (is (false? (v/disjoint? kb alpha beta CxBelow)) "spared where it is stated")
    (is (true? (v/disjoint? kb alpha beta 'CxUniverse)) "separated above it")))

(tu/deftest-kb an-exception-admits-a-membership-the-mark-would-convict
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type) x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list a x) 'CxUniverse)
    (testing "without the exception the second membership is stored in a clash"
      (is (tu/stored-in-clash? kb (list b x) 'CxUniverse)))
    (testing "with the exception standing it is admitted"
      (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
      (is (v/assert kb (list b x) 'CxUniverse))
      (is (empty? (v/violations kb))))))

(tu/deftest-kb retracting-an-ab-initio-exception-re-arms-the-clash
  ;; The exception stands before the memberships.  The nogood over the pair is placed
  ;; whatever exception is stated, and the reader reads the exception's belief
  ;; (`decide/exempt-at?`), so the retraction places nothing again.
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type) x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
    (v/assert kb (list a x) 'CxUniverse)
    (testing "with the exception standing both memberships coexist, nothing exposed"
      (is (v/assert kb (list b x) 'CxUniverse))
      (is (empty? (v/violations kb))))
    (v/retract! kb (v/handle-of kb (list 'siblingDisjointException a b) 'CxUniverse))
    (testing "retracting it re-separates the pair"
      (is (v/disjoint? kb a b)))
    (testing "and the pair stands as a dilemma"
      (is (= [:disjoint] (mapv :kind (v/contradictions kb))))
      (is (empty? (v/violations kb)) "decided, so not also filed as exposed"))
    (testing "a fresh term holding both is stored in a clash"
      (let [y (tu/tmp-ind)]
        (v/assert kb (list a y) 'CxUniverse)
        (is (tu/stored-in-clash? kb (list b y) 'CxUniverse))))))

(tu/deftest-kb an-exception-arriving-or-leaving-queues-no-membership-nogood-to-place-again
  (tu/with-terms [collection a b X]
    (doseq [s [(list 'genl a collection) (list 'genl b collection) (list 'sibling_disjoint collection)
               (list a X) (list b X)]]
      (v/assert kb s 'CxUniverse))
    (let [e      (atom nil)
          queued #(v/with-deferred-settle kb (%) (membership/moved? (decide/synced kb)))]
      (is (= [false false]
             [(queued #(reset! e (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)))
              (queued #(v/retract! kb @e))])))))

(tu/deftest-kb retracting-an-exception-over-a-nat-term-does-not-wedge-writes
  ;; An exception may name a NAT, a list and not a `Comparable`, on either side.  Retracting
  ;; one re-reads the pair it exempted, and a later write still settles.
  (let [collection (tu/tmp-type) a (tu/tmp-type) b (tu/tmp-type)
        fn-name (tu/tmp-type) nat (list fn-name a) x (tu/tmp-ind)]
    (v/assert kb (list 'genl a collection) 'CxUniverse)
    (v/assert kb (list 'genl b collection) 'CxUniverse)
    (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
    (v/assert kb (list 'siblingDisjointException nat b) 'CxUniverse)
    (testing "retracting an exception whose argument is a NAT does not throw"
      (let [h (v/handle-of kb (list 'siblingDisjointException nat b) 'CxUniverse)]
        (is (v/retract! kb h))))
    (testing "and an unrelated later write still settles"
      (is (v/assert kb (list a x) 'CxUniverse)))))

;; Both arrival orders of the exception land on one belief, and a default/default clash is
;; a represented dilemma.  Two `deftest`s, not two `with-kb` arms of one: the arms share the
;; fixture KB, so the second would read the first's contradictions.

(deftest an-exception-retracted-after-standing-ab-initio-re-arms-the-dilemma
  (tu/with-kb [kb]
    (tu/with-terms [collection a b Muffet]
      (v/assert kb (list 'genl a collection) 'CxUniverse)
      (v/assert kb (list 'genl b collection) 'CxUniverse)
      (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
      (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
      (v/assert kb (list a Muffet) 'CxUniverse)
      (v/assert kb (list b Muffet) 'CxUniverse)
      (testing "the exception spares the pair — no contradiction"
        (is (not (v/disjoint? kb a b)))
        (is (empty? (v/contradictions kb))))
      (v/retract! kb (v/handle-of kb (list 'siblingDisjointException a b) 'CxUniverse))
      (testing "retracting it re-arms the ab-initio pair as a dilemma"
        (is (v/disjoint? kb a b))
        (is (= [:disjoint] (mapv :kind (v/contradictions kb))))))))

(deftest a-sibling-separated-clash-is-exposed-where-its-mark-is-seen
  (tu/with-kb [kb]
    (tu/with-terms [collection a b Muffet CxMark]
      (v/assert kb (list 'genlCx CxMark 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genl a collection) 'CxUniverse)
      (v/assert kb (list 'genl b collection) 'CxUniverse)
      (v/assert kb (list 'sibling_disjoint collection) CxMark)
      (v/assert kb (list a Muffet) 'CxUniverse)
      (v/assert kb (list b Muffet) 'CxUniverse)
      (is (= [#{CxMark}]
             (for [c (v/exposed-clashes kb) :when (= Muffet (get-in c [:detail :term]))]
               (get-in c [:detail :visible-from])))
          "the witness rests on the mark's context"))))

(deftest an-exception-asserted-last-releases-a-standing-dilemma
  (tu/with-kb [kb]
    (tu/with-terms [collection a b Muffet]
      (v/assert kb (list 'genl a collection) 'CxUniverse)
      (v/assert kb (list 'genl b collection) 'CxUniverse)
      (v/assert kb (list 'sibling_disjoint collection) 'CxUniverse)
      (v/assert kb (list a Muffet) 'CxUniverse)
      (v/assert kb (list b Muffet) 'CxUniverse)
      (testing "the mark makes the pre-existing pair a standing dilemma"
        (is (= [:disjoint] (mapv :kind (v/contradictions kb)))))
      (v/assert kb (list 'siblingDisjointException a b) 'CxUniverse)
      (testing "the exception releases it"
        (is (not (v/disjoint? kb a b)))
        (is (empty? (v/contradictions kb)))))))

(defn- kinds-naming
  "The `:kind`s of the contradictions `cs` with a side whose argument is `x`."
  [cs x]
  (vec (for [c cs :when (some #(= x (second (:sentence %))) (:sides c))] (:kind c))))

(defn- assert-separation
  "Assert the separation `mark` over `aa` and `bb` under `whole` in CxUniverse: a
  `sibling_disjoint` parent of both, or a `partition` of `whole` into the two."
  [kb mark whole aa bb]
  (doseq [d (if (= :sibling mark)
              [(list 'genl aa whole) (list 'genl bb whole) (list 'sibling_disjoint whole)]
              [(list 'partition whole aa bb)])]
    (v/assert kb d 'CxUniverse {:strength :monotonic})))

(defn- exposed-at
  "The `:visible-from` contexts of the clash `exposed-clashes` reads over the term `x`, or
  nil."
  [kb x]
  (some->> (v/exposed-clashes kb)
           (some #(when (= x (get-in % [:detail :term])) %))
           :detail :visible-from))

(defn- denied-exception-reads
  "Under the separation `mark` over `aa` and `bb` in CxUniverse, the writes `order` names:
  two `:default` memberships of one term, a `:default` exception over the pair and its
  `:monotonic` denial, in CxUniverse or, `below?`, in a context under it.  Returns
  `[disjoint? exposed? contradictions at-CxUniverse at-denial]`, `disjoint?` and
  `at-denial` read at the denial's context, read with the denial standing, then read again
  after retracting it.  `exposed?` is whether `exposed-clashes` reads the clash at the
  denial's context alone, nil when it reads none."
  [kb mark below? order]
  (tu/with-terms [whole aa bb Xy CxA]
    (let [M    {:strength :monotonic}
          cx   (if below? CxA 'CxUniverse)
          exc  (list 'siblingDisjointException aa bb)
          read (fn []
                 [(v/disjoint? kb aa bb cx)
                  (some->> (exposed-at kb Xy) (= #{cx}))
                  (kinds-naming (v/contradictions kb) Xy)
                  (kinds-naming (v/contradictions kb 'CxUniverse) Xy)
                  (kinds-naming (v/contradictions kb cx) Xy)])]
      (when below? (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse M))
      (assert-separation kb mark whole aa bb)
      (doseq [step order]
        (case step
          :members   (do (v/assert kb (list aa Xy) 'CxUniverse)
                         (v/assert kb (list bb Xy) 'CxUniverse))
          :exception (v/assert kb exc 'CxUniverse)
          :denial    (v/assert kb (list 'not exc) cx M)))
      (let [denied (read)]
        (v/retract! kb (v/handle-of kb (list 'not exc) cx))
        [denied (read)]))))

(defn- defeated-then-exempt
  "`denied-exception-reads` when the denial defeats the exception at the readers that see
  it.  They read the two memberships as a dilemma, and `exposed-clashes` reads the clash at
  the denial's context.  Retracting the denial leaves the exception believed, so the pair
  is exempt again.  A denial `below?` CxUniverse leaves CxUniverse exempt."
  [below?]
  [(if below?
     [true true [] [] [:disjoint]]
     [true true [:disjoint] [:disjoint] [:disjoint]])
   [false nil [] [] []]])

(def ^:private exempt-on-arrival
  "The order whose exception is believed when the memberships arrive.  Their nogood is
  placed regardless, and the denial after them exposes it."
  [:exception :members :denial])

(tu/deftest-kb an-exception-exempts-its-pair-only-while-believed
  (doseq [mark   [:sibling :partition]
          below? [false true]
          order  (remove #{exempt-on-arrival} (tu/permutations [:members :exception :denial]))]
    (is (= (defeated-then-exempt below?) (denied-exception-reads kb mark below? order))
        (str mark " " below? " " (vec order)))))

(tu/deftest-kb a-denial-after-the-memberships-defeats-an-exception-stated-before-them
  (doseq [mark [:sibling :partition] below? [false true]]
    (is (= (defeated-then-exempt below?) (denied-exception-reads kb mark below? exempt-on-arrival))
        (str mark " " below?))))

(tu/deftest-kb an-orthogonal-clash-is-read-below-a-denial-of-the-exception-it-was-placed-beside
  (doseq [exception-first? [true false]]
    (tu/with-terms [whole aa bb CxA]
      (let [M     {:strength :monotonic}
            exc   (list 'siblingDisjointException aa bb)
            orth  (list 'orthogonal aa bb)
            kinds (fn [cx] (into #{} (comp (filter #(some (fn [s] (= aa (second (:sentence s)))) (:sides %)))
                                           (map :kind))
                                 (v/contradictions kb cx)))
            read  #(mapv kinds [CxA 'CxUniverse])]
        (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse M)
        (doseq [s [(list 'genl aa whole) (list 'genl bb whole)]] (v/assert kb s 'CxUniverse M))
        (v/assert kb (list 'sibling_disjoint whole) 'CxUniverse)
        (doseq [s (if exception-first? [exc orth] [orth exc])] (v/assert kb s 'CxUniverse))
        (let [exempt (read)
              d      (v/assert kb (list 'not exc) CxA M)
              denied (read)]
          (v/retract! kb d)
          (is (= [[#{} #{}] [#{:orthogonal} #{}] [#{} #{}]] [exempt denied (read)])
              (str "exception " (if exception-first? "before" "after") " the orthogonal")))))))

(tu/deftest-kb a-denial-below-one-membership-exposes-the-clash-only-where-both-are-seen
  (doseq [mark [:sibling :partition] below? [false true]]
    (tu/with-terms [whole aa bb Xy CxM CxN CxDenial CxBoth CxBelow]
      (let [M   {:strength :monotonic}
            exc (list 'siblingDisjointException aa bb)]
        (doseq [[c up] (cond-> [[CxM 'CxUniverse] [CxN 'CxUniverse] [CxDenial CxM]
                                [CxBoth CxM] [CxBoth CxN]]
                         below? (into [[CxBelow CxBoth] [CxBelow CxDenial]]))]
          (v/assert kb (list 'genlCx c up) 'CxUniverse M))
        (assert-separation kb mark whole aa bb)
        (v/assert kb (list aa Xy) CxM)
        (v/assert kb (list bb Xy) CxN)
        (v/assert kb exc 'CxUniverse)
        (v/assert kb (list 'not exc) CxDenial M)
        (is (= (when below? #{CxBelow}) (exposed-at kb Xy)) (str mark " " below?))
        (v/retract! kb (v/handle-of kb (list 'not exc) CxDenial))
        (is (nil? (exposed-at kb Xy)) (str mark " " below? " after the retraction"))))))

(tu/deftest-kb the-exception-is-well-formedness-checked
  (let [a (tu/tmp-type) Fido (tu/tmp-ind)]
    (testing "an individual argument is refused on either side"
      (is (= :not-well-formed (assert-outcome kb (list 'siblingDisjointException Fido a) 'CxUniverse)))
      (is (= :not-well-formed (assert-outcome kb (list 'siblingDisjointException a Fido) 'CxUniverse))))
    (testing "the wrong arity is refused"
      (is (= :not-well-formed (assert-outcome kb (list 'siblingDisjointException a a a) 'CxUniverse))))
    (testing "a self-pair is not refused: a type subsumes itself, so it is the related-types
              family's clash of the entailed orthogonal (orthogonal_test), not a malformed
              sentence"
      (is (= :ok (assert-outcome kb (list 'siblingDisjointException a a) 'CxUniverse))))))
