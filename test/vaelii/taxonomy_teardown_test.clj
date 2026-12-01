;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.taxonomy-teardown-test
  "Retracting a taxonomy declaration tears its cache entry down through
  `special/disintegrate-sentex!`, and an entry survives losing one of several
  supporters.  The neutral fixture compares sentex and justification counts only, so it
  misses a leaked taxonomy entry.  Belief is `taxonomy_belief_test`'s."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

;; ---- the cache follows retraction ---------------------------------------

(tu/deftest-kb retracting-a-disjoint-declaration-releases-the-pair
  (tu/with-terms [dog cat Felix]
    ;; one context: the disjointness check is scoped, and this KB is fresh
    (let [h (v/assert kb (list 'disjoint dog cat) 'CxNaturalWorld)]
      (is (v/disjoint? kb dog cat))
      (testing "while it stands, the conflicting membership is a clash"
        (v/assert kb (list cat Felix) 'CxNaturalWorld)
        (is (tu/stored-in-clash? kb (list dog Felix) 'CxNaturalWorld)))
      (v/retract! kb h)
      (testing "retracting it releases the pair rather than leaving a stale entry"
        (is (not (v/disjoint? kb dog cat))
            "a stale disjoint pair would convict legitimate memberships forever")
        (is (empty? (v/contradictions kb)))))))

(tu/deftest-kb retracting-a-predicate-property-unmarks-it
  (tu/with-terms [tangiblePartOf siblingOf sameAs marriedTo]
    (let [ht (v/assert kb (list 'transitive tangiblePartOf)  'CxUniverse)
          hs (v/assert kb (list 'symmetric siblingOf) 'CxUniverse)
          hr (v/assert kb (list 'reflexive sameAs)    'CxUniverse)
          hf (v/assert kb (list 'functional marriedTo) 'CxUniverse)]
      (is (v/has-prop? kb :transitive tangiblePartOf))
      (is (v/has-prop? kb :symmetric siblingOf))
      (is (v/has-prop? kb :reflexive sameAs))
      (is (v/has-prop? kb :functional marriedTo))
      (run! #(v/retract! kb %) [ht hs hr hf])
      (testing "each property is released when the sentex declaring it goes"
        (is (not (v/has-prop? kb :transitive tangiblePartOf)))
        (is (not (v/has-prop? kb :symmetric siblingOf)))
        (is (not (v/has-prop? kb :reflexive sameAs)))
        (is (not (v/has-prop? kb :functional marriedTo)))))))

(tu/deftest-kb retracting-an-inverse-declaration-releases-both-directions
  (tu/with-terms [parentOf childOf Tom Bob]
    (let [h (v/assert kb (list 'inverse parentOf childOf) 'CxUniverse)]
      (v/assert kb (list parentOf Tom Bob) 'CxUniverse)
      (is (= childOf (v/inverse-of kb parentOf)))
      (is (v/ask? kb (list childOf Bob Tom) 'CxUniverse)
          "the inverse goal is answerable while the declaration stands")
      (v/retract! kb h)
      (testing "the declaration going takes the inverse reasoning with it"
        (is (nil? (v/inverse-of kb parentOf)))
        (is (not (v/ask? kb (list childOf Bob Tom) 'CxUniverse)))))))

(tu/deftest-kb retracting-a-disjoint-metatype-releases-every-pair-it-separated
  (tu/with-terms [animal_species dog cat fish]
    (v/assert kb (list animal_species dog) 'CxUniverse)
    (v/assert kb (list animal_species cat) 'CxUniverse)
    (let [h (v/assert kb (list 'disjoint_metatype animal_species) 'CxUniverse)]
      (is (v/disjoint? kb dog cat) "members of a disjoint metatype are pairwise disjoint")
      (v/retract! kb h)
      (testing "retracting the metatype releases the pairs it separated"
        (is (not (v/disjoint? kb dog cat))))
      (testing "and it no longer separates a member added afterwards"
        (v/assert kb (list animal_species fish) 'CxUniverse)
        (is (not (v/disjoint? kb dog fish)))))))

(tu/deftest-kb retracting-one-member-releases-only-that-members-pairs
  (tu/with-terms [animal_species dog cat fish]
    (v/assert kb (list 'disjoint_metatype animal_species) 'CxUniverse)
    (v/assert kb (list animal_species dog) 'CxUniverse)
    (let [hc (v/assert kb (list animal_species cat) 'CxUniverse)]
      (v/assert kb (list animal_species fish) 'CxUniverse)
      (is (v/disjoint? kb dog cat))
      (is (v/disjoint? kb dog fish))
      (v/retract! kb hc)
      (testing "the departed member is no longer disjoint from anyone"
        (is (not (v/disjoint? kb dog cat)))
        (is (not (v/disjoint? kb cat fish))))
      (testing "while the members that remain still separate each other"
        (is (v/disjoint? kb dog fish))))))

(tu/deftest-kb a-metatype-separates-members-without-storing-a-clique
  (tu/with-terms [animal_species dog cat fish bird]
    (v/assert kb (list 'disjoint_metatype animal_species) 'CxUniverse)
    (let [before (count (tu/sentex-ids kb))]
      (doseq [t [dog cat fish bird]]
        (v/assert kb (list animal_species t) 'CxUniverse))
      (testing "four members are pairwise disjoint"
        (is (v/disjoint? kb dog cat))
        (is (v/disjoint? kb fish bird))
        (is (v/disjoint? kb cat bird)))
      (testing "and cost exactly four sentexes, not four plus six"
        (is (= (+ before 4) (count (tu/sentex-ids kb)))))
      (testing "no (disjoint ..) sentex was invented"
        (is (empty? (v/sentexes-matching kb (list 'disjoint '?a '?b) '?ctx)))))))

;; ---- two supporters, one retraction ------------------------------------

(tu/deftest-kb genl-survives-losing-one-of-two-supporting-sentexes
  (tu/with-terms [dog animal CxAlpha]
    (v/assert kb (list 'genlCx CxAlpha 'CxUniverse) 'CxUniverse)
    (let [h1 (v/assert kb (list 'genl dog animal) 'CxUniverse)
          _  (v/assert kb (list 'genl dog animal) CxAlpha)]
      (is (v/genl? kb dog animal))
      (v/retract! kb h1)
      (testing "the edge is still asserted elsewhere, so the closure keeps it"
        (is (v/genl? kb dog animal)
            "genl is belief-tracked: one supporter going does not drop the edge")))))

(tu/deftest-kb a-doubly-asserted-disjoint-pair-tracks-its-supporters
  (tu/with-terms [dog cat Felix CxAlpha]
    (v/assert kb (list 'genlCx CxAlpha 'CxUniverse) 'CxUniverse)
    (let [h1 (v/assert kb (list 'disjoint dog cat) 'CxUniverse)
          h2 (v/assert kb (list 'disjoint dog cat) CxAlpha)]
      (is (v/disjoint? kb dog cat))
      (when (not= h1 h2)                    ; two contexts, so two distinct sentexes
        (v/retract! kb h1)
        (testing "the surviving declaration still holds the pair disjoint"
          (is (v/disjoint? kb dog cat)
              "one of two supporters was retracted; the other still asserts the pair"))))))
