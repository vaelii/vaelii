;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.chain-fast-paths-test
  "The placement fast paths against their reference paths (`observe/*chain-fast-paths*`):
  the same knowledge chained under both bindings reaches the identical fixpoint,
  compared on content, never on handles.  This covers three of the switch's four paths;
  the reach memo's answers are `jtms_locality_test`'s.  The load is a miniature join
  pyramid that exercises a conclusion re-derived through several witnesses, firings
  whose ingredients sit in one context and in two, and placements at more than one
  depth.  See docs/inference.md, \"What a run pays per witness\"."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.core :as v]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(defn- fixpoint-content
  "The KB's whole derived state, handle-free and sorted: every stored sentex as
  [sentence context strength believed?], every justification with its
  consequence, informant and antecedents mapped from handles to [sentence context]."
  [kb]
  (let [recs (:records kb)
        tms  (reasoning/tms kb)
        sent (fn [h] (let [s (p/get-sentex recs h)] [(:sentence s) (:context s)]))]
    {:sentexes
     (sort-by pr-str
              (map (fn [id]
                     (let [s (p/get-sentex recs id)]
                       [(:sentence s) (:context s) (:strength s)
                        (boolean (jtms/in? tms id))]))
                   (p/sentex-ids recs)))
     :justifications
     (sort-by pr-str
              (map (fn [j]
                     [(sent (:consequence j))
                      (if (integer? (:informant j)) (sent (:informant j)) (:informant j))
                      (set (map sent (:antecedents j)))
                      (:strength j)])
                   (jtms/justifications tms)))}))

(deftest the-fast-paths-and-the-reference-derive-the-identical-fixpoint
  (tu/with-terms [pa qa ra sa CxTopStory CxSubStory X Y Z1 Z2 Z3 W]
    (let [load! (fn [kb]
                  ;; the sub-context sees the top one, so a firing whose ingredients
                  ;; span both takes the general placement path while an all-in-one
                  ;; firing takes the single-context fast exit
                  (v/assert kb (list 'genlCx CxSubStory CxTopStory)
                            'CxUniverse {:strength :monotonic})
                  (v/assert kb (tu/fwd [(list pa '?x '?z) (list qa '?z '?y)]
                                       (list ra '?x '?y))
                            CxTopStory {:chain? false})
                  (v/assert kb (tu/fwd [(list ra '?x '?y) (list qa '?y '?w)]
                                       (list sa '?x '?w))
                            CxTopStory {:chain? false})
                  ;; ra(X,Y) through three witnesses — pa in the top context, qa in
                  ;; the sub, so each of these firings spans the two contexts
                  (doseq [z [Z1 Z2 Z3]]
                    (v/assert kb (list pa X z) CxTopStory {:chain? false})
                    (v/assert kb (list qa z Y) CxSubStory {:chain? false}))
                  ;; a second-level firing, and a pair wholly inside the top context
                  (v/assert kb (list qa Y W) CxTopStory {:chain? false})
                  (v/assert kb (list pa Y Z3) CxTopStory {:chain? false})
                  (v/assert kb (list qa Z3 W) CxTopStory {:chain? false}))
          run   (fn [fast?]
                  (tu/with-cleared-kb [kb tu/fresh]
                    (load! kb)
                    (binding [observe/*chain-fast-paths* fast?]
                      (v/forward-chain kb {}))
                    (fixpoint-content kb)))
          fast  (run true)
          slow  (run false)]
      (testing "sentex content"
        (is (= (:sentexes fast) (:sentexes slow))))
      (testing "justification content"
        (is (= (:justifications fast) (:justifications slow))))
      (testing "the load re-derives through several witnesses"
        (is (= 3 (count (filter (fn [[[sentence _] _ _ _]]
                                  (= sentence (list ra X Y)))
                                (:justifications fast))))
            "ra(X,Y) is justified once per witness, never more")))))

;; ---- the authority memo across a canonicalization move ------------------
;; A rule concluding `(symmetric P)` moves the handle cache's key mid-fixpoint, so the
;; authority memo must follow it, or every conclusion stored before the move is stored
;; again after it.

(deftest the-authority-memo-follows-the-handle-cache-across-a-cache-key-move
  (tu/with-terms [linkOf edgeOf markOf pairOf A B CxLinks]
    (let [n         (+ kb/chain-authority-min-frontier 6)   ; a bulk frontier: the memo is armed
          pair      (fn [i] [(symbol (str A i)) (symbol (str B i))])
          handles   (fn [kb sentence]
                      (p/lookup (:index kb) (sx/path (res/kb-sentex kb sentence CxLinks))))]
      (tu/with-cleared-kb [kb tu/fresh]
        (v/assert kb (list 'genlCx CxLinks 'CxUniverse) 'CxUniverse {:strength :monotonic})
        (v/assert kb (tu/fwd [(list linkOf '?x '?y)] (list edgeOf '?x '?y)) CxLinks {:chain? false})
        (v/assert kb (tu/fwd [(list markOf '?p)] (list 'symmetric '?p)) CxLinks {:chain? false})
        (v/assert kb (list markOf pairOf) CxLinks {:chain? false})
        (doseq [i (range n)]
          (let [[a b] (pair i)]
            (v/assert kb (list linkOf a b) CxLinks {:chain? false})))
        (v/forward-chain kb {})
        (testing "the run moved the cache key: the symmetric declaration was concluded once"
          (is (= 1 (count (handles kb (list 'symmetric pairOf))))))
        (testing "one handle per conclusion, on either side of the move"
          (is (= n (count (v/sentexes-with-functor kb edgeOf)))
              "exactly one edgeOf per linkOf")
          (is (every? #(= 1 (count (handles kb (apply list edgeOf (pair %))))) (range n))
              "no conclusion is stored under two handles"))
        (testing "a believed sentence matches once"
          (is (= 1 (count (v/sentexes-matching kb (apply list edgeOf (pair 3)) CxLinks)))))))))

;; ---- the dedup index's coherence transitions ----------------------------
;; Bare TMSes, no KB: the transitions under test are jtms-internal, and handle
;; numbers can be spelled directly.  The informant 9 stands for a stored rule, so it
;; gets a node: a rule-handle informant is an antecedent of the justification it names.

(deftest a-removal-clears-a-bound-dedup-index
  (let [tms (jtms/create-tms)]
    (jtms/add-premise tms 1 :monotonic)
    (jtms/add-premise tms 2 :monotonic)
    (jtms/add-premise tms 9 :monotonic)
    (jtms/ensure-node tms 3 1)
    (jtms/with-dedup-cache tms
      (is (false? (jtms/has-justification? tms 9 [1 2] 3))
          "the first ask builds the entry, empty")
      (jtms/add-justification tms (jtms/->just 100 9 [1 2] 3 {} :monotonic))
      (is (true? (jtms/has-justification? tms 9 [1 2] 3))
          "the add extends the built entry")
      (jtms/retract! tms 1)
      (is (false? (jtms/has-justification? tms 9 [1 2] 3))
          "the retraction cleared the index, and the rebuild reads the supports that remain"))))

(deftest a-dedup-index-answers-only-its-own-tms
  ;; two TMSes allocate the same small handle numbers, so an index reused across
  ;; them would answer one's dedup question from the other's supports
  (let [t1 (jtms/create-tms)
        t2 (jtms/create-tms)]
    (doseq [t [t1 t2]]
      (jtms/add-premise t 1 :monotonic)
      (jtms/add-premise t 2 :monotonic)
      (jtms/add-premise t 9 :monotonic)
      (jtms/ensure-node t 3 1))
    (jtms/with-dedup-cache t1
      (is (false? (jtms/has-justification? t1 9 [1 2] 3))
          "t1's entry for consequence 3 is built, empty")
      (jtms/with-dedup-cache t2
        (jtms/add-justification t2 (jtms/->just 100 9 [1 2] 3 {} :monotonic))
        (is (true? (jtms/has-justification? t2 9 [1 2] 3))
            "t2's answer comes from t2's supports, not t1's cached emptiness"))
      (is (false? (jtms/has-justification? t1 9 [1 2] 3))
          "and t1's dedup cache is untouched by t2's traffic"))))
