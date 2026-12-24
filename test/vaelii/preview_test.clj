;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.preview-test
  "`preview`: what a batch would do to the KB, without leaving it done.  A test that
  stores or derives compares `content` before and after (docs/preview.md, \"Tests\")."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [clojure.walk :as walk]
            [vaelii.core :as v]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.clashes :as clashes]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.integrate :as integrate]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.rules :as vr]
            [vaelii.impl.settle :as settle]
            [vaelii.impl.special :as special]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.violations :as viol]
            [vaelii.intersection-test :as intersection]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- content
  "The KB's live records, as the pair a preview must not move."
  [kb]
  [(tu/sentex-ids kb) (tu/justification-ids kb)])

(defn- sentences [entries] (mapv :sentence entries))

(defn- placed?
  "Is `s` a sentence a placed nogood stores?  Its `sentexHandle` arguments name the
  handles the batch allocated, which the rollback frees."
  [s]
  (contains? '#{contradicts defeat} (first s)))

;; ---- 1. the property everything rests on ---------------------------------

(tu/deftest-kb a-preview-leaves-the-kb-byte-identical
  (tu/with-terms [dog friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [before (content kb)
          _      (v/preview kb {:add [[(list dog Rex) CxStory]]})]
      (testing "same live sentexes and justifications, at the same handles"
        (is (= before (content kb))))
      (testing "and nothing the batch would have stored is findable"
        (is (nil? (v/handle-of kb (list dog Rex) CxStory)))
        (is (nil? (v/handle-of kb (list friendly Rex) CxStory)))))))

(defn- records-and-belief
  "Each live sentex's and justification's record by handle, and the believed sentexes."
  [kb]
  (let [recs (:records kb)
        hs   (tu/sentex-ids kb)]
    [(into {} (map (fn [h] [h (p/get-sentex recs h)])) hs)
     (into {} (map (fn [j] [j (p/get-justification recs j)])) (tu/justification-ids kb))
     (set (filter #(jtms/in? (reasoning/tms kb) %) hs))]))

(tu/deftest-kb a-preview-whose-settle-makes-a-tagged-rule-s-drop-leaves-the-kb-byte-identical
  ;; each kind of `intersection/drop-world`, each arrival order, each index: the facts
  ;; before the index asserted and the rest previewed.  At indexes 2 and 3 one order of
  ;; each kind previews the cover, or the :monotonic firing, over a stored firing it
  ;; outranks.
  (doseq [kind [:below :at] o [0 1] i (range 5)]
    (let [{:keys [facts orders]} (intersection/drop-world kb kind)
          order  (nth orders o)
          _      (run! #(apply v/assert kb (facts %)) (take i order))
          before (records-and-belief kb)
          r      (v/preview kb {:add (mapv facts (drop i order))})]
      (is (= before (records-and-belief kb)) (str kind " " order " previewed from " i))
      (is (= [] (:believed-removed r)) (str kind " " order " previewed from " i)))))

(tu/deftest-kb a-preview-keeps-a-justification-an-ended-except-left-beside-its-cover
  (tu/with-terms [B C]
    (let [{:keys [facts c cxs]} (intersection/cover-world kb :positive)
          [[marker] cx] (facts :d1)
          [[relTo]]     (facts :d2)
          r1 (apply v/assert kb (facts :d2))
          ex (v/assert kb (list 'except (list 'sentexHandle r1)) (:G cxs))
          _  (apply v/assert kb (facts :d1))
          _  (doseq [s [(list marker B) (list relTo 'Item B)]] (v/assert kb s cx))
          _  (v/retract! kb ex)
          h  (v/handle-of kb c cx)
          before (records-and-belief kb)
          mono {:strength :monotonic}]
      (is (= 2 (count (v/supporting-justifications kb h)))
          "the firing over A1 covers nothing while the except hides its relTo at CxG, and the except's end drops nothing")
      (v/preview kb {:add [[(list marker C) cx mono] [(list relTo 'Item C) cx mono]]})
      (is (= before (records-and-belief kb))
          "the rollback's settle makes no drop the batch owed at the conclusion"))))

;; ---- 2. what a batch would derive ----------------------------------------

(tu/deftest-kb a-batch-that-derives-reports-what-it-derives
  (tu/with-terms [dog friendly Rex CxStory]
    (let [rh     (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x))
                           CxStory {:direction :forward})
          before (content kb)
          r      (v/preview kb {:add [[(list dog Rex) CxStory]]})]
      (testing "the premise and its consequence both come back"
        (is (= [(list dog Rex) (list friendly Rex)] (sentences (:believed-added r)))))
      (testing "nothing is reported removed, refused, or dropped"
        (is (empty? (:believed-removed r)))
        (is (empty? (:refused r)))
        (is (empty? (:violations r)))
        (is (false? (:bounded? r))))
      (testing "the derived line carries the justification that made it"
        (let [j (:justification (second (:believed-added r)))]
          (is (= rh (:informant j)))
          (is (= (v/readable-sentence (v/sentex kb rh)) (:rule j)))
          (is (= [(list dog Rex)] (:antecedents j)))))
      (testing "the asserted line is a premise and needs no justification"
        (is (true? (:premise? (first (:believed-added r)))))
        (is (nil? (:justification (first (:believed-added r))))))
      (is (= before (content kb))))))

(tu/deftest-kb the-antecedents-name-the-edges-the-placement-saw-across
  (tu/with-terms [puppy dog mortal Muffet CxLow CxMid CxTop]
    (let [mid  (v/assert kb (list 'genlCx CxMid CxTop) 'CxUniverse)
          low  (list 'genlCx CxLow CxMid)
          genl (list 'genl puppy dog)
          rule (vr/rule-sentence [(list dog '?x)] (list mortal '?x))
          rh   (do (v/assert kb low 'CxUniverse)
                   (v/assert kb genl CxTop)
                   (v/assert kb rule CxLow {:direction :forward}))
          r    (v/preview kb {:add [[(list puppy Muffet) CxMid]]})]
      (testing "every edge the firing rests on, in the stored content order"
        (is (= [{:informant rh :strength :monotonic :rule (v/readable-sentence (v/sentex kb rh))
                 :antecedents [genl low (list 'genlCx CxMid CxTop) (list puppy Muffet)]}]
               (keep :justification (:believed-added r)))))
      (let [ph     (v/assert kb (list puppy Muffet) CxMid)
            ch     (v/handle-of kb (list mortal Muffet) CxLow)
            before (content kb)
            gone   (first (filter #(= ch (:handle %)) (:believed-removed (v/preview kb {:remove [mid]}))))]
        (testing "removing one edge withdraws the conclusion and names the edge missing"
          (is (= :unsupported (:reason gone)))
          (is (= [[mid]] (mapv :missing (:support (:detail gone))))))
        (is (= before (content kb)))
        (v/retract! kb ph)))))

(tu/deftest-kb two-derivations-name-the-content-least-in-either-batch-order
  (tu/with-terms [aa bb cc Rex CxStory]
    (let [ra (v/assert kb (vr/rule-sentence [(list aa '?x)] (list cc '?x)) CxStory {:direction :forward})
          _  (v/assert kb (vr/rule-sentence [(list bb '?x)] (list cc '?x)) CxStory {:direction :forward})
          j  (fn [order]
               (->> (v/preview kb {:add (mapv #(vector (list % Rex) CxStory) order)})
                    :believed-added (filter #(= (list cc Rex) (:sentence %))) first
                    :justification))]
      (doseq [order [[aa bb] [bb aa]]]
        (is (= ra (:informant (j order))) (pr-str order))))))

(tu/deftest-kb content-the-batch-would-create-is-reported-without-a-handle
  (tu/with-terms [dog Rex CxStory]
    (let [r (v/preview kb {:add [[(list dog Rex) CxStory]]})]
      (testing "a handle that no longer names anything is worse than none"
        (is (nil? (:handle (first (:believed-added r)))))))))

;; ---- 3. what a batch would take away -------------------------------------

(tu/deftest-kb a-batch-that-defeats-an-existing-belief-reports-the-removal
  (tu/with-terms [flies Tweety CxStory]
    (let [h      (v/assert kb (list flies Tweety) CxStory)
          before (content kb)
          r      (v/preview kb {:add [[(list 'not (list flies Tweety)) CxStory
                                       {:strength :monotonic}]]})]
      (testing "the defeated belief is named, with its handle — it is still stored"
        (is (= [(list flies Tweety)] (sentences (:believed-removed r))))
        (is (= h (:handle (first (:believed-removed r)))))
        (is (= :defeated (:reason (first (:believed-removed r))))))
      (testing "and the negation is what arrived, with the nogood it places"
        (is (= [(list 'not (list flies Tweety))] (remove placed? (sentences (:believed-added r)))))
        (is (= '[contradicts defeat] (map first (filter placed? (sentences (:believed-added r)))))))
      (testing "belief is unchanged afterwards — the defeat was hypothetical"
        (is (true? (v/believed? kb h))))
      (is (= before (content kb))))))

(tu/deftest-kb a-batch-whose-mark-a-reader-decides-reports-the-removal
  ;; A late `irreflexive` mark takes the `:default` self tuple OUT at its own context with
  ;; no label moving: the settle places the nogood's `defeat` (docs/nmtms.md, "The nogood
  ;; families"), and the settle's touched set names the tuple.
  (tu/with-terms [near Dora CxStory]
    (let [h      (v/assert kb (list near Dora Dora) CxStory)
          before (content kb)
          r      (v/preview kb {:add [[(list 'irreflexive near) CxStory]]})]
      (is (= [(list near Dora Dora)] (sentences (:believed-removed r))))
      (is (= h (:handle (first (:believed-removed r)))))
      (is (v/believed? kb h CxStory) "the mark was hypothetical")
      (is (= before (content kb))))))

(tu/deftest-kb previewing-a-removal-reports-what-loses-its-support
  (tu/with-terms [dog friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [h      (v/assert kb (list dog Rex) CxStory)
          ch     (v/handle-of kb (list friendly Rex) CxStory)
          before (content kb)
          r      (v/preview kb {:remove [h]})]
      (testing "the premise and everything solely resting on it"
        (is (= #{(list dog Rex) (list friendly Rex)} (set (sentences (:believed-removed r)))))
        (is (= #{h ch} (set (map :handle (:believed-removed r)))))
        (is (every? #{:unsupported} (map :reason (:believed-removed r)))))
      (testing "both are believed again afterwards, at the same handles"
        (is (true? (v/believed? kb h)))
        (is (true? (v/believed? kb ch))))
      (testing "a removal is previewed by suspending the premise, never by deleting"
        (is (= before (content kb)))))))

(tu/deftest-kb a-removal-with-another-witness-is-not-reported-removed
  (tu/with-terms [dog canine friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (v/assert kb (vr/rule-sentence [(list canine '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (v/assert kb (list dog Rex) CxStory)
    (let [h      (v/assert kb (list canine Rex) CxStory)
          before (content kb)
          r      (v/preview kb {:remove [h]})]
      (testing "the conclusion keeps its other derivation, so only the premise goes"
        (is (= [(list canine Rex)] (sentences (:believed-removed r)))))
      (is (= before (content kb))))))

(tu/deftest-kb removing-an-inert-sentex-moves-no-belief
  (tu/with-terms [note Rex CxStory]
    (let [h      (v/assert-inert kb (list note Rex) CxStory)
          before (content kb)
          r      (v/preview kb {:remove [h]})]
      (is (= [[] []] [(:believed-added r) (:believed-removed r)]))
      (is (= before (content kb)))
      (v/edit! kb {:remove [h]}))))

(tu/deftest-kb a-suspended-edge-leaves-the-closures-during-the-preview
  (tu/with-terms [puppy dog CxLow CxTop]
    (let [edge   (v/assert kb (list 'genl puppy dog) 'CxUniverse)
          cxe    (v/assert kb (list 'genlCx CxLow CxTop) 'CxUniverse)
          before (content kb)
          orig   @#'settle/drain-recheck!
          seen   (atom [])
          read   #(vector (v/believed? kb edge) (v/genl? kb puppy dog)
                          (v/believed? kb cxe) (v/sees? kb CxLow CxTop))]
      ;; read in each pass, where the passes' re-chains read the closures too
      (with-redefs-fn {#'settle/drain-recheck! (fn [k] (swap! seen conj (read)) (orig k))}
        #(v/preview kb {:remove [edge cxe]}))
      (testing "during the preview's settle the closures answer without the OUT edges"
        (is (= [false false false false] (first @seen))))
      (testing "and through them again once the rollback puts them back"
        (is (= [true true true true] (last @seen) (read))))
      (is (= before (content kb))))))

;; ---- 4. exceptions, in both directions -----------------------------------

(tu/deftest-kb previewing-the-fact-that-triggers-an-exception-reports-the-block
  (tu/with-terms [bird penguin flies Opus CxStory]
    (v/assert kb (tu/except-rule (list penguin '?b) [(list bird '?b)] (list flies '?b))
              CxStory)
    (v/assert kb (list bird Opus) CxStory)
    (let [ch     (v/handle-of kb (list flies Opus) CxStory)
          before (content kb)
          r      (v/preview kb {:add [[(list penguin Opus) CxStory]]})]
      (testing "the conclusion the exception would block"
        (is (= [(list flies Opus)] (sentences (:believed-removed r))))
        (is (= ch (:handle (first (:believed-removed r))))))
      (testing "and it is still there, at the same handle, still believed"
        (is (= ch (v/handle-of kb (list flies Opus) CxStory)))
        (is (true? (v/believed? kb ch))))
      (testing "the sweep is suppressed for the preview, so nothing was deleted"
        (is (= before (content kb)))))))

(tu/deftest-kb previewing-a-removal-that-releases-an-exception-reports-the-revival
  (tu/with-terms [bird penguin flies Opus CxStory]
    (v/assert kb (tu/except-rule (list penguin '?b) [(list bird '?b)] (list flies '?b))
              CxStory)
    (v/assert kb (list bird Opus) CxStory)
    (let [ph     (v/assert kb (list penguin Opus) CxStory {:strength :monotonic})
          _      (is (empty? (v/sentexes-matching kb (list flies Opus) CxStory))
                     "the exception holds, so there is no conclusion to start from")
          before (content kb)
          r      (v/preview kb {:remove [ph]})]
      (testing "removing the blocker would derive the conclusion again"
        (is (contains? (set (sentences (:believed-added r))) (list flies Opus))))
      (testing "the revived line is the stored conclusion, whose guard defeat the removal withdraws"
        (is (= (v/handle-of kb (list flies Opus) CxStory)
               (:handle (first (filter #(= (list flies Opus) (:sentence %))
                                       (:believed-added r)))))))
      (testing "and the rollback restores it: the exception blocks again"
        (is (empty? (v/sentexes-matching kb (list flies Opus) CxStory)))
        (is (= before (content kb)))))))

(defn- excepted-chain!
  "A forward chain of `reached` along `linkA` over `nodes`, whose start `(startp n0)` an
  `except` hides from the rule that would fire on it, so the chain is never derived.
  Returns the except's handle."
  [kb linkA reached startp nodes cx]
  (v/assert kb (vr/rule-sentence [(list linkA '?x '?y) (list reached '?x)] (list reached '?y))
            cx {:direction :forward})
  (doseq [[a b] (partition 2 1 nodes)] (v/assert kb (list linkA a b) cx))
  (let [s (v/assert kb (list startp (first nodes)) cx)
        e (v/assert kb (list 'except (list 'sentexHandle s)) cx)]
    (v/assert kb (vr/rule-sentence [(list startp '?x)] (list reached '?x)) cx {:direction :forward})
    e))

(tu/deftest-kb previewing-the-removal-of-an-except-reports-the-firings-it-releases
  (tu/with-terms [linkA reached startp N0 N1 N2 N3 CxStory]
    (let [nodes  [N0 N1 N2 N3]
          eh     (excepted-chain! kb linkA reached startp nodes CxStory)
          chain  (set (map #(list reached %) nodes))
          ;; the excepted start itself, believed again once its except goes
          added  (conj chain (list startp N0))
          tms    (reasoning/tms kb)
          labels #(into {} (map (juxt identity (partial jtms/in? tms))) (tu/sentex-ids kb))
          _      (is (every? #(nil? (v/handle-of kb % CxStory)) chain)
                     "the except refuses the firing, so the chain is not derived")
          before (content kb)
          lab0   (labels)
          r      (v/preview kb {:remove [eh]})]
      (testing "removing the except would derive the whole chain and believe its start"
        (is (= added (set (sentences (:believed-added r))))))
      (testing "and the rollback refuses the released firings again"
        (is (every? #(nil? (v/handle-of kb % CxStory)) chain))
        (is (= before (content kb)))
        (is (= lab0 (labels))))
      (testing "the removal itself reports the release the preview reported"
        (is (= added (set (sentences (:believed-added (v/edit-with-consequences! kb {:remove [eh]}))))))))))

;; ---- 5. the derivation path's own refusals -------------------------------

(tu/deftest-kb a-conclusion-the-derivation-path-would-drop-is-reported-as-a-violation
  ;; rule and fact live in island contexts with no common descendant, so the firing
  ;; completes and its conclusion has nowhere to land
  (tu/with-terms [dog barksAt Muffet CxIslandA CxIslandB]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list barksAt '?x '?x)) CxIslandA {:direction :forward})
    (let [before (content kb)
          r      (v/preview kb {:add [[(list dog Muffet) CxIslandB]]})]
      (testing "the drop is reported where a real run would report it"
        (is (= [:no-placement] (mapv :violation (:violations r))))
        (is (= [(list barksAt Muffet Muffet)] (mapv :sentence (:violations r)))))
      (testing "only the admissible half of the batch is believed"
        (is (= [(list dog Muffet)] (sentences (:believed-added r)))))
      (testing "the KB's own ledger is left as it was found"
        (is (empty? (v/violations kb))))
      (is (= before (content kb))))))

(tu/deftest-kb a-conclusion-an-argument-declaration-convicts-is-not-believed-in-a-preview
  ;; the firing stores the conclusion held OUT (docs/argtypes.md); forced to the
  ;; constraint reading, where the entailment reading mints `(person Boulder)` instead
  (tu/without-entailing
   (tu/with-terms [person rock parentOf looksLike Boulder Muffet CxStory]
     (v/assert kb (list 'genl person 'thing) CxStory)
     (v/assert kb (list 'genl rock 'thing) CxStory)
     (v/assert kb (list 'disjoint person rock) CxStory)
     (v/assert kb (list 'arg parentOf 1 person) CxStory)
     (v/assert kb (list rock Boulder) CxStory)
     (v/assert kb (vr/rule-sentence [(list looksLike '?x)] (list parentOf '?x Muffet)) CxStory {:direction :forward})
     (let [before (content kb)
           r      (v/preview kb {:add [[(list looksLike Boulder) CxStory]]})]
       (testing "only the admissible half of the batch is believed"
         (is (= [(list looksLike Boulder)] (sentences (:believed-added r)))))
       (testing "the KB's own ledger is left as it was found"
         (is (empty? (v/violations kb))))
       (is (= before (content kb)))))))

;; A calculus files its inconsistency from inside a read, on the reader's thread.  A
;; reader thread files one after the preview has taken its baseline; the rollback removes
;; what the batch filed and keeps the reader's entry.
(tu/deftest-kb a-preview-rollback-keeps-what-a-reader-filed-beside-it
  (tu/without-entailing
   (tu/with-terms [dog barksAt Muffet CxIslandA CxIslandB]
     (v/assert kb (vr/rule-sentence [(list dog '?x)] (list barksAt '?x '?x)) CxIslandA {:direction :forward})
     (let [entry  {:violation :qualitative-inconsistency :calculus :rcc8
                   :context CxIslandB :sentence nil}
           filed? (atom false)
           orig   clashes/opened
           r      (with-redefs [clashes/opened
                                (fn [& args]
                                  ;; a plain Thread, which conveys no binding, as a
                                  ;; reader's own thread does not
                                  ;; the first call is after the preview's baseline
                                  (when (compare-and-set! filed? false true)
                                    (doto (Thread. #(viol/report-without-run kb entry)) .start .join))
                                  (apply orig args))]
                    (v/preview kb {:add [[(list dog Muffet) CxIslandB]]}))]
       (is @filed? "the reader filed while the preview ran")
       (testing "the preview reports the batch's drop and not the reader's entry"
         (is (= [:no-placement] (mapv :violation (:violations r)))))
       (testing "the rollback removes the batch's entry and keeps the reader's"
         (is (= [entry] (v/violations kb))))
       (v/clear-violations! kb)))))

(tu/deftest-kb a-conclusion-the-derivation-path-would-arbitrate-is-previewed-as-a-contradiction
  ;; a disjointness clash names an opposing sentex, so the firing is placed and
  ;; arbitrated rather than dropped
  (tu/with-terms [fish mammal swims Willy CxStory]
    (v/assert kb (list 'disjoint fish mammal) CxStory)
    (v/assert kb (vr/rule-sentence [(list swims '?x)] (list fish '?x)) CxStory {:direction :forward})
    (v/assert kb (list mammal Willy) CxStory)
    (let [before (content kb)
          r      (v/preview kb {:add [[(list swims Willy) CxStory]]})]
      (testing "nothing is dropped — the conclusion is admissible, it is merely contested"
        (is (empty? (:violations r))))
      (testing "both the trigger and the contested conclusion would be believed, with the
                nogood they place"
        (is (= #{(list swims Willy) (list fish Willy)}
               (set (remove placed? (sentences (:believed-added r))))))
        (is (= '[contradicts] (map first (filter placed? (sentences (:believed-added r)))))))
      (testing "and the contradiction it would open is what the reviewer is shown"
        (is (= 1 (count (:contradictions r)))))
      (is (= before (content kb))))))

;; ---- 6. refusals -------------------------------------------------------

(tu/deftest-kb a-refused-line-is-reported-and-the-rest-of-the-batch-is-previewed
  (tu/with-terms [dog Rex CxStory]
    (let [before (content kb)
          r      (v/preview kb {:add [['(lives_in ?x ?y) CxStory]
                                      [(list dog Rex) CxStory]]})]
      (testing "the bad line is named by position, in check-edit's shape"
        (is (= [[:add 0 :naming]] (mapv (juxt :in :index :type) (:refused r)))))
      (testing "the good line is still previewed"
        (is (= [(list dog Rex)] (sentences (:believed-added r)))))
      (is (= before (content kb))))))

(tu/deftest-kb an-unknown-handle-in-remove-is-refused-not-ignored
  (let [before (content kb)
        r      (v/preview kb {:remove [999999]})]
    (is (= [[:remove 0 :unknown-handle]] (mapv (juxt :in :index :type) (:refused r))))
    (is (empty? (:believed-removed r)))
    (is (= before (content kb)))))

;; ---- 7. re-asserting what is already there -------------------------------

(tu/deftest-kb previewing-a-sentence-the-kb-already-derives-adds-nothing-and-marks-nothing
  ;; removed too, the handle the add marked is suspended as a premise, and only the audit
  ;; says it was not one
  (doseq [remove? [false true]]
    (tu/with-terms [dog friendly Rex CxStory]
      (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
      (v/assert kb (list dog Rex) CxStory)
      (let [ch     (v/handle-of kb (list friendly Rex) CxStory)
            before (content kb)
            r      (v/preview kb (cond-> {:add [[(list friendly Rex) CxStory]]}
                                   remove? (assoc :remove [ch])))]
        (testing (str "it is already believed, so the diff is empty, remove? " remove?)
          (is (empty? (:believed-added r)))
          (is (empty? (:believed-removed r))))
        (testing "and it is a derived datum again, not a premise"
          (is (false? (v/premise? kb ch))))
        (is (= before (content kb)))))))

(tu/deftest-kb previewing-a-premise-the-kb-already-holds-restores-its-strength
  (tu/with-terms [dog Rex CxStory]
    (let [h      (v/assert kb (list dog Rex) CxStory {:strength :monotonic})
          before (content kb)]
      (v/preview kb {:add [[(list dog Rex) CxStory {:strength :default}]]})
      (testing "the weaker restatement does not survive the preview"
        (is (true? (v/premise? kb h)))
        (is (= :monotonic (v/defeat-class kb h))))
      (is (= before (content kb))))))

(tu/deftest-kb previewing-a-premise-at-a-stronger-class-restores-the-weaker-one
  ;; the direction the rollback's raw `put-premise-mark` is for: `strength/max` alone
  ;; undoes a weakening, and would keep a class the batch raised.  With the handle also
  ;; removed, the suspension records the raised class, so only the audit can restore it.
  (doseq [remove? [false true]]
    (tu/with-terms [dog Rex CxStory]
      (let [h      (v/assert kb (list dog Rex) CxStory {:strength :default})
            before (content kb)]
        (is (= :default (v/defeat-class kb h))
            "the baseline the preview has to put the KB back to")
        (v/preview kb (cond-> {:add [[(list dog Rex) CxStory {:strength :monotonic}]]}
                        remove? (assoc :remove [h])))
        (testing (str "the class the preview raised is not one it may leave behind, remove? " remove?)
          (is (true? (v/premise? kb h)))
          (is (= :default (v/defeat-class kb h)))
          (is (= :default (p/premise-strength (:records kb) h)) "the record recover reads"))
        (is (= before (content kb)))))))

(tu/deftest-kb previewing-a-mirror-spelling-leaves-the-row-s-spellings-as-found
  ;; the batch folds `(sib B A)` into the stored `(sib A B)` row and records the spelling;
  ;; a rollback that kept it would split the row when the `symmetric` mark leaves
  (tu/with-terms [sib Aa Bb CxStory]
    (let [m (v/assert kb (list 'symmetric sib) CxStory)
          h (v/assert kb (list sib Aa Bb) CxStory)]
      (v/preview kb {:add [[(list sib Bb Aa) CxStory]]})
      (is (nil? (integrate/spellings kb h)))
      (v/retract! kb m)
      (is (= [(list sib Aa Bb)] (map :sentence (v/sentexes-matching kb (list sib '?p '?q) CxStory)))))))

(tu/deftest-kb previewing-a-stored-rule-for-the-forward-engine-leaves-no-forward-conclusion
  ;; The batch rewrites a backward rule's engines in place, and the forward run that starts
  ;; concludes from a rule and edges the batch did not store.  The rollback removes every
  ;; record above the batch's mark and puts the engines back.
  (tu/with-terms [edgeP pathP CxProbe]
    (v/assert kb (list 'genlCx CxProbe 'CxUniverse) 'CxUniverse)
    (doseq [[a b] (partition 2 1 (repeatedly 7 #(tu/tmp-ind "N")))]
      (v/assert kb (list edgeP a b) CxProbe))
    (let [rh     (v/assert-rule kb [(list edgeP '?x '?y)] (list pathP '?x '?y) CxProbe
                                {:direction :backward})
          before (content kb)
          r      (v/preview kb {:add [[(list 'set/forwardRule
                                             (vr/rule-sentence [(list edgeP '?x '?y)]
                                                               (list pathP '?x '?y)))
                                       CxProbe]]})]
      (is (= 6 (count (filter #(= pathP (first (:sentence %))) (:believed-added r)))))
      (is (= #{:backward} (:engines (p/get-sentex (:records kb) rh))))
      (is (zero? (v/count-with-functor kb pathP)))
      (is (= before (content kb))))))

;; ---- 8. bounds ---------------------------------------------------------

(tu/deftest-kb max-results-caps-each-half-of-the-diff-and-says-so
  (tu/with-terms [dog friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [before (content kb)
          r      (v/preview kb {:add [[(list dog Rex) CxStory]]} {:max-results 1})]
      (is (= 1 (count (:believed-added r))))
      (is (true? (:bounded? r)) "a capped answer must not read as a complete one")
      (is (= before (content kb))))))

(tu/deftest-kb an-unbounded-run-says-it-was-unbounded
  (tu/with-terms [dog Rex CxStory]
    (is (false? (:bounded? (v/preview kb {:add [[(list dog Rex) CxStory]]}))))))

(tu/deftest-kb the-cap-takes-the-content-first-entries-not-the-first-stored
  ;; The batch lists its facts in the reverse of their content order, so a handle ranking
  ;; would show the last line.  Under `*print-length*` 2 the three sentences print alike,
  ;; so only a key built with the print bounds off keeps the content order.
  (doseq [[label report] [["preview" v/preview]
                          ["edit-with-consequences!" v/edit-with-consequences!]]
          print-length   [nil 2]]
    (tu/with-terms [likes Subject CxStory]
      (let [objs (mapv #(tu/tmp-ind %) ["Alpha" "Beta" "Gamma"])
            fact (fn [o] [(list likes Subject o) CxStory])
            r    (binding [*print-length* print-length]
                   (report kb {:add (mapv fact (reverse objs))} {:max-results 1}))
            row  (str label " under *print-length* " print-length)]
        (is (= 1 (count (:believed-added r))) row)
        (is (true? (:bounded? r)) row)
        (is (= (list likes Subject (first objs)) (:sentence (first (:believed-added r))))
            row)
        (doseq [h (:added r)] (v/retract! kb h))))))

(tu/deftest-kb a-chaining-bound-that-cuts-the-answer-says-so
  (doseq [opts [{:max-derivations 1} {:max-depth 1}]]
    (tu/with-terms [a b c d Rex CxStory]
      (doseq [[x y] [[a b] [b c] [c d]]]
        (v/assert kb (vr/rule-sentence [(list x '?x)] (list y '?x)) CxStory {:direction :forward}))
      (let [before (content kb)
            r      (v/preview kb {:add [[(list a Rex) CxStory]]} opts)]
        (is (= [(list a Rex) (list b Rex)] (sentences (:believed-added r))) (pr-str opts))
        (is (true? (:bounded? r)) (pr-str opts))
        (is (= before (content kb)))))))

(tu/deftest-kb a-preview-whose-rollback-a-bound-stops-answers-truncated
  ;; the batch's forward hits `:max-derivations`, and the rollback's settle re-chains the
  ;; two conclusions the `asleep` adds blocked; the wall clock stops that settle at once.
  ;; The audit and the record removal run outside the bound, so no sentence the batch
  ;; asserted survives.
  (tu/with-terms [dog friendly asleep Rex Fido Spot CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x))
              CxStory {:direction :forward})
    (v/assert kb (list dog Rex) CxStory)
    (v/assert kb (list dog Fido) CxStory)
    (let [blocker (v/assert kb (list asleep Rex) CxStory)
          before  (content kb)
          r       (v/preview kb {:add [[(list dog Spot) CxStory]] :remove [blocker]}
                             {:max-derivations 1 :rollback-max-ms 0})]
      (is (true? (:bounded? r)) "the forward's cap cut it")
      (is (true? (:rollback-truncated r)) "and the rollback's wall clock cut its settle")
      (is (nil? (v/handle-of kb (list dog Spot) CxStory)) "the batch's add is gone")
      (is (= before (content kb))))))

(tu/deftest-kb a-rollback-that-cannot-put-the-batch-back-is-refused
  ;; the rollback's settle throws, which is the failure the batch's own records cannot
  ;; repair; the preview refuses rather than answering over a half-rolled-back store
  (tu/with-terms [dog Rex CxStory]
    (let [real  settle/settle
          calls (atom 0)]
      (with-redefs [settle/settle (fn [kb]
                                    (if (= 1 (swap! calls inc))
                                      (real kb)
                                      (throw (ex-info "staged rollback fault"
                                                      {:type :internal-error}))))]
        (let [e (try (v/preview kb {:add [[(list dog Rex) CxStory]]} {:max-derivations 100})
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :rollback-failed (:type (ex-data e))))
          (is (some? (ex-cause e))))))))

(tu/deftest-kb a-rollback-wall-clock-outside-its-domain-is-refused
  (tu/with-terms [dog Rex CxStory]
    (doseq [bad ["soon" -1 :never]]
      (let [e (is (thrown? clojure.lang.ExceptionInfo
                           (v/preview kb {:add [[(list dog Rex) CxStory]]}
                                      {:rollback-max-ms bad})))]
        (is (= :unknown-option (:type (ex-data e))) (pr-str bad))
        (is (= :bad-value (:mismatch (ex-data e))) (pr-str bad))
        (is (= :rollback-max-ms (:option (ex-data e))) (pr-str bad))))))

;; ---- 9. an empty batch --------------------------------------------------

(tu/deftest-kb an-empty-batch-previews-nothing-and-moves-nothing
  (let [before (content kb)
        r      (v/preview kb {})]
    (is (= {:believed-added [] :believed-removed [] :refused [] :violations []
            :contradictions [] :bounded? false :rollback-truncated false
            :owed-releases 0 :release-path :deferred}
           r))
    (is (= before (content kb)))))

;; ---- 10. the mixed batch -----------------------------------------------

(tu/deftest-kb adds-land-before-removes-in-a-preview-as-they-do-in-an-edit
  (tu/with-terms [dog canine friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (v/assert kb (vr/rule-sentence [(list canine '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [h      (v/assert kb (list dog Rex) CxStory)
          ch     (v/handle-of kb (list friendly Rex) CxStory)
          before (content kb)
          r      (v/preview kb {:add    [[(list canine Rex) CxStory]]
                                :remove [h]})]
      (testing "the added premise re-derives what the removed one was supporting"
        (is (= #{(list canine Rex)} (set (sentences (:believed-added r)))))
        (is (= [(list dog Rex)] (sentences (:believed-removed r))))
        (is (not (contains? (set (map :handle (:believed-removed r))) ch))
            "the conclusion keeps a witness through the batch and never flickers out"))
      (is (= before (content kb))))))

;; ---- 11. the oracle: does the preview predict the edit? ------------------
;; Compared by sentence: created and re-derived content lands on a fresh handle.

(defn- believed-sentences
  "Every datum its own context believes as `{handle sentence}`, read off the whole network
  rather than a region, so the oracle shares no code with `preview`."
  [kb]
  (into {} (comp (filter #(v/believed? kb %)) (map (fn [h] [h (v/readable-sentence (v/sentex kb h))])))
        (jtms/in-datums (reasoning/tms kb))))

(defn- diff-key
  "A sentence as the oracle compares it: a placed nogood's by its functor (`placed?`), and
  any other with each `(sentexHandle n)` term read as `sentexHandle`, since the handles a
  preview allocates are freed by its rollback."
  [x]
  (if (placed? x)
    (first x)
    (walk/postwalk #(if (v/handle-id %) 'sentexHandle %) x)))

(defn- edit-diff
  "The belief diff a real `edit` of `batch` produces, as `{:added #{S} :removed #{S}}`."
  [kb batch]
  (let [before (believed-sentences kb)]
    (v/edit! kb batch)
    (let [after (believed-sentences kb)
          s     #(set (map diff-key (vals %)))]
      {:added   (s (apply dissoc after (keys before)))
       :removed (s (apply dissoc before (keys after)))})))

(defn- preview-diff
  "The sentences `r` adds and removes, each placed nogood's by its functor (`placed?`)."
  [r]
  (let [s #(set (map diff-key (sentences %)))]
    {:added (s (:believed-added r)) :removed (s (:believed-removed r))}))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-derives
  (tu/with-terms [dog friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [batch {:add [[(list dog Rex) CxStory]]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-defeats
  (tu/with-terms [flies Tweety CxStory]
    (v/assert kb (list flies Tweety) CxStory)
    (let [batch {:add [[(list 'not (list flies Tweety)) CxStory
                        {:strength :monotonic}]]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-blocks-a-conclusion
  (tu/with-terms [bird penguin flies Opus CxStory]
    (v/assert kb (tu/except-rule (list penguin '?b) [(list bird '?b)] (list flies '?b))
              CxStory)
    (v/assert kb (list bird Opus) CxStory)
    (let [batch {:add [[(list penguin Opus) CxStory]]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-makes-a-tagged-rule-s-drop-below-a-cover
  (let [{:keys [facts c cxs]} (intersection/drop-world kb :below)
        _     (run! #(apply v/assert kb (facts %)) [:d3 :f])
        batch {:add (mapv facts [:d1 :d2])}
        r     (v/preview kb batch)]
    (is (some? (v/handle-of kb c (:G cxs))))
    (is (= (preview-diff r) (preview-diff (v/edit-with-consequences! kb batch))))
    (is (= [] (:believed-removed r)))
    (is (nil? (v/handle-of kb c (:G cxs))) "the edit's drop deletes the conclusion at CxG")
    (is (v/ask? kb c (:G cxs)) "CxG believes the conclusion through CxD")))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-removes-a-premise
  (tu/with-terms [dog friendly Rex CxStory]
    (v/assert kb (vr/rule-sentence [(list dog '?x)] (list friendly '?x)) CxStory {:direction :forward})
    (let [h     (v/assert kb (list dog Rex) CxStory)
          batch {:remove [h]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-releases-an-exception
  (tu/with-terms [bird penguin flies Opus CxStory]
    (v/assert kb (tu/except-rule (list penguin '?b) [(list bird '?b)] (list flies '?b))
              CxStory)
    (v/assert kb (list bird Opus) CxStory)
    (let [ph    (v/assert kb (list penguin Opus) CxStory)
          batch {:remove [ph]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-removes-an-except
  (tu/with-terms [linkA reached startp N0 N1 N2 N3 CxStory]
    (let [batch {:remove [(excepted-chain! kb linkA reached startp [N0 N1 N2 N3] CxStory)]}]
      (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-the-batch-excepts-a-default-blocker
  ;; the blocker is `:default`, so the firing is stored with a guard defeat; the except
  ;; is read in CxStory, or in CxLow below it
  (doseq [low? [false true]]
    (tu/with-terms [bird penguin flies Opus CxStory CxLow]
      (v/assert kb (tu/except-rule (list penguin '?b) [(list bird '?b)] (list flies '?b)) CxStory)
      (v/assert kb (list bird Opus) CxStory {:strength :monotonic})
      (v/assert kb (list 'genlCx CxLow CxStory) 'CxUniverse {:strength :monotonic})
      (let [ph    (v/assert kb (list penguin Opus) CxStory)
            batch {:add [[(list 'except (list 'sentexHandle ph)) (if low? CxLow CxStory)]]}]
        (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch)) (str "low? " low?))))))

(tu/deftest-kb a-preview-predicts-the-edit-when-one-of-two-guards-of-a-defeat-leaves
  ;; one rule in CxTop and one in CxMid each carry an `exceptWhen` in their own context,
  ;; and the `:default` blocker in CxLow below both stores one guard defeat of
  ;; `(glides B)` with a guard justification per firing; removing the CxTop exception
  ;; leaves the defeat IN and releases the CxTop firing
  (tu/with-terms [fish mammal glides B CxTop CxMid CxLow]
    (let [m    {:strength :monotonic}
          rule (list 'set/forwardRule (list 'implies (list fish '?x) (list glides '?x)))
          e    (list 'exceptWhen (list mammal '?x) rule)]
      (v/assert kb (list 'genlCx CxMid CxTop) 'CxUniverse m)
      (v/assert kb (list 'genlCx CxLow CxMid) 'CxUniverse m)
      (v/assert kb rule CxTop m)
      (v/assert kb rule CxMid)
      (v/assert kb (list fish B) CxLow)
      (v/assert kb (list mammal B) CxLow)
      (let [top   (v/assert kb e CxTop)
            _     (v/assert kb e CxMid)
            g     (v/handle-of kb (list glides B) CxLow)
            batch {:remove [top]}]
        (is (= #{:guard} (set (vals (v/justification-verdicts kb g CxLow)))))
        (is (= {:added #{(list glides B)} :removed #{(list 'exceptWhen (list mammal '?var0) 'sentexHandle)}}
               (update (preview-diff (v/preview kb batch)) :removed #(into #{} (remove symbol?) %))))
        (is (= (preview-diff (v/preview kb batch)) (edit-diff kb batch)))))))

(tu/deftest-kb a-preview-that-removes-a-placed-nogoods-supporter-keeps-it-at-its-handle
  ;; the membership nogood over the two memberships is placed from the sibling_disjoint
  ;; mark.  Suspending the mark takes the placement OUT.  A rollback that dropped the
  ;; placement's record would re-derive it at a fresh handle, and the answer could not
  ;; name the removal.
  (tu/with-terms [whole_kind alpha_kind beta_kind Rex]
    (v/assert kb (list 'genl whole_kind 'thing) 'CxUniverse)
    (v/assert kb (list 'genl alpha_kind whole_kind) 'CxUniverse)
    (v/assert kb (list 'genl beta_kind whole_kind) 'CxUniverse)
    (let [mh (v/assert kb (list 'sibling_disjoint whole_kind) 'CxUniverse
                       {:strength :monotonic})]
      (v/assert kb (list alpha_kind Rex) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list beta_kind Rex) 'CxUniverse {:strength :monotonic})
      (let [ch     (->> (v/sentexes-with-functor kb 'contradicts)
                        (sort-by :context)
                        first
                        :id)
            batch  {:remove [mh]}
            before (content kb)
            r      (v/preview kb batch)
            gone   (first (filter #(= ch (:handle %)) (:believed-removed r)))]
        (testing "the batch takes the placed nogood out of belief"
          (is (some? ch))
          (is (= :unsupported (:reason gone))))
        (testing "the rollback keeps it stored at its handle"
          (is (= before (content kb)))
          (is (true? (v/believed? kb ch))))
        (testing "the preview predicts the edit"
          (is (= (preview-diff r) (edit-diff kb batch))))))))

;; ---- 12. the clash that withdraws nothing --------------------------------

(tu/deftest-kb a-batch-that-opens-a-dilemma-reports-it-rather-than-a-withdrawal
  (tu/with-terms [flies Tweety CxStory]
    (let [h      (v/assert kb (list flies Tweety) CxStory)
          before (content kb)
          r      (v/preview kb {:add [[(list 'not (list flies Tweety)) CxStory]]})]
      (testing "nothing was withdrawn, because nothing was defeated"
        (is (empty? (:believed-removed r)))
        (is (true? (v/believed? kb h))))
      (testing "but the clash the batch would open is named, with both sides"
        (is (= 1 (count (:contradictions r))))
        (is (= #{(list flies Tweety) (list 'not (list flies Tweety))}
               (set (map :sentence (:sides (first (:contradictions r))))))))
      (is (= before (content kb))))))

(tu/deftest-kb a-dilemma-the-kb-already-has-is-not-the-batch-s-doing
  (tu/with-terms [flies Tweety dog Rex CxStory]
    (v/assert kb (list flies Tweety) CxStory)
    (v/assert kb (list 'not (list flies Tweety)) CxStory)
    (is (= 1 (count (v/contradictions kb))) "the standing dilemma is the baseline")
    (let [r (v/preview kb {:add [[(list dog Rex) CxStory]]})]
      (is (empty? (:contradictions r))
          "an unrelated line is not answerable for a clash that was already there"))))

(tu/deftest-kb a-preview-reads-no-placed-nogood-outside-its-touched-set
  ;; the standing dilemmas sit in contexts the line's context does not see; an empty
  ;; batch writes nothing, so its touched set holds nothing.  A `comment` and a `seeAlso` have
  ;; a `predicates/entry` that no inference reads (`predicates/belief-free`), so their
  ;; touched set is their own handle, as the domain fact's is
  (tu/with-terms [flies dog Rex CxSide]
    (let [n     8
          birds (repeatedly n #(tu/tmp-ind "Bird"))]
      (doseq [b birds :let [c (tu/tmp-ctx "Story")]]
        (v/assert kb (list flies b) c)
        (v/assert kb (list 'not (list flies b)) c))
      (is (= n (count (v/contradictions kb))))
      (doseq [batch [{:add [[(list dog Rex) CxSide]]} {} {:add [] :remove []}
                     {:add [[(list 'comment Rex "a dog") CxSide]]}
                     {:add [[(list 'seeAlso dog flies) CxSide]]}]]
        (let [read   (atom 0)
              touched (atom 0)
              real   @#'clashes/reports-over
              opened clashes/opened
              r      (with-redefs [clashes/reports-over (fn [kb hs defeats?]
                                                          (swap! read + (count hs))
                                                          (real kb hs defeats?))
                                   clashes/opened       (fn [kb w]
                                                          (reset! touched (count w))
                                                          (opened kb w))]
                       (v/preview kb batch))]
          (is (empty? (:contradictions r)) (pr-str batch))
          (is (zero? @read) (pr-str batch))
          (is (<= @touched (count (:add batch))) (pr-str batch)))))))

(tu/deftest-kb a-preview-reads-each-placement-once-however-many-nogoods-share-a-member
  ;; n pair nogoods share the member `(ant Rex)`, which sorts first in each, and the
  ;; touched set holds all n: the reads are linear in n, where re-reading the shared member's
  ;; postings once per nogood reads n² handles
  (tu/with-terms [ant Rex CxStory]
    (let [n     24
          m     {:strength :monotonic}
          _     (v/assert kb (list ant Rex) CxStory m)
          _     (doseq [_ (range n) :let [t (tu/tmp-type "cat")]]
                  (v/assert kb (list 'disjoint ant t) CxStory m)
                  (v/assert kb (list t Rex) CxStory))
          cs    (reads/as-stored-with-functor (:index kb) 'contradicts)
          read  (atom 0)
          count! (fn [f] (fn [& args] (let [r (apply f args)] (swap! read + (count r)) r)))
          o     (with-redefs [reads/as-stored-with-term (count! reads/as-stored-with-term)
                              reads/as-stored-at-path   (count! reads/as-stored-at-path)]
                  (clashes/opened kb cs))]
      (is (= n (count cs)))
      (is (= n (count (:sentences o))))
      (is (< @read (* 4 n)) (str @read " handles read")))))

(defn- oracle-op
  "One line of a random batch or of the stream between batches, over the routes a
  reader's dilemmas read: a negation pair, two memberships of separated types and the
  separation itself, a self tuple under a mark and a predicate edge bringing a
  predicate under it, an inherited claim and the denials it convicts, a fact no
  nogood reads, a rule whose `exceptWhen` a `:default` membership blocks, and an except
  of that blocker.  `t` holds the terms and `:blocker`, the handle of a stored blocker
  of a term or nil; each line is `[sentence context opts]`."
  [^java.util.Random rng {:keys [ctxs inds blocker] :as t}]
  (let [pick #(nth % (.nextInt rng (count %)))
        x    (pick inds)
        k    (.nextInt rng 13)
        ;; the declarations monotonic, the rest a default three times in four
        opts (if (or (contains? #{4 6 8} k) (zero? (.nextInt rng 4))) {:strength :monotonic} {})]
    [(case k
       0 (list (:flies t) x)
       1 (list 'not (list (:flies t) x))
       2 (list (:fish t) x)
       3 (list (:mammal t) x)
       4 (list 'disjoint (:fish t) (:mammal t))
       5 (list (:self t) x x)
       6 (list 'genl (:sub t) (:self t))
       7 (list (:sub t) x x)
       8 (list (:carries t) (:hauler t) x)
       9 (list 'not (list (:carries t) (:cart t) x))
       10 (list (:ledger t) x x)
       11 (list 'exceptWhen (list (:mammal t) '?x)
                (list 'set/forwardRule (list 'implies (list (:fish t) '?x) (list (:glides t) '?x))))
       12 (if-let [h (blocker x)]
            (list 'except (list 'sentexHandle h))
            (list (:mammal t) x)))
     (pick ctxs)
     (if (= 12 k) {} opts)]))

(defn- with-oracle-stream
  "Build the lattice the random stream writes into, then call `(step! rng t)` up to
  `steps` times, with `seed`'s generator and the terms `oracle-op` reads, and answer the
  first non-nil answer.  `step!` asserts a line of its own and reads a batch."
  [kb seed steps step!]
  (tu/with-terms [flies fish mammal glides self sub carries hauler cart ledger
                  CxTop CxA CxB CxAB CxSide A B C]
    (let [rng  (java.util.Random. (long seed))
          ctxs [CxTop CxA CxB CxAB CxSide]
          t    {:flies flies :fish fish :mammal mammal :glides glides :self self :sub sub
                :carries carries :hauler hauler :cart cart :ledger ledger
                ;; `CxSide` sees none of the others
                :ctxs ctxs :inds [A B C]
                :blocker (fn [x] (some #(v/handle-of kb (list mammal x) %) ctxs))}
          m    {:strength :monotonic}]
      (doseq [[sub sup] [[CxA CxTop] [CxB CxTop] [CxAB CxA] [CxAB CxB]]]
        (v/assert kb (list 'genlCx sub sup) CxTop m))
      (doseq [s [(list 'irreflexive self) (list 'binary_predicate carries)
                 (list 'transitiveInArgInverse carries 1 'genl) (list 'genl hauler 'animal)
                 (list 'genl cart hauler)]]
        (v/assert kb s CxTop m))
      (some (fn [_] (step! rng t)) (range steps)))))

(defn- stream-line!
  "Assert one random line, answering `[handle sentence context]`, or nil when it is
  refused."
  [kb rng t]
  (let [[s c opts] (oracle-op rng t)
        h          (try (v/assert kb s c opts) (catch clojure.lang.ExceptionInfo _ nil))]
    (when (integer? h) [h s c])))

(defn- random-batch
  "A batch of up to two random lines, and half the time the removal of a stored handle of
  `stored`."
  [^java.util.Random rng t stored]
  {:add    (vec (repeatedly (.nextInt rng 3) #(oracle-op rng t)))
   :remove (if (and (seq stored) (zero? (.nextInt rng 2)))
             [(nth stored (.nextInt rng (count stored)))]
             [])})

(defn- opened-both
  "`preview`'s answer for `batch`, and the `:contradictions` the same preview answers
  when it reads the reports of every stored `(contradicts …)`, from one run, so both
  read the same handles."
  [kb batch]
  (let [opened   clashes/opened
        removed  clashes/standing-removed
        full     (atom nil)
        answer   (atom nil)
        r        (with-redefs [clashes/opened
                               (fn [kb touched]
                                 (reset! full (opened kb (reads/as-stored-with-functor (:index kb) 'contradicts)))
                                 (opened kb touched))
                               clashes/standing-removed
                               (fn [kb o]
                                 (reset! answer (removed kb @full))
                                 (removed kb o))]
                   (v/preview kb batch))]
    [r @answer]))

(defn- oracle-mismatch
  "The first `[step batch]` of `seed`'s stream whose preview answers `:contradictions`
  other than the full read's, or moves the KB's own, over `steps` steps, or nil."
  [kb seed steps]
  (let [stored (volatile! []) step (volatile! -1)]
    (with-oracle-stream
      kb seed steps
      (fn [rng t]
        (vswap! step inc)
        (when-let [[h] (stream-line! kb rng t)] (vswap! stored conj h))
        (let [batch    (random-batch rng t @stored)
              before   (v/contradictions kb)
              [r full] (opened-both kb batch)]
          (when-not (and (= full (:contradictions r)) (= before (v/contradictions kb)))
            [@step batch]))))))

(defn- edit-mismatch
  "The first `[step batch preview edit]` of `seed`'s stream whose preview's belief diff is
  not the diff the edit makes, over `steps` steps, or nil.  Each step asserts a line, then
  previews and applies a batch; a refusal is compared by its `:type`.  A removal names a
  line the stream asserted by its content, since an edit frees the handles it removes.
  The placed nogoods are left out of both diffs: the edit re-places one at a fresh handle,
  and `oracle-mismatch` compares the dilemmas they open."
  [kb seed steps]
  (let [stored  (volatile! []) step (volatile! -1)
        unplaced (fn [d] (if (map? d) (update-vals d #(into #{} (remove symbol?) %)) d))
        refused (fn [f] (try (unplaced (f))
                             (catch clojure.lang.ExceptionInfo e [:refused (:type (ex-data e))])))]
    (with-oracle-stream
      kb seed steps
      (fn [rng t]
        (vswap! step inc)
        (when-let [[_ s c] (stream-line! kb rng t)]
          (when-not (= 'disjoint (first s)) (vswap! stored conj [s c])))
        (let [batch (random-batch rng t (into [] (keep (fn [[s c]] (v/handle-of kb s c))) @stored))
              p     (refused #(preview-diff (v/preview kb batch)))
              e     (refused #(edit-diff kb batch))]
          (when-not (= p e) [@step batch p e]))))))

(tu/deftest-kb a-preview-opens-the-dilemmas-the-full-read-opens-over-a-random-stream
  ;; one seed of the `^:slow` sweep, so `:default` runs the harness
  (is (nil? (oracle-mismatch kb 0 25))))

(tu/deftest-kb ^:slow a-preview-opens-the-dilemmas-the-full-read-opens-over-random-streams
  (doseq [seed (range 1 9)]
    (is (nil? (oracle-mismatch kb seed 40)) (str "seed " seed))))

(tu/deftest-kb a-preview-predicts-the-edit-over-a-random-stream
  ;; one seed of the `^:slow` sweep, so `:default` runs the harness
  (is (nil? (edit-mismatch kb 0 25))))

(tu/deftest-kb ^:slow a-preview-predicts-the-edit-over-random-streams
  (doseq [seed (range 1 9)]
    (is (nil? (edit-mismatch kb seed 40)) (str "seed " seed))))

;; ---- 13. equality: the second way a belief stops being one ---------------

(tu/deftest-kb a-merge-reports-the-spelling-it-supersedes
  (tu/with-terms [barks Rex Rexy CxStory]
    (let [h      (v/assert kb (list barks Rexy) CxStory)
          before (content kb)
          r      (v/preview kb {:add [[(list 'sameAs Rex Rexy) CxStory]]})]
      (testing "the retired spelling stops being believed, and says why"
        (let [e (first (filter #(= (list barks Rexy) (:sentence %)) (:believed-removed r)))]
          (is (some? e) "the superseded spelling was not reported")
          (is (= h (:handle e)))
          (is (= :superseded (:reason e)))))
      (testing "and the restatement under the representative arrives, naming no rule"
        (let [e (first (filter #(= (list barks Rex) (:sentence %)) (:believed-added r)))]
          (is (= 'rewriteOf (:informant (:justification e))))
          (is (not (contains? (:justification e) :rule)))))
      (testing "the merge is undone: the original spelling is believed again"
        (is (true? (v/believed? kb h)))
        (is (false? (v/same-class? kb Rex Rexy))))
      (is (= before (content kb))))))

;; ---- 14. a throw during application ------------------------------------

(tu/deftest-kb a-line-that-throws-only-once-an-earlier-line-lands-is-reported-not-thrown
  ;; the second line closes a `genl` cycle with the first, which is refused
  (tu/with-terms [fish mammal CxStory]
    (let [before (content kb)
          r      (v/preview kb {:add [[(list 'genl fish mammal) CxStory]
                                      [(list 'genl mammal fish) CxStory]]})]
      (testing "the pre-flight passed it — the KB it was checked against had neither"
        (is (= [(list 'genl fish mammal)] (sentences (:believed-added r)))))
      (testing "so the refusal comes from the application, at its own index"
        (is (= [[:add 1 :not-well-formed]] (mapv (juxt :in :index :type) (:refused r)))))
      (is (= before (content kb))))))

;; ---- 15. the withheld-mint releases ----------------------------------------

(defn- withholding!
  "`(dog Fred)` withholds the mint `(animal Fred)` that `(parentOf Fred Mary)` entails
  under `(arg parentOf 1 animal)`; `more` is stored first.  `(genl dog animal)` is
  monotonic, so a separation of `animal` meets `(dog Fred)` itself.  Returns `(dog Fred)`'s
  handle."
  [kb animal dog parentOf Fred Mary more]
  (doseq [s (concat more [(list 'genl animal 'thing)])]
    (v/assert kb s 'CxUniverse))
  (v/assert kb (list 'genl dog animal) 'CxUniverse {:strength :monotonic})
  (doseq [s [(list 'arg parentOf 1 animal) (list dog Fred) (list parentOf Fred Mary)]]
    (v/assert kb s 'CxUniverse))
  (v/handle-of kb (list dog Fred) 'CxUniverse))

(defn- stored-in? [kb s] (some->> (v/handle-of kb s 'CxUniverse) (v/believed? kb)))

(tu/deftest-kb a-preview-keeps-a-withheld-mint-owed-and-the-rollback-discards-the-debt
  (binding [argument/*assertive-arg-types?* true checks/*prune-subsumed-mints?* true]
    (tu/with-terms [animal dog parentOf Fred Mary]
      (let [h      (withholding! kb animal dog parentOf Fred Mary [])
            before (content kb)
            r      (v/preview kb {:remove [h]})
            swept  (v/preview kb {:remove [h]} {:release-withheld? true})
            mint   (list animal Fred)]
        (is (= [1 :deferred false] [(:owed-releases r) (:release-path r)
                                    (boolean (some #{mint} (sentences (:believed-added r))))]))
        (is (= [0 :swept true] [(:owed-releases swept) (:release-path swept)
                                (boolean (some #{mint} (sentences (:believed-added swept))))]))
        (is (= [before 0] [(content kb) (v/owed-releases kb)]))
        (v/edit! kb {:remove [h]})
        (is (stored-in? kb mint) "the apply draws the mint")))))

(tu/deftest-kb a-deferred-preview-omits-the-clash-a-released-mint-enters
  ;; `(dog Fred)` and `(plant Fred)` stand as a dilemma, and `(animal Fred)` is withheld;
  ;; removing `(dog Fred)` releases the mint into a clash with `(plant Fred)`
  (binding [argument/*assertive-arg-types?* true checks/*prune-subsumed-mints?* true]
    (tu/with-terms [animal plant dog parentOf Fred Mary]
      (let [h     (withholding! kb animal dog parentOf Fred Mary
                                [(list 'genl plant 'thing) (list 'disjoint animal plant)
                                 (list plant Fred)])
            sides #(set (map :sentence (:sides %)))
            clash #{(list animal Fred) (list plant Fred)}
            r     (v/preview kb {:remove [h]})
            swept (v/preview kb {:remove [h]} {:release-withheld? true})]
        (is (= [1 []] [(:owed-releases r) (mapv sides (:contradictions r))]))
        (is (= [clash] (mapv sides (:contradictions swept))))
        (v/edit! kb {:remove [h]})
        (is (some #{clash} (map sides (v/contradictions kb))) "the apply enters the clash")))))

;; ---- 16. the refusal record's generations ----------------------------------

;; `(arg wq 1 orphan)` names a type bound to two arguments.  The previewed edge moves no
;; type's own bindings, and the next write is a fact no binding reads.
(tu/deftest-kb a-rolled-back-preview-reads-no-declaration-waiting-on-a-length
  (binding [argument/*assertive-arg-types?* true]
    (tu/with-terms [wq orphan qtype ptype Wa Wb Zed Yan]
      (doseq [s [(list 'binary_predicate orphan) (list 'arg wq 1 orphan) (list wq Wa Wb)
                 (list 'genl ptype 'thing)]]
        (v/assert kb s 'CxUniverse))
      (let [dh     (v/handle-of kb (list 'arg wq 1 orphan) 'CxUniverse)
            sweeps (fn [f]
                     (let [n (atom 0) real special/entail-existing]
                       (with-redefs [special/entail-existing (fn [kb s h]
                                                               (when (= dh h) (swap! n inc))
                                                               (real kb s h))]
                         (f))
                       @n))
            alone  (sweeps #(v/edit! kb {:add [[(list ptype Zed) 'CxUniverse]]}))
            before (content kb)
            prev   (sweeps #(v/preview kb {:add [[(list 'genl qtype 'thing) 'CxUniverse]]}))]
        (is (= [0 before] [prev (content kb)]))
        (is (= [0 0] [alone (sweeps #(v/edit! kb {:add [[(list ptype Yan) 'CxUniverse]]}))]))
        (is (nil? (get @(reasoning/refused kb) dh)) "the record holds nothing for it")))))

;; ---- the accepted option keys ---------------------------------------------

(tu/deftest-kb a-consequence-entry-point-option-nothing-reads-is-refused
  ;; every key is a bound, so a misspelt one read as absent is a cap silently off
  (tu/with-terms [dog Muffet CxCap]
    (let [batch {:add [[(list dog Muffet) CxCap]]}]
      (testing "preview refuses the singular typo, naming its key set"
        (let [e (is (thrown? clojure.lang.ExceptionInfo
                             (v/preview kb batch {:max-result 5})))]
          (is (= :unknown-option (:type (ex-data e))))
          (is (= [:max-result] (:unknown (ex-data e))))
          (is (re-find #":max-results" (ex-message e)))))
      (testing "edit-with-consequences reads only :max-results and says so"
        (let [e (is (thrown? clojure.lang.ExceptionInfo
                             (v/edit-with-consequences! kb batch {:max-depth 3})))]
          (is (= :unknown-option (:type (ex-data e))))
          (is (= [:max-depth] (:unknown (ex-data e))))))
      (testing "a cap that is not a positive integer is refused at both entry points"
        ;; read as no cap, a string or a zero would answer whole with `:bounded?` false
        (doseq [[label bad] [["a string" "1"] ["zero" 0] ["a negative" -1]]
                entry-point        [#(v/preview kb batch {:max-results bad})
                                    #(v/edit-with-consequences! kb batch {:max-results bad})]]
          (let [e (is (thrown? clojure.lang.ExceptionInfo (entry-point)) label)]
            (is (= :unknown-option (:type (ex-data e))) label)
            (is (= bad (:limit (ex-data e))) label)
            (is (re-find #"positive integer" (ex-message e)) label))))
      (testing "a non-map opts is refused at both entry points"
        ;; the type mismatch clj-kondo sees is the refusal under test
        #_{:clj-kondo/ignore [:type-mismatch]}
        (doseq [entry-point [#(v/preview kb batch :max-results)
                             #(v/edit-with-consequences! kb batch :max-results)]]
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"must be a map" (entry-point)))))
      (testing "the accepted keys still run"
        (is (map? (v/preview kb batch {:max-depth 2 :max-derivations 10
                                       :max-results 1})))
        (let [r (v/edit-with-consequences! kb batch {:max-results 1})]
          (is (contains? r :believed-added))
          ;; put the KB back — the key-set test's write is not its subject
          (doseq [h (:added r)] (v/retract! kb h)))))))

;; ---- 17. the read inside a preview --------------------------------------

(tu/deftest-kb the-read-sees-the-batch-in-force
  (tu/with-terms [orphan_kind_fixture CxStory]
    (let [s      (list 'unary_predicate orphan_kind_fixture)
          batch  {:add [[s CxStory]]}
          audit  (fn [kb] (v/kb-integrity kb #{orphan_kind_fixture} CxStory
                                          {:categories #{:not-under-thing}}))
          read   (fn [kb contexts]
                   {:contexts  contexts
                    :believed? (v/believed? kb (v/handle-of kb s CxStory))
                    :integrity (audit kb)})
          before (content kb)
          count0 (v/sentex-count kb)]
      (is (= :audited (:status (audit kb))) "the batch is the only thing that moves the finding")
      (let [r (v/preview kb batch {:read read})]
        (testing "the read runs with the batch in force"
          (is (= [CxStory] (:contexts (:read r))))
          (is (true? (:believed? (:read r))))
          (is (= :gap (get-in r [:read :integrity :status])))
          (is (= [{:term orphan_kind_fixture}]
                 (get-in r [:read :integrity :not-under-thing]))))
        (testing "the KB is back at its baseline afterwards"
          (is (= before (content kb)))
          (is (= count0 (v/sentex-count kb)))
          (is (nil? (v/handle-of kb s CxStory)))
          (is (= :audited (:status (audit kb)))))
        (testing "the other keys are the answer a preview without :read gives"
          (is (= (dissoc r :read) (v/preview kb batch))))
        (testing "the read adds no settle"
          (let [n    (atom 0)
                real settle/settle]
            (with-redefs [settle/settle (fn [kb] (swap! n inc) (real kb))]
              (v/preview kb batch {:read read})
              (let [with-read @n]
                (reset! n 0)
                (v/preview kb batch)
                (is (= @n with-read))))))))))

(tu/deftest-kb a-read-that-throws-leaves-the-kb-as-it-was
  (tu/with-terms [orphan_kind_fixture CxStory]
    (let [s      (list 'unary_predicate orphan_kind_fixture)
          before (content kb)
          count0 (v/sentex-count kb)
          e      (try (v/preview kb {:add [[s CxStory]]}
                                 {:read (fn [_ _] (throw (ex-info "read fault"
                                                                  {:type ::read-fault})))})
                      (catch clojure.lang.ExceptionInfo e e))]
      (is (= ::read-fault (:type (ex-data e))))
      (is (= "read fault" (ex-message e)))
      (is (= before (content kb)))
      (is (= count0 (v/sentex-count kb)))
      (is (nil? (v/handle-of kb s CxStory))))))

(tu/deftest-kb a-read-option-that-is-not-a-function-is-refused
  (tu/with-terms [dog Rex CxStory]
    (let [before (content kb)
          batch  {:add [[(list dog Rex) CxStory]]}]
      (doseq [bad [42 :read "fn"]]
        (let [e (try (v/preview kb batch {:read bad})
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :unknown-option (:type (ex-data e))) (pr-str bad))
          (is (= :bad-value (:mismatch (ex-data e))) (pr-str bad))
          (is (= :read (:option (ex-data e))) (pr-str bad))))
      (is (= before (content kb)))
      (is (not (contains? (v/preview kb batch {:read nil}) :read))
          "nil is no read"))))

(tu/deftest-kb the-read-reads-the-same-batch-in-either-add-order
  (tu/with-terms [orphan_kind_fixture CxStory]
    (let [a    (list 'unary_predicate orphan_kind_fixture)
          b    (list 'genl orphan_kind_fixture 'thing)
          read (fn [kb contexts]
                 {:contexts  contexts
                  :believed  (into {} (map (fn [[s c]] [s (v/believed? kb (v/handle-of kb s c))]))
                                   [[a CxStory] [b CxStory]])
                  :integrity (select-keys (v/kb-integrity kb #{orphan_kind_fixture} CxStory
                                                          {:categories #{:not-under-thing}})
                                          [:status :candidate-count :not-under-thing])})
          r1   (v/preview kb {:add [[a CxStory] [b CxStory]]} {:read read})
          r2   (v/preview kb {:add [[b CxStory] [a CxStory]]} {:read read})]
      (is (= (:read r1) (:read r2)))
      (is (= [CxStory] (:contexts (:read r1))))
      (is (every? true? (vals (:believed (:read r1)))))
      (is (= :audited (get-in r1 [:read :integrity :status]))
          "the batch's genl roots the type it declares"))))

(tu/deftest-kb the-read-s-contexts-are-the-stored-contexts-of-the-batch
  (tu/with-terms [dog Rex Spot CxAlpha CxZeta]
    (let [contexts (fn [batch] (:read (v/preview kb batch {:read (fn [_ cs] cs)})))]
      (testing "an ist add reports the context its sentex lands in, not the entry's"
        (is (= [CxZeta] (contexts {:add [[(list 'ist CxZeta (list dog Rex)) CxAlpha]]})))
        (is (nil? (v/handle-of kb (list dog Rex) CxZeta))))
      (testing "an accepted remove reports the stored sentex's context"
        (let [h (v/assert kb (list dog Rex) CxZeta)]
          (is (= [CxZeta] (contexts {:remove [h]})))
          (v/retract! kb h)))
      (testing "contexts are in content order whatever order the batch lists them"
        (let [a (list dog Rex)
              z (list dog Spot)
              alpha-first (contexts {:add [[a CxAlpha] [z CxZeta]]})
              zeta-first  (contexts {:add [[z CxZeta] [a CxAlpha]]})]
          (is (= [CxAlpha CxZeta] alpha-first))
          (is (= alpha-first zeta-first)))))))

(tu/deftest-kb the-read-s-contexts-hold-where-a-forced-predicate-lands
  ;; `genlCx` and `arity` are forced-decontextualized in the upper ontology: an add in
  ;; CxProbeStory lands in CxUniverse, and the read reports the stored context
  (let [core (doto (v/open-kb (assoc tu/core-build-space :space [::read-core 23]))
               (tu/clear-kb!)
               (tu/load-core!))]
    (try
      (tu/with-terms [dog CxProbeStory]
        (let [contexts (fn [batch] (:read (v/preview core batch {:read (fn [_ cs] cs)})))]
          (is (= ['CxUniverse]
                 (contexts {:add [[(list 'genlCx CxProbeStory 'CxUniverse) CxProbeStory]]})))
          (is (= ['CxUniverse] (contexts {:add [[(list 'arity dog 1) CxProbeStory]]})))))
      (finally
        (tu/clear-kb! core)))))

(tu/deftest-kb the-read-s-contexts-cover-every-handle-a-conjunctive-consequent-returns
  ;; a rule concluding a conjunction is polycanonicalized, and `assert` returns a vector
  ;; of handles; the read's contexts include the stored context of each rule
  (tu/with-terms [a b c CxStory]
    (let [rule (vr/rule-sentence [(list a '?x)] (list 'and (list b '?x) (list c '?x)))
          r    (v/preview kb {:add [[rule CxStory {:direction :forward}]]}
                          {:read (fn [_ cs] cs)})]
      (is (= 2 (count (:believed-added r))) "the rule is stored as one rule per conjunct")
      (is (= [CxStory] (:read r))))))

(tu/deftest-kb the-read-s-contexts-leave-out-refused-entries
  (tu/with-terms [dog Rex CxAlpha CxZeta]
    (let [contexts (fn [batch] (:read (v/preview kb batch {:read (fn [_ cs] cs)})))]
      (testing "a refused add contributes no context"
        (is (= [CxAlpha]
               (contexts {:add [['(lives_in ?x ?y) CxZeta]
                                [(list dog Rex) CxAlpha]]}))))
      (testing "a refused remove contributes no context"
        (is (= [CxAlpha]
               (contexts {:add [[(list dog Rex) CxAlpha]]
                          :remove [999999]})))))))
