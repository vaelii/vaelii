;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.overlay-test
  "The `:overlay` backend — a private writable fork over a shared read-only base.

  Two claims carry the whole thing, and everything below is one of them:

  * **The base is never written.**  A fork asserts, derives, retracts and clears, and the
    base's records, premises and index come back byte-identical.  That is what lets any
    number of forks in one JVM share one frozen base with no protocol between them.
  * **The merged contents are the KB.**  A fork over an *empty* base behaves exactly like a
    plain backend (the `KvBackend` contract, and the suite-parity run — see
    `scripts/test-backends.sh`), and over a populated one the engine reasons across the
    protocol without knowing it is there: an inherited fact matches, an inherited rule fires
    over a fork-local fact, and retracting an inherited premise in the fork sweeps what
    it derived — in the fork only."
  (:require [clojure.test :refer [deftest is testing]]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.dense-jtms :as dense-jtms]
            [vaelii.impl.disk.backend :as disk]
            [vaelii.impl.io.fingerprint :as fp]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.overlay.follow :as follow]
            [vaelii.impl.overlay.frozen :as frozen]
            [vaelii.impl.overlay.kv :as okv]
            [vaelii.impl.overlay.mount :as mount]
            [vaelii.impl.overlay.rebase :as rebase]
            [vaelii.impl.overlay.store :as ostore]
            [vaelii.impl.profile :as prof]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.reindex :as reindex]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.summary :as summary]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.kv-backend-test :as kvt]
            [vaelii.round-trip-test :as rtt]
            [vaelii.test-util :as tu])
  (:import [java.io File]))

;; Own space numbers, outside the suite's block, so a fork never shares a store with
;; another test — and one per role, since a fork is two KBs' worth of stores.
(defn- base-opts  [n] {:backend :memory :space [::base n]})
(defn- fork-opts  [n] {:backend :memory :space [::fork n]})

;; ---- what a base looks like, so a change to it is visible -----------------

(defn- base-snapshot
  "Everything a base holds, in a form that compares by value: its records, its premise
  marks and its whole index.  Handles are included deliberately — the point is that the
  base is *unchanged*, not merely equivalent."
  [kb]
  {:sentexes       (into {} (map (juxt identity #(p/get-sentex (:records kb) %)))
                         (p/sentex-ids (:records kb)))
   :justifications (into {} (map (juxt identity #(p/get-justification (:records kb) %)))
                         (p/justification-ids (:records kb)))
   :premises       (set (p/premise-ids (:records kb)))
   :index          (set (p/kv-entries (:backend (:index kb))))})

(defn- populate!
  "A small base: a taxonomy edge, a forward rule, and two facts — so a fork inherits
  something to match, something to subsume through, and something to fire."
  [kb]
  (v/assert kb '(genl dog animal) 'CxOverlay {:strength :monotonic})
  (v/assert-rule kb '[(dog ?x)] '(mammal ?x) 'CxOverlay {:direction :forward})
  (v/assert kb '(dog Muffet) 'CxOverlay {:strength :monotonic})
  (v/assert kb '(ownerOf Ann Muffet) 'CxOverlay {:strength :monotonic})
  kb)

(defn- fresh-base
  "A populated base KB on its own space, cleared first."
  [n]
  (populate! (doto (v/open-kb (assoc (base-opts n) :recover? false)) (v/clear!))))

(defn- sentences [solutions] (set (map :sentence solutions)))

;; ---- the adapter contract -------------------------------------------------

(deftest the-overlay-kv-satisfies-the-backend-contract
  ;; A fork of nothing is the thing it forked: with an empty base, every merge rule
  ;; degenerates and the decorator has to answer the one spec every adapter answers.
  (let [base (doto (mem/memory-kv-backend {:space [::kv-base]}) (p/kv-clear!))
        ov   (doto (mem/memory-kv-backend {:space [::kv-fork]}) (p/kv-clear!))]
    (kvt/check-backend (okv/overlay-kv ov (frozen/frozen-kv base)))
    (is (empty? (p/kv-entries base)) "and the base stayed empty throughout")))

(deftest a-frozen-base-refuses-every-write
  (testing "the index half"
    (let [b (frozen/frozen-kv (mem/memory-kv-backend {:space [::frozen]}))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mounted read-only"
                            (p/kv-add-to-set b [:x] 1)))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mounted read-only" (p/kv-clear! b)))
      (is (nil? (p/kv-get b [:x])) "and reads still work")))
  (testing "the record half"
    (let [r (frozen/frozen-records (mem/memory-record-store {:space [::frozen]}))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mounted read-only"
                            (p/put-sentex r {:sentence '(dog Muffet)})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mounted read-only"
                            (p/clear-records! r)))
      (is (set? (p/sentex-ids r)) "and reads still work"))))

(deftest an-index-with-no-kv-backend-is-refused-rather-than-half-forked
  ;; The columnar index is a native `IndexStore` — its trie is int-id nodes in parallel
  ;; arrays, with no backend underneath — so a KvBackend decorator would fork its roots
  ;; and silently leave the trie behind.  Say so instead.
  (let [base (doto (v/open-kb {:backend :memory-columnar
                               :space [::col] :recover? false})
               (v/clear!))]
    (is (nil? (mount/kv-backend-of (:index base))))
    ;; Matched on what the caller can act on — the backend named and the ones that
    ;; would work — rather than on the mechanism, which the message now states after
    ;; the actionable clause instead of before it.
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot fork a :columnar index"
                          (v/fork base)))
    (is (= :unforkable-index
           (:type (try (v/fork base) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))))
    (v/clear! base)))

(deftest a-fork-of-a-fork-is-refused
  ;; `docs/overlay.md` states one overlay over one base.  `core/fork` passes
  ;; `:base-stores` and names no backend, so the opts check has nothing to match on and
  ;; the stores are asked directly (`mount/forked?`) — which is the only place a second
  ;; layer is visible.
  (let [base (doto (v/open-kb {:backend :memory
                               :space [::stk] :recover? false})
               (v/clear!))
        one  (v/fork base)]
    (is (true? (mount/forked? one)) "the first fork is a fork — `forked?` reads the pair")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"fork" (v/fork one)))
    (is (= :stacked-fork
           (:type (try (v/fork one) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))))
        "and it says which refusal it is, rather than failing somewhere downstream")
    (v/clear! base)))

;; ---- fall-through, override, isolation ------------------------------------

(deftest a-fork-whose-own-half-is-its-base-is-refused
  ;; both halves naming one store — one `:disk` directory, or here one memory space —
  ;; is base immutability off with no error: `FrozenRecords` guards only the
  ;; calls routed through it, and the fork's writes go to the same instance direct.
  (let [spaces {:backend :memory :space [::selffork] :recover? false}
        base   (doto (v/open-kb spaces) (v/clear!))]
    (try
      (is (= :base-is-overlay
             (:type (try (v/open-kb {:backend :overlay :base spaces :overlay spaces
                                     :recover? false})
                         nil
                         (catch clojure.lang.ExceptionInfo e (ex-data e))))))
      (finally (v/clear! base))))
  (testing "two :disk halves naming one directory, refused by path before either opens"
    (let [dir  (tu/tmpdir "vaelii-overlay-")
          spec {:backend :disk-log :dir dir :recover? false}]
      (try
        (let [e (try (v/open-kb {:backend :overlay :base spec :overlay spec :recover? false})
                     nil
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :base-is-overlay (:type (ex-data e))))
          (is (re-find #"both are :disk at" (ex-message e)))
          (is (empty? (.list (File. dir))) "no lock, index/ or records/ is left behind"))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir)))))
  (testing "an open :disk base handed over as :base-stores, its own half the same directory"
    (let [dir  (tu/tmpdir "vaelii-overlay-")
          spec {:backend :disk-log :dir dir :recover? false}]
      (try
        (let [b (v/open-kb spec)
              e (try (v/open-kb {:backend :overlay :base-stores {:records (:records b) :index (:index b)
                                                                 :clock (:clock b)}
                                 :overlay spec :recover? false})
                     nil
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :base-is-overlay (:type (ex-data e))))
          (is (re-find #"resolve to one store" (ex-message e))))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir)))))
  (testing "the same directory with a memory index half, refused on the records half"
    (let [dir  (tu/tmpdir "vaelii-overlay-")  ; the base's :records is the summary wrapper
          spec {:backend :disk-log :dir dir :recover? false}]
      (try
        (let [b (v/open-kb spec)
              e (try (v/open-kb {:backend :overlay :base-stores {:records (:records b) :index (:index b)
                                                                 :clock (:clock b)}
                                 :overlay {:backend :disk-memory :dir dir}
                                 :recover? false})
                     nil
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :base-is-overlay (:type (ex-data e))))
          (is (re-find #"records half" (ex-message e))))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir)))))
  (testing "an open :memory base handed over as :base-stores, its own half the same space"
    ;; each memory open is a new store instance over the space's one state atom
    (let [spec {:backend :memory :space [::selffork-stores] :recover? false}
          b    (doto (v/open-kb spec) (v/clear!))]
      (try
        (v/assert b '(dog Rex) 'CxUniverse)
        (let [before (p/sentex-ids (:records b))
              e      (try (v/open-kb {:backend :overlay
                                      :base-stores {:records (:records b) :index (:index b)
                                                    :clock (:clock b)}
                                      :overlay spec :recover? false})
                          nil
                          (catch clojure.lang.ExceptionInfo e e))]
          (is (= :base-is-overlay (:type (ex-data e))))
          (is (= before (p/sentex-ids (:records b)))))
        (finally (v/clear! b))))))

(deftest a-fork-reads-through-to-its-base
  (let [base (fresh-base 1)
        f    (v/fork base)]
    (testing "stored content, belief and the taxonomy all arrive"
      (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
      (is (= '#{(ownerOf Ann Muffet)} (sentences (v/sentexes-matching f '(ownerOf ?who Muffet) 'CxOverlay))))
      (is (= '#{(mammal Muffet)} (sentences (v/sentexes-matching f '(mammal ?x) 'CxOverlay)))
          "including what the base's rule derived")
      (is (v/isa? f 'Muffet 'animal) "and the genl closure the base's edge licenses"))
    (testing "the term index and the roots read through too"
      (is (= '#{(dog Muffet) (ownerOf Ann Muffet) (mammal Muffet)}
             (sentences (v/find-sentexes f 'Muffet))))
      (is (= (v/count-with-functor base 'dog) (v/count-with-functor f 'dog)))
      (is (= (v/sentex-count base) (v/sentex-count f))))
    (v/clear! base)))

(deftest a-fork-inherits-the-bases-preservation
  ;; The preservation reads — the declaration presence checks, the claim, the licence — cross
  ;; the protocol like every other read: a fork-local `genl` edge fires the base's rule
  ;; through the base's declaration and claim, fork-side only, and the base comes
  ;; back byte-identical.
  (let [base (doto (v/open-kb {:backend :memory :space [::preserve-base] :recover? false})
               (v/clear!))]
    (v/assert base '(transitiveInArgInverse tmpLargerThan 1 genl) 'CxUniverse)
    (v/assert base '(tmpLargerThan tmp_dog tmp_cat) 'CxUniverse)
    (v/assert base '(implies (tmpLargerThan ?x ?y) (tmpOutweighs ?x ?y)) 'CxUniverse {:direction :forward})
    (let [before (base-snapshot base)
          f      (v/fork base)]
      (v/assert f '(genl tmp_chi tmp_dog) 'CxUniverse)
      (is (seq (v/sentexes-matching f '(tmpOutweighs tmp_chi tmp_cat) 'CxUniverse))
          "the fork-local edge fired the base's rule through the base's declaration")
      (is (empty? (v/sentexes-matching base '(tmpOutweighs tmp_chi tmp_cat) 'CxUniverse))
          "and the base derived nothing")
      (is (= before (base-snapshot base)) "byte-identical, not merely equivalent")
      (testing "retracting the fork-local edge withdraws what it licensed"
        (v/retract! f (v/handle-of f '(genl tmp_chi tmp_dog) 'CxUniverse))
        (is (empty? (v/sentexes-matching f '(tmpOutweighs tmp_chi tmp_cat)
                                         'CxUniverse)))))
    (v/clear! base)))

(deftest a-fork-answers-the-bases-excepts-and-defeats
  ;; The excepts and defeats are read off the index, so a fork reads its base's through
  ;; the merged contents.
  (let [base (doto (v/open-kb {:backend :memory :space [::except-base] :recover? false})
               (v/clear!))]
    (v/assert base '(genlCx CxOverlayEx CxUniverse) 'CxUniverse {:strength :monotonic})
    (let [h (v/assert base '(tmp_shiny TmpGold) 'CxUniverse)]
      (v/assert base (list 'except (list 'sentexHandle h)) 'CxOverlayEx)
      (v/assert base '(tmp_hot TmpSun) 'CxUniverse)
      (v/assert base '(not (tmp_hot TmpSun)) 'CxUniverse {:strength :monotonic})
      (let [f (v/fork base)]
        (doseq [[label kb] [["the base" base] ["the fork" f]]]
          (testing label
            (is (v/ask? kb '(tmp_shiny TmpGold) 'CxUniverse))
            (is (not (v/ask? kb '(tmp_shiny TmpGold) 'CxOverlayEx)) "the except hides it below")
            (is (not (v/ask? kb '(tmp_hot TmpSun) 'CxUniverse)) "the placed defeat removes it")
            (is (= 1 (count (v/sentexes-matching kb '(defeat ?h) 'CxUniverse))))))))
    (v/clear! base)))

(deftest a-fork-writes-only-to-itself
  (let [base   (fresh-base 2)
        before (base-snapshot base)
        f      (v/fork base)]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (testing "the fork sees its own write joined to what it inherited"
      (is (= '#{(dog Muffet) (dog Rex)} (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
      (is (= '#{(mammal Muffet) (mammal Rex)} (sentences (v/sentexes-matching f '(mammal ?x) 'CxOverlay)))
          "the base's rule fired over the fork's fact"))
    (testing "and the base saw none of it"
      (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay))))
      (is (= before (base-snapshot base)) "the base is byte-identical"))
    (v/clear! base)))

(deftest two-forks-naming-the-default-storage-stay-independent
  ;; `{:backend :memory}` — the docstring's own spelling of the default — is not a
  ;; remount: fork opts naming neither a `:space` nor a `:dir` take a fresh fork space
  (let [base (fresh-base 12)
        f1   (v/fork base {:backend :memory})
        f2   (v/fork base {:backend :memory})]
    (v/assert f1 '(dog Rex) 'CxOverlay {:strength :monotonic})
    (is (seq (v/sentexes-matching f1 '(dog Rex) 'CxOverlay)) "the writer sees it")
    (is (empty? (v/sentexes-matching f2 '(dog Rex) 'CxOverlay))
        "its sibling, taken with the same spelled-out default, does not")
    (v/clear! base)))

(deftest a-dense-overlay-half-projects-its-entries
  ;; the merged projection reads its pairs with `first`: the tiered backend's
  ;; kv-entries yields plain vectors where the map-backed ones yield `MapEntry`s
  (let [base (fresh-base 10)
        f    (v/fork base {:index :dense})]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (is (seq (doall (p/kv-entries (:backend (:index f)))))
        "the merged projection realizes")
    (v/clear! base)))

(deftest retracting-an-inherited-premise-in-a-fork-leaves-the-base-alone
  (let [base   (fresh-base 3)
        before (base-snapshot base)
        f      (v/fork base)
        h      (v/handle-of f '(dog Muffet) 'CxOverlay)]
    (is (some? h) "the inherited premise is reachable by handle")
    (v/retract! f h)
    (testing "gone in the fork, with what it derived"
      (is (empty? (v/sentexes-matching f '(dog ?x) 'CxOverlay)))
      (is (empty? (v/sentexes-matching f '(mammal ?x) 'CxOverlay)) "the sweep reached the conclusion")
      (is (nil? (v/handle-of f '(dog Muffet) 'CxOverlay)) "the tombstone hides it from lookup"))
    (testing "present in the base"
      (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay))))
      (is (= '#{(mammal Muffet)} (sentences (v/sentexes-matching base '(mammal ?x) 'CxOverlay))))
      (is (= before (base-snapshot base))))
    (v/clear! base)))

(deftest a-fork-mints-handles-above-the-base-and-can-override-below-it
  (let [base   (fresh-base 4)
        before (base-snapshot base)
        top    (apply max (p/sentex-ids (:records base)))
        f      (v/fork base)
        recs   (:records f)]
    (testing "a new record gets a handle no base record holds"
      (let [h (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})]
        (is (> (long h) (long top)) (str "minted " h " over a base topping out at " top))))
    (testing "a record written at a base handle overrides it, in the fork only"
      (let [h  (v/handle-of f '(ownerOf Ann Muffet) 'CxOverlay)
            sx (p/get-sentex recs h)]
        (is (<= (long h) (long top)) "the handle is in the base's range")
        (p/put-sentex recs (assoc sx :sentence '(ownerOf Bob Muffet)))
        (is (= '(ownerOf Bob Muffet) (:sentence (p/get-sentex recs h))) "the override wins in the fork")
        (is (= '(ownerOf Ann Muffet) (:sentence (p/get-sentex (:records base) h)))
            "and the base record is untouched")))
    (is (= before (base-snapshot base)))
    (v/clear! base)))

(deftest a-base-write-after-a-mount-takes-a-handle-no-fork-record-holds
  (let [base (fresh-base 26)
        f    (v/fork base)
        hf   (v/assert f '(cat Tom) 'CxOverlay {:strength :monotonic})
        hb   (v/assert base '(bear Bruno) 'CxOverlay {:strength :monotonic})]
    (is (not= hf hb))
    (is (= '(bear Bruno) (:sentence (p/get-sentex (:records f) hb)))
        "the fork reads the base's record at the base's handle")
    (is (not-any? #(= 'Tom (get % '?x)) (v/ask f '(bear ?x) 'CxOverlay))
        "no answer joins the base's posting to the fork's record")
    (v/close! f)
    (v/clear! base)))

(deftest a-base-write-retires-its-fork-s-cached-answers
  (let [base (fresh-base 27)
        f    (v/fork base)
        ask  #(set (map (fn [s] (get s '?x)) (v/ask f '(ownerOf Ann ?x) 'CxOverlay)))]
    (is (= '#{Muffet} (ask)))
    (v/retract! base (v/handle-of base '(ownerOf Ann Muffet) 'CxOverlay))
    (is (= #{} (ask)) "the fork no longer answers the fact its base retracted")
    (v/close! f)
    (v/clear! base)))
(deftest a-fork-can-be-cleared-back-to-empty-without-emptying-the-base
  (let [base   (fresh-base 5)
        before (base-snapshot base)
        f      (v/fork base)]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (v/clear! f)
    (testing "the fork reads empty"
      (is (zero? (v/sentex-count f)))
      (is (empty? (p/sentex-ids (:records f))))
      (is (empty? (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
    (testing "and is usable again, at handles nothing claims"
      (v/assert f '(cat Tom) 'CxOverlay {:strength :monotonic})
      (is (= '#{(cat Tom)} (sentences (v/sentexes-matching f '(cat ?x) 'CxOverlay)))))
    (is (= before (base-snapshot base)) "the base survived the fork's clear")
    (v/clear! base)))

(deftest a-cleared-memory-fork-reopened-on-its-space-still-hides-its-base
  ;; a space of its own per run: the cleared flag outlives every KB value on the space
  (let [n     (gensym)
        bspec (base-opts n)
        base  (fresh-base n)
        open  #(v/open-kb {:backend :overlay :base bspec :overlay (fork-opts n)
                           :recover? :auto})]
    (let [f (open)]
      (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
      (v/clear! f))
    (is (empty? (v/sentexes-matching (open) '(dog ?x) 'CxOverlay)))
    (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay)))
        "while the base itself still holds the fact")
    (v/clear! base)))

(deftest reindexing-a-fork-rebuilds-the-merged-index-from-the-merged-records
  ;; `reindex` throws the whole index away and rebuilds it from the records, and on a
  ;; fork both of those are the merged contents — which is what the O(1) `kv-clear!` marker
  ;; is for: without it the base's entries would survive the wipe and be counted twice.
  (let [base   (fresh-base 11)
        before (base-snapshot base)
        f      (v/fork base)]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (let [{:keys [sentexes]} (v/reindex f)]
      (is (= sentexes (v/sentex-count f)) "every merged record was re-indexed, once")
      (is (= '#{(dog Muffet) (dog Rex)} (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
      (is (= 2 (v/count-with-functor f 'dog)) "and no posting was double-counted")
      (is (v/isa? f 'Muffet 'animal) "the taxonomy came back with it"))
    (is (= before (base-snapshot base)) "and the base was not rebuilt into")
    (v/clear! base)))

;; ---- counts ---------------------------------------------------------------

(deftest merged-counts-are-exact-across-adds-deletes-and-overrides
  (let [base (fresh-base 6)
        f    (v/fork base)
        n0   (v/sentex-count base)]
    (is (= n0 (v/sentex-count f)) "a fresh fork counts what its base counts")
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (testing "an add moves the fork's counts and not the base's"
      ;; (dog Rex) plus the (mammal Rex) the inherited rule derived from it
      (is (= (+ 2 (long n0)) (long (v/sentex-count f))))
      (is (= n0 (v/sentex-count base)))
      (is (= 2 (v/count-with-functor f 'dog)))
      (is (= 1 (v/count-with-functor base 'dog)))
      (is (= 2 (v/count-with-arg f 1 'Rex)) "the argument root counts the merged contents"))
    (testing "a delete of an inherited record moves them back"
      (v/retract! f (v/handle-of f '(dog Muffet) 'CxOverlay))
      (is (= 1 (v/count-with-functor f 'dog)))
      (is (= 1 (v/count-with-functor base 'dog)))
      (is (= n0 (v/count-in-context f 'CxOverlay))
          "the context root too — two records added, two swept, back where it started")
      (is (= (count (reads/as-stored-in-context (:index f) 'CxOverlay))
             (v/count-in-context f 'CxOverlay))
          "a count never disagrees with the extent it counts"))
    (v/clear! base)))

(deftest count-children-answers-the-same-on-both-roads-through-the-merge
  ;; `reads/stored-count-children` is the trie's fan-out at a prefix off a *cardinality*, where
  ;; `(count (children …))` builds the child set to answer at all — and the planner's cost
  ;; model divides by it once per literal per plan (docs/indexing.md, docs/inference.md).
  ;;
  ;; On a fork it has two roads.  An **inherited** prefix — one the fork has neither added
  ;; a child under nor removed one from — hands the base's own `kv-count` straight back,
  ;; which is O(1) and is nearly every prefix a fork reads.  One the fork *has* written
  ;; under is counted off the merged set instead, a union minus a removal set having no
  ;; cardinality shortcut.  The two cost differently and that is documented; what they may
  ;; never do is *answer* differently, because a fork would then plan every query touching
  ;; its own writes against a fan-out the matcher does not see.  So each prefix below is
  ;; checked against the child set it counts, and asserted at a number that says which road
  ;; it took.
  (let [base (fresh-base 12)]
    (doseq [o '[Bob Cid]]
      (v/assert base (list 'ownerOf o 'Rex) 'CxOverlay {:strength :monotonic}))
    (let [f     (v/fork base)
          ix    (:index f)
          bx    (:index base)
          agree (fn [prefix]
                  (is (= (count (p/children ix prefix)) (reads/stored-count-children ix prefix))
                      (str "count-children disagrees with the child set it counts at " prefix)))]
      (doseq [o '[Dee Eve]]
        (v/assert f (list 'ownerOf o 'Rex) 'CxOverlay {:strength :monotonic}))
      (v/retract! f (v/handle-of f '(ownerOf Bob Rex) 'CxOverlay))
      (v/assert f '(likes Ann Rex) 'CxOverlay {:strength :monotonic})
      (testing "an inherited interior prefix is the base's own answer"
        ;; the fork asserted no `dog`, so nothing was written under this prefix at all
        (agree '[dog])
        (is (= (reads/stored-count-children bx '[dog]) (reads/stored-count-children ix '[dog]))))
      (testing "a prefix the fork both added children to and removed one from"
        ;; the merged road, and the one that has to take a difference: Ann and Cid
        ;; inherited, Dee and Eve added, Bob tombstoned
        (agree '[ownerOf])
        (is (= 4 (reads/stored-count-children ix '[ownerOf])))
        (is (= 3 (reads/stored-count-children bx '[ownerOf])) "and the base is untouched — Ann, Bob, Cid"))
      (testing "a prefix only the fork has"
        (agree '[likes])
        (is (= 1 (reads/stored-count-children ix '[likes])))
        (is (zero? (reads/stored-count-children bx '[likes])) "the base has never heard of it"))
      (testing "the root, where the fork's new functor widens what the base had"
        (agree [])
        (is (= (inc (long (reads/stored-count-children bx []))) (reads/stored-count-children ix []))))
      (testing "a whole sentence is one level above the leaf, and the level below it is the context"
        ;; the trie key ends with the context, so `[ownerOf Dee Rex]` is an interior node
        ;; whose children are the contexts the sentence is stored in — the form a merge
        ;; could most easily get wrong, since the fork's write and the base's live at
        ;; different depths under one predicate
        (agree '[ownerOf Dee Rex])
        (is (= 1 (reads/stored-count-children ix '[ownerOf Dee Rex]))))
      (testing "a leaf, an absent prefix and an absent predicate are zero, not a phantom"
        ;; the shapes `index_test` holds the two reads to on a plain backend, asked again
        ;; through the merge — a leaf has a handle under it and no children, and a merge
        ;; must turn neither absence into a count
        (doseq [prefix ['[ownerOf Dee Rex CxOverlay]
                        '[ownerOf Dee Rex CxNoSuch]
                        '[ownerOf Nobody]
                        '[noSuchPredicate]]]
          (agree prefix)
          (is (zero? (reads/stored-count-children ix prefix)) (str prefix)))))
    (v/clear! base)))

;; ---- the portable projection ----------------------------------------------

(deftest the-index-projection-of-a-fork-is-the-merged-contents
  ;; `index-entries` is what an export of a fork writes, and it is the one read at which
  ;; a posting has to be merged without knowing any backend's private representation —
  ;; the contract says entries arrive as Clojure sets, which is what makes it possible.
  (let [base (fresh-base 10)
        f    (v/fork base)]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (v/retract! f (v/handle-of f '(ownerOf Ann Muffet) 'CxOverlay))
    (let [entries (into {} (p/index-entries (:index f)))
          fork-h  (v/handle-of f '(dog Rex) 'CxOverlay)
          base-h  (v/handle-of base '(dog Muffet) 'CxOverlay)]
      (testing "a root inherited from the base and extended by the fork comes out merged"
        (is (= #{fork-h base-h} (get entries '[:predicate-extent :handles [dog CxOverlay]]))))
      (testing "and one the fork emptied of its inherited member is simply gone"
        (is (nil? (get entries '[:predicate-extent :handles [ownerOf CxOverlay]]))))
      (testing "the bookkeeping keys are the overlay's own and never project"
        (is (empty? (filter (fn [k] (or (keyword? k) (and (vector? k) (keyword? (first k))
                                                          (namespace (first k)))))
                            (keys entries)))))
      (testing "the term-name set merges too — inherited names, plus and minus the fork's"
        (let [terms (set (v/terms f))]
          (is (contains? terms 'Muffet) "a name the fork inherited and left alone")
          (is (contains? terms 'Rex)  "one the fork introduced")
          (is (not (contains? terms 'Ann))
              "and one the fork's retraction retired — the term-name set is derived from the
               merged postings, so it is not merely the base's plus more"))))
    (v/clear! base)))

;; ---- several forks over one base ------------------------------------------

(deftest several-forks-over-one-base-evolve-independently
  (let [base   (fresh-base 7)
        before (base-snapshot base)
        forks  (mapv (fn [_] (v/fork base)) (range 3))]
    (doseq [[i f] (map-indexed vector forks)]
      (v/assert f (list 'dog (symbol (str "Fork" i))) 'CxOverlay {:strength :monotonic}))
    ;; the middle fork also drops what it inherited, so the three differ in both directions
    (v/retract! (nth forks 1) (v/handle-of (nth forks 1) '(dog Muffet) 'CxOverlay))
    (testing "each fork sees its own edit over the base and nobody else's"
      (is (= '#{(dog Muffet) (dog Fork0)} (sentences (v/sentexes-matching (nth forks 0) '(dog ?x) 'CxOverlay))))
      (is (= '#{(dog Fork1)}            (sentences (v/sentexes-matching (nth forks 1) '(dog ?x) 'CxOverlay))))
      (is (= '#{(dog Muffet) (dog Fork2)} (sentences (v/sentexes-matching (nth forks 2) '(dog ?x) 'CxOverlay)))))
    (testing "and the base is what it was"
      (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay))))
      (is (= before (base-snapshot base))))
    (v/clear! base)))

;; ---- durability -----------------------------------------------------------

(deftest a-durable-fork-remounts-onto-the-same-merged-contents
  ;; The record-level bookkeeping — the tombstones and released premise marks — is not
  ;; derivable from the overlay's own records (nothing there records the *absence* of an
  ;; inherited one), so it has to be as durable as the fork is.  Close the fork's stores
  ;; and mount them again: a deleted inherited record must stay deleted.
  (let [base (fresh-base 8)
        dir  (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        (v/retract! f (v/handle-of f '(dog Muffet) 'CxOverlay))
        (is (= '#{(dog Rex)} (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay)))))
      (disk/close-dir! dir)
      (testing "remounted over the same base, the fork is where it was left"
        (let [f2 (v/fork base {:backend :disk-log :dir dir})]
          (is (= '#{(dog Rex)} (sentences (v/sentexes-matching f2 '(dog ?x) 'CxOverlay)))
              "the inherited premise stayed retracted and the fork's own fact came back")
          (is (empty? (v/sentexes-matching f2 '(mammal Muffet) 'CxOverlay))
              "and so did what the retraction swept")
          (is (= '#{(mammal Rex)} (sentences (v/sentexes-matching f2 '(mammal ?x) 'CxOverlay)))
              "the base's rule still fires over the fork's own fact")))
      (testing "while the base never learned any of it"
        (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay)))))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

(deftest a-durable-fork-remounted-over-a-grown-base-is-refused
  ;; A fork keys its records, and its excepts' targets, by handle.  Remounted over a base
  ;; that has since grown into the handles the fork minted, the fork's record at each
  ;; shared handle would win the read and hide the base sentence there — so the remount
  ;; is refused, naming the handles, and the fork's directory is left free.
  (let [n     (gensym)
        base  (fresh-base n)
        grown (populate! (doto (v/open-kb {:backend :memory :space [::grown n] :recover? false})
                           (v/clear!)))
        dir   (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f  (v/fork base {:backend :disk-log :dir dir})
            _  (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
            h2 (v/assert f '(dog Fido) 'CxOverlay {:strength :monotonic})]
        (v/assert f (list 'except (list 'sentexHandle h2)) 'CxOverlay)
        (v/retract! f h2)
        (v/close! f))
      (doseq [s '[(dog Ace) (dog Bo) (dog Cy) (dog Di) (dog Ed) (dog Flo)]]
        (v/assert grown s 'CxOverlay {:strength :monotonic}))
      (testing "over the grown base, the remount is refused and names the shared handles"
        (let [e (try (v/fork grown {:backend :disk-log :dir dir}) nil
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= :fork-base-overlap (:type (ex-data e))))
          (is (seq (:handles (ex-data e))))
          (is (every? #(or (p/get-sentex (:records grown) %) (p/get-justification (:records grown) %))
                      (:handles (ex-data e)))
              "each named handle is one the grown base holds")
          (is (empty? (disk/opened dir)) "and the refused mount holds no lock on the fork's directory")))
      (testing "the refusal releases the fork's directory, and the fork is intact over its own base"
        (let [f2 (v/fork base {:backend :disk-log :dir dir})]
          (is (= '#{(dog Muffet) (dog Rex)}
                 (sentences (v/sentexes-matching f2 '(dog ?x) 'CxOverlay))))
          (v/close! f2)))
      (testing "a fork that minted nothing remounts over a grown base"
        (let [dir2 (tu/tmpdir "vaelii-overlay-")]
          (try
            (v/close! (v/fork base {:backend :disk-log :dir dir2}))
            (let [f3 (v/fork grown {:backend :disk-log :dir dir2})]
              (is (contains? (sentences (v/sentexes-matching f3 '(dog ?x) 'CxOverlay)) '(dog Flo)))
              (v/close! f3))
            (finally (disk/close-dir! dir2) (tu/rm-rf! dir2)))))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! grown)
        (v/clear! base)))))

(defn- grown-base
  "The populated base again on its own space, opened with `:fork-dirs` `dirs`, plus `ss`."
  [n tag dirs ss]
  (let [kb (populate! (doto (v/open-kb {:backend :memory :space [tag n] :recover? false
                                        :fork-dirs dirs})
                        (v/clear!)))]
    (doseq [s ss] (v/assert kb s 'CxOverlay {:strength :monotonic}))
    kb))

(defn- index-against-reindex
  "The keys at which the fork `f`'s merged index differs from the one `reindex` rebuilds from
  the same records, outside the re-check index, which a write may leave a superset of.
  Reindexes `f`."
  [f]
  (let [entries #(into {} (remove (fn [[k _]] (#{:exception-index :exception-keys} (first k))))
                       (p/kv-entries (mount/kv-backend-of (:index f))))
        before  (entries)
        after   (do (v/reindex f) (entries))]
    (filterv #(not= (before %) (after %)) (into (set (keys before)) (keys after)))))

(deftest a-key-a-fork-emptied-takes-the-members-a-grown-base-adds
  ;; Retracting the only `ownerOf` empties that key in the fork, and the base then gains
  ;; `(ownerOf Bob Fido)`.  The fork minted nothing, so the base needs no `:fork-dirs`.
  (let [n     (gensym)
        base  (fresh-base n)
        grown (grown-base n ::grown [] '[(ownerOf Bob Fido)])
        dir   (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/retract! f (v/handle-of f '(ownerOf Ann Muffet) 'CxOverlay))
        (v/close! f))
      (let [f (v/fork grown {:backend :disk-log :dir dir})]
        (is (= '#{(ownerOf Bob Fido)} (sentences (v/sentexes-matching f '(ownerOf ?x ?y) 'CxOverlay))))
        (is (= [] (index-against-reindex f)))
        (v/close! f))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! grown)
        (v/clear! base)))))

(deftest a-reindexed-fork-takes-in-a-grown-bases-records
  ;; `reindex` leaves the fork's index wholly its own, hiding the base's index, so the
  ;; records the base gains enter that index at the reopen.
  (let [n     (gensym)
        base  (fresh-base n)
        grown (grown-base n ::grown [] '[(dog Ace)])
        dir   (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/reindex f)
        (v/close! f))
      (let [f (v/fork grown {:backend :disk-log :dir dir})]
        (is (= '#{(mammal Muffet) (mammal Ace)}
               (sentences (v/sentexes-matching f '(mammal ?x) 'CxOverlay))))
        (is (= [] (index-against-reindex f)))
        (v/close! f))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! grown)
        (v/clear! base)))))

(deftest a-fork-whose-digests-sit-under-the-alternate-key-is-checked-on-remount
  ;; A durable fork's bookkeeping may hold its digested handles under `::ostore/base-pinned`
  ;; rather than `::ostore/base-digested`.  The mount reads both keys: a matching digest
  ;; under the alternate key mounts, and a stale one is refused naming its handle.
  (let [n      (gensym)
        base   (doto (mem/memory-record-store {:space [::alt-key-base n]}) p/clear-records!)
        own    (doto (mem/memory-record-store {:space [::alt-key-fork n]}) p/clear-records!)
        h      (p/put-sentex base {:sentence '(dog Muffet) :context 'CxOverlay})
        digest (fp/record-hash h (p/get-sentex base h))
        meta   (fn [i d]
                 (doto (mem/memory-kv-backend {:space [::alt-key-meta n i]})
                   p/kv-clear!
                   (p/kv-put [::ostore/base-digest h] d)
                   (p/kv-add-to-set ::ostore/base-pinned h)))]
    (testing "a digest that matches the base record mounts"
      (is (some? (ostore/overlay-record-store own base (meta 1 digest)))))
    (testing "a digest that no longer matches is refused, naming the handle"
      (let [e (try (ostore/overlay-record-store own base (meta 2 "stale")) nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :fork-base-overlap (:type (ex-data e))))
        (is (= [h] (:handles (ex-data e))))))))

(deftest a-fork-with-no-recorded-watermark-is-checked-by-content
  ;; A fork mounted before the watermark was recorded has no range to probe, so its own
  ;; records at base handles are compared with the base's: an override is a copy of the
  ;; base record and passes, a record of its own at a handle the base now holds does not.
  (let [n     (gensym)
        base  (doto (mem/memory-record-store {:space [::legacy-base n]}) p/clear-records!)
        own   (doto (mem/memory-record-store {:space [::legacy-fork n]}) p/clear-records!)
        meta  #(doto (mem/memory-kv-backend {:space [::legacy-meta n %]}) p/kv-clear!)
        h     (p/put-sentex base {:sentence '(dog Muffet) :context 'CxOverlay})]
    (testing "an override that differs only in strength mounts"
      (p/put-sentex own {:id h :sentence '(dog Muffet) :context 'CxOverlay :strength :monotonic})
      (is (some? (ostore/overlay-record-store own base (meta 1)))))
    (testing "a different record at a base handle is refused"
      (p/put-sentex own {:id h :sentence '(dog Rex) :context 'CxOverlay})
      (let [e (try (ostore/overlay-record-store own base (meta 2)) nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :fork-base-overlap (:type (ex-data e))))
        (is (= [h] (:handles (ex-data e))))))))

(deftest a-reserving-record-store-issues-no-handle-in-a-reserved-range
  (doseq [backend [:memory :disk-log]]
    (let [dir (tu/tmpdir "vaelii-reserve-")
          kb  (doto (v/open-kb (merge {:backend backend :recover? false}
                                      (if (= :disk-log backend) {:dir dir} {:space [::reserving (gensym)]})))
                (v/clear!))]
      (try
        (p/reserve-handles! (:records kb) [[3 8] [8 10] [20 22]])
        (let [hs (vec (repeatedly 15 #(p/next-id (:records kb))))]
          (is (= [1 2 10 11 12 13 14 15 16 17 18 19 22 23 24] hs) (str backend)))
        (finally (v/clear! kb) (v/close! kb) (tu/rm-rf! dir))))))

(deftest a-base-opened-with-its-forks-directories-issues-none-of-their-handles
  (let [n       (gensym)
        dirs    [(tu/tmpdir "vaelii-overlay-") (tu/tmpdir "vaelii-overlay-")]
        rebuilt (fn [i opts]
                  (let [kb (populate! (doto (v/open-kb (merge {:backend :memory :space [::reserved n i]
                                                               :recover? false}
                                                              opts))
                                        (v/clear!)))]
                    [kb (set (for [s '[(dog Ace) (dog Bo) (dog Cy)]]
                               (v/assert kb s 'CxOverlay {:strength :monotonic})))]))
        held    (fn [f] (let [r (:overlay (:records f))]
                          (into (set (p/sentex-ids r)) (p/justification-ids r))))]
    (try
      (let [base  (fresh-base n)
            [a b] (map #(v/fork base {:backend :disk-log :dir %}) dirs)]
        (doseq [[i f] (map vector (range 6) (cycle [a b]))]
          (v/assert f (list 'dog (symbol (str "Pup" i))) 'CxOverlay {:strength :monotonic}))
        (let [fork-held (into (held a) (held b))]
          (run! v/close! [a b])
          (v/clear! base)
          (let [[with-dirs grown] (rebuilt 1 {:fork-dirs dirs})]
            (is (seq fork-held))
            (is (empty? (filter fork-held grown)) "the grown base's new handles are none of the forks'")
            (v/clear! with-dirs))
          (run! disk/close-dir! dirs)
          (let [[without grown] (rebuilt 2 {})]
            (is (seq (filter fork-held grown)) "without the directories the base issues the forks' handles")
            (v/clear! without))))
      (finally
        (run! disk/close-dir! dirs)
        (run! tu/rm-rf! dirs)))))

(deftest a-durable-fork-records-its-bases-content-end-and-block-digests
  (let [base (fresh-base (gensym))
        dir  (tu/tmpdir "vaelii-overlay-")
        recs (:records base)
        expect (fn []
                 (let [ds (concat (for [h (p/sentex-ids recs)] [h (fp/record-hash h (p/get-sentex recs h))])
                                  (for [h (p/justification-ids recs)]
                                    [h (fp/justification-hash h (p/get-justification recs h))]))
                       end (inc (long (apply max (map first ds))))]
                   [end (reduce (fn [v [h d]] (update v (quot h 1024) #(unchecked-add (long %) (long d))))
                                (vec (repeat (quot (+ end 1023) 1024) 0)) ds)]))
        summary (fn [f] (let [m (:meta-kv (:records f))]
                          [(p/kv-get m ::ostore/base-end) (p/kv-get m ::ostore/base-blocks)]))]
    (try
      (let [f (v/fork base)]
        (is (= [nil nil] (summary f)) "an ephemeral fork records none")
        (v/close! f))
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (is (= (expect) (summary f)))
        (v/close! f))
      (v/assert base '(dog Ace) 'CxOverlay {:strength :monotonic})
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (is (= (expect) (summary f)) "a remount over a grown base records it again")
        (v/close! f))
      (finally (disk/close-dir! dir) (tu/rm-rf! dir) (v/clear! base)))))

(deftest fork-dirs-is-refused-where-no-store-can-skip-handles
  (let [base (fresh-base (gensym))
        dir  (tu/tmpdir "vaelii-overlay-")]
    (try
      (is (= :unknown-option
             (:type (ex-data (try (v/open-kb {:space [::bad-fork-dirs] :fork-dirs dir}) nil
                                  (catch clojure.lang.ExceptionInfo e e)))))
          "a single directory rather than a sequence")
      (is (= :unknown-option
             (:type (ex-data (try (kb/open-kb {:records :overlay :index :overlay
                                               :base-stores {:records (:records base)
                                                             :index (:index base)
                                                             :clock (:clock base)}
                                               :overlay {:backend :memory :space [::fork-of (gensym)]}
                                               :fork-dirs [dir] :recover? false}
                                              v/recover v/reindex)
                                  nil
                                  (catch clojure.lang.ExceptionInfo e e)))))
          "on a fork's own KB")
      (finally (tu/rm-rf! dir) (v/clear! base)))))

;; A durable fork reopened over a base grown since; `index-against-reindex` closes each case.

(deftest a-durable-fork-reopens-over-a-base-grown-by-appending
  (let [n     (gensym)
        base  (fresh-base n)
        dir   (tu/tmpdir "vaelii-overlay-")
        asked '[(dog Muffet) (ownerOf Ann Muffet) (mammal Rex)]
        answers (fn [f] (mapv #(boolean (seq (v/sentexes-matching f % 'CxOverlay))) asked))
        [held before] (let [f (v/fork base {:backend :disk-log :dir dir})]
                        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
                        (v/retract! f (v/handle-of f '(ownerOf Ann Muffet) 'CxOverlay))
                        (v/assert f (list 'except (list 'sentexHandle (v/handle-of f '(dog Muffet) 'CxOverlay)))
                                  'CxOverlay)
                        (let [r (:overlay (:records f))
                              held (into {} (map (juxt identity #(p/get-sentex r %))) (p/sentex-ids r))]
                          (v/close! f)
                          [held (answers (v/fork base {:backend :disk-log :dir dir}))]))
        _     (disk/close-dir! dir)
        grown (grown-base n ::grown [dir] '[(dog Ace) (ownerOf Bob Rex)])]
    (try
      (let [f (v/fork grown {:backend :disk-log :dir dir})]
        (is (= held (into {} (map (juxt key #(p/get-sentex (:records f) (key %)))) held))
            "every handle the fork minted holds the record it held")
        (is (= before (answers f)) "the fork's removal, except and firing apply as they did")
        (is (every? #(seq (v/sentexes-matching f % 'CxOverlay)) '[(mammal Ace) (ownerOf Bob Rex)])
            "the fork answers the grown base's sentences")
        (is (= [] (index-against-reindex f)))
        (v/close! f))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! grown)
        (v/clear! base)))))

(deftest sibling-forks-reopened-over-one-rebuilt-base-mint-distinct-handles
  (let [n     (gensym)
        base  (fresh-base n)
        dirs  [(tu/tmpdir "vaelii-overlay-") (tu/tmpdir "vaelii-overlay-")]]
    (try
      (doseq [[d s] (map vector dirs '[(dog Pip) (dog Pop)])]
        (let [f (v/fork base {:backend :disk-log :dir d})]
          (v/assert f s 'CxOverlay {:strength :monotonic})
          (v/close! f)))
      (let [grown (grown-base n ::grown dirs '[(dog Ace)])
            [a b] (mapv #(v/fork grown {:backend :disk-log :dir %}) dirs)
            new   (mapv #(v/assert %1 %2 'CxOverlay {:strength :monotonic}) [a b] '[(dog Ann) (dog Bea)])]
        (try
          (is (apply not= new))
          (is (not-any? #(p/get-sentex (:records grown) %) new) "neither is a base handle")
          (is (every? #(seq (v/sentexes-matching % '(mammal Ace) 'CxOverlay)) [a b]))
          (finally (run! v/close! [a b]) (v/clear! grown))))
      (finally
        (run! disk/close-dir! dirs)
        (run! tu/rm-rf! dirs)
        (v/clear! base)))))

(deftest a-reopen-fires-rules-between-the-fork-and-the-records-the-base-gained
  (let [n     (gensym)
        base  (fresh-base n)
        dir   (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert-rule f '[(cat ?x)] '(pet ?x) 'CxOverlay {:direction :forward})
        (v/assert f '(bird Tweety) 'CxOverlay {:strength :monotonic})
        (v/assert f '(exceptWhen (flightless ?x) (set/defaultRule (set/forwardRule (implies (and (bird ?x)) (flies ?x)))))
                  'CxOverlay)
        (v/assert f '(penguin Tweety) 'CxOverlay {:strength :monotonic})
        (is (seq (v/sentexes-matching f '(flies Tweety) 'CxOverlay)))
        (v/close! f))
      (let [grown (grown-base n ::grown [dir] '[(cat Tom) (genl penguin flightless)])
            _     (v/assert-rule grown '[(bird ?x)] '(feathered ?x) 'CxOverlay {:direction :forward})
            f     (v/fork grown {:backend :disk-log :dir dir})]
        (try
          (is (seq (v/sentexes-matching f '(pet Tom) 'CxOverlay)) "a fork rule fires over a base arrival")
          (is (seq (v/sentexes-matching f '(feathered Tweety) 'CxOverlay)) "an arriving rule fires over a fork fact")
          (is (empty? (v/sentexes-matching f '(flies Tweety) 'CxOverlay))
              "an arriving genl edge re-checks the fork's firings")
          (is (nil? (rebase/firings-owed f)) "and the firings are not owed again")
          (finally (v/close! f) (v/clear! grown))))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

(defn- load-base!
  "Assert `items` into `kb` in order: a sentence at `:monotonic`, `[:default s]` at
  `:default`, or `[:rule antecedents consequent]` a forward rule."
  [kb items]
  (doseq [i items]
    (cond (= :rule (first i))    (v/assert-rule kb (nth i 1) (nth i 2) 'CxOverlay {:direction :forward})
          (= :default (first i)) (v/assert kb (second i) 'CxOverlay)
          :else                  (v/assert kb i 'CxOverlay {:strength :monotonic})))
  kb)

(defn- base-in
  "A base on its own space holding `items` in that order, opened with `:fork-dirs` `dirs`."
  [items dirs]
  (load-base! (doto (v/open-kb {:backend :memory :space [::base-in (gensym)] :recover? false
                                :fork-dirs dirs})
                (v/clear!))
              items))

(def ^:private named-base
  "A base whose records `fork-writes!` names.  It removes one, releases one's premise mark,
  strengthens one and excepts one.  Its denial clashes with one, and a justification of its
  names a base rule firing over a fork fact.  It names nothing of the last one."
  '[(genl dog animal) [:rule [(dog ?x)] (mammal ?x)] (dog Muffet) (ownerOf Ann Muffet)
    (mammal Muffet) [:default (cat Felix)] (dog Bo) [:default (likes Ann Bob)] (ownerOf Bob Fido)])

(defn- fork-writes!
  "The writes each case makes in a fork of `named-base`, by content; the except only where
  the base holds the record it names."
  [f]
  (let [h #(v/handle-of f % 'CxOverlay)]
    (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
    (v/retract! f (h '(ownerOf Ann Muffet)))
    (v/retract! f (h '(mammal Muffet)))
    (v/assert f '(cat Felix) 'CxOverlay {:strength :monotonic})
    (when-let [bo (h '(dog Bo))] (v/assert f (list 'except (sx/sentex-handle bo)) 'CxOverlay))
    (v/assert f '(not (likes Ann Bob)) 'CxOverlay {:strength :monotonic})
    (v/assert-rule f '[(cat ?x)] '(pet ?x) 'CxOverlay {:direction :forward})
    f))

(defn- by-content
  "`form` with each handle it names given as the content `kb` holds there, so two KBs holding
  one content at different handles compare equal."
  [kb form]
  (let [at #(when-let [r (p/get-sentex (:records kb) %)]
              [(by-content kb (sx/sentence-of r)) (:context r)])]
    (cond (sx/sentex-handle? form) (list 'sentexHandle (at (sx/handle-id form)))
          (and (seq? form) (= 'except (first form)) (integer? (second form))) (list 'except (at (second form)))
          (sequential? form) (apply list (map #(by-content kb %) form))
          :else form)))

(defn- beliefs
  "The content of each sentex `kb` believes in the context it is stored in (`by-content`)."
  [kb]
  (into #{} (keep #(when-let [r (p/get-sentex (:records kb) %)]
                     (when (v/believed? kb % (:context r))
                       [(by-content kb (sx/sentence-of r)) (:context r)])))
        (p/sentex-ids (:records kb))))

(defn- premises
  "`{content strength}` over `kb`'s premises (`by-content`)."
  [kb]
  (into {} (keep #(when-let [r (p/get-sentex (:records kb) %)]
                    [[(by-content kb (sx/sentence-of r)) (:context r)] (p/premise-strength (:records kb) %)]))
        (p/premise-ids (:records kb))))

(defn- minted-content
  "`{handle content}` for each record the fork `f` holds at a handle its base does not."
  [f base]
  (into {} (keep #(when-not (p/get-sentex (:records base) %)
                    [% (by-content f (sx/sentence-of (p/get-sentex (:records f) %)))]))
        (p/sentex-ids (:overlay (:records f)))))

(defn- names-held?
  "Does every record `form` names (`by-content`) sit in `base` or among `contents`?"
  [base contents form]
  (every? (fn [x] (or (not (and (seq? x) (= 'sentexHandle (first x)) (vector? (second x))))
                      (let [[s c] (second x)] (or (contains? contents s) (v/handle-of base s c)))))
          (tree-seq sequential? seq form)))

(defn- same-as-a-fresh-fork
  "Reopen the durable fork at `dir`, written over another base, over `base`.  Check it
  against a fork of `base` given `fork-writes!` from scratch: the same beliefs and premises,
  and every handle the fork minted holding its content unless that names a record `base`
  lacks.  Then check its index against a reindex's."
  [base dir minted]
  (let [fresh (fork-writes! (v/fork base))
        f     (v/fork base {:backend :disk-log :dir dir})
        held  (into {} (filter #(names-held? base (set (vals minted)) (val %))) minted)]
    (try
      (is (= (beliefs fresh) (beliefs f)) "the beliefs of a fork written over this base")
      (is (= (premises fresh) (premises f)) "its premises, the strengthened and the released ones included")
      (is (= held (select-keys (minted-content f base) (keys minted)))
          "every handle the fork minted holds what it held, and one naming a lost record is gone")
      (is (empty? (v/sentexes-matching f '(ownerOf Ann Muffet) 'CxOverlay)) "the removal applies")
      (is (empty? (v/sentexes-matching f '(dog Bo) 'CxOverlay)) "the except applies")
      (is (= [] (index-against-reindex f)))
      (finally (v/close! fresh) (v/close! f) (disk/close-dir! dir)))))

(defn- reopen-over-each!
  "For each of `orders`, the load order of a changed base: write `fork-writes!` in a durable
  fork of `named-base`, run `between` on it before it closes, then reopen it over that base
  (`same-as-a-fresh-fork`)."
  ([orders] (reopen-over-each! orders (constantly nil)))
  ([orders between]
   (doseq [items orders]
     (let [dir  (tu/tmpdir "vaelii-overlay-")
           base (base-in named-base [])]
       (try
         (let [f      (fork-writes! (v/fork base {:backend :disk-log :dir dir}))
               minted (minted-content f base)]
           (between f)
           (v/close! f)
           (disk/close-dir! dir)
           (let [b (base-in items [dir])]
             (try (same-as-a-fresh-fork b dir minted) (finally (v/clear! b)))))
         (finally (disk/close-dir! dir) (tu/rm-rf! dir) (v/clear! base)))))))

(deftest a-durable-fork-reopens-over-a-base-that-gained-records-in-the-middle-of-its-load-order
  (let [[head tail] (split-at 4 named-base)
        gained      '[(dog Ace) (cat Tom) (ownerOf Bob Rex)]]
    (reopen-over-each! [(concat head gained tail)
                        (concat (reverse tail) gained (reverse head))])))

(deftest a-durable-fork-reopens-over-a-base-rebuilt-in-another-order
  (reopen-over-each! [(reverse named-base)
                      (let [[head tail] (split-at 3 named-base)] (concat tail head))]))

(deftest a-durable-fork-reopens-over-a-base-edited-in-place-at-an-unchanged-record-count
  ;; the edited record is one the fork does not name, so only the base's summary moves
  (let [edited (conj (pop named-base) '(cat Tom))
        nexts  (for [items [named-base edited]]
                 (let [b (base-in items [])] (try (p/next-id (:records b)) (finally (v/clear! b)))))]
    (is (apply = nexts))
    (reopen-over-each! [edited (reverse edited)])))

(deftest a-reopen-voids-what-names-a-base-record-the-rebuilt-base-no-longer-holds
  (let [kept (remove #{'(dog Bo) [:default '(likes Ann Bob)]} named-base)]
    (reopen-over-each! [(reverse kept) (concat (rest kept) [(first kept)])])))

(deftest a-reindexed-fork-reopens-over-a-base-changed-below-its-end
  ;; `reindex` leaves the fork's index wholly its own: it holds a copy of the base's
  ;; postings at the handles they had then.  The reopen's catch-up posts the merged records
  ;; over that copy, and aligns no difference of the fork's index half.
  (reopen-over-each! [(reverse named-base)
                      (let [[head tail] (split-at 3 named-base)] (concat tail head))]
                     v/reindex))

(deftest a-mount-over-an-unchanged-base-reads-no-base-record
  (let [dir  (tu/tmpdir "vaelii-overlay-")
        base (base-in named-base [])]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(cat Tom) 'CxOverlay {:strength :monotonic})  ; no base rule reads cat
        (v/close! f))
      (disk/close-dir! dir)
      (let [b (base-in named-base [dir])]
        (try
          (prof/start)
          (let [f (v/open-kb {:records :overlay :index :overlay
                              :base-stores {:records (:records b) :index (:index b)
                                            :clock (:clock b)}
                              :overlay {:backend :disk-log :dir dir}
                              :recover? false})]
            (is (zero? (reduce + 0 (vals (:fetches (prof/stop)))))
                "the mount read no base record")
            (is (some? (v/handle-of f '(cat Tom) 'CxOverlay)))
            (v/close! f))
          (let [backend (summary/family-backend (:index b))]
            (p/kv-delete backend [:base-summary :end])  ; no summary: the walk is the fallback
            (p/kv-delete backend [:base-summary :count]))
          (let [f (v/fork b {:backend :disk-log :dir dir})]
            (is (some? (v/handle-of f '(cat Tom) 'CxOverlay)))
            (v/close! f))
          (finally (v/clear! b))))
      (finally (disk/close-dir! dir) (tu/rm-rf! dir) (v/clear! base)))))

(deftest the-stored-summary-is-a-function-of-the-records
  (doseq [order [[0 1 2] [2 1 0] [1 2 0]]]          ; each order retracts the second fact
    (tu/with-terms [gsd_dog gsd_cat gsdOwnerOf A B]
      (let [base  (doto (v/open-kb {:backend :memory :space [::summary (gensym)]
                                    :recover? false})
                    (v/clear!))
            facts [(list gsd_dog A) (list gsd_cat B) (list gsdOwnerOf A B)]
            agree (fn []
                    (let [stored (summary/stored (:index base))
                          walked (summary/walk (:records base))]
                      (is (= (:blocks walked) (:blocks stored))
                          "the family's sums are the walk's")
                      (is (= (:count stored)
                             (+ (cap/count-sentexes (:records base))
                                (cap/count-justifications (:records base))))
                          "the family counted every record")))]
        (try
          (doseq [i order] (v/assert base (nth facts i) 'CxOverlay {:strength :monotonic}))
          (agree)
          (v/retract! base (v/handle-of base (nth facts 1) 'CxOverlay))
          (agree)
          (finally (v/clear! base)))))))

(deftest a-mount-over-a-sparse-base-probes-no-handle-without-a-record
  (let [index   {:backend (mem/memory-kv-backend {:space [::sparse-index (gensym)]})}
        base    (summary/wrap (mem/memory-record-store {:space [::sparse-base (gensym)]})
                              index :memory)
        meta    (mem/memory-kv-backend {:space [::sparse-meta (gensym)]})
        overlay (mem/memory-record-store {:space [::sparse-overlay (gensym)]})]
    (p/put-sentex base {:sentence '(dog Muffet) :context 'CxOverlay})
    (p/put-sentex base {:sentence '(dog Fido) :context 'CxOverlay})
    (p/put-sentex base {:sentence '(dog Rex) :context 'CxOverlay})
    (let [f (ostore/overlay-record-store overlay base meta false nil true index)]
      (p/put-sentex f {:sentence '(cat Tom) :context 'CxOverlay}))
    (p/put-sentex base {:id 2000 :sentence '(dog Ace) :context 'CxOverlay})
    (let [reads (atom #{})
          recs  #_{:clj-kondo/ignore [:missing-protocol-method]}
          (reify p/RecordStore
            (get-sentex [_ id] (swap! reads conj id) (p/get-sentex base id))
            (get-justification [_ id] (swap! reads conj id) (p/get-justification base id))
            (sentex-ids [_] (p/sentex-ids base))
            (justification-ids [_] (p/justification-ids base))
            (next-id [_] (p/next-id base)))
          f     (ostore/overlay-record-store overlay recs meta false nil true index)]
      (is (= [2000] (:arrivals (ostore/follow-owed f))) "the one record the base gained")
      (is (<= (count @reads) (+ (cap/count-sentexes base) (cap/count-justifications base)))
          "no handle without a record is probed"))))

(deftest a-fork-holding-digests-names-its-base-handles-at-its-first-accepted-mount
  ;; the bookkeeping is rewritten to hold digests for the handles its sets list, alone
  (let [dir  (tu/tmpdir "vaelii-overlay-")
        base (base-in named-base [])
        recs (:records base)
        dig  #(if-let [sx (p/get-sentex recs %)]
                (fp/record-hash % sx)
                (fp/justification-hash % (p/get-justification recs %)))]
    (try
      (let [f      (fork-writes! (v/fork base {:backend :disk-log :dir dir}))
            minted (minted-content f base)
            m      (:meta-kv (:records f))
            sets   (mapcat #(p/kv-members m %) [::ostore/sentex-tombstoned ::ostore/justification-tombstoned
                                                ::ostore/provenance-tombstoned ::ostore/premise-released])]
        (doseq [h (p/kv-members m ::ostore/base-named)] (p/kv-delete m [::ostore/base-content h]))
        (doseq [h sets :when (or (p/get-sentex recs h) (p/get-justification recs h))]
          (p/kv-put m [::ostore/base-digest h] (dig h))
          (p/kv-add-to-set m ::ostore/base-digested h))
        (p/kv-delete m ::ostore/base-named)
        (p/kv-delete m ::ostore/names-complete)
        (v/close! f)
        (disk/close-dir! dir)
        (let [f (v/fork base {:backend :disk-log :dir dir})]
          (is (ostore/names-complete? (:records f)))
          (is (empty? (p/kv-members (:meta-kv (:records f)) ::ostore/base-digested)))
          (v/close! f))
        (disk/close-dir! dir)
        (let [turned (base-in (reverse named-base) [dir])]
          (try (same-as-a-fresh-fork turned dir minted) (finally (v/clear! turned)))))
      (finally (disk/close-dir! dir) (tu/rm-rf! dir) (v/clear! base)))))

(deftest a-reopen-a-crash-cut-finishes-at-the-next-one
  ;; The catch-up's ops are recorded before they are applied, and a reopen that finds them
  ;; recorded applies them again before it reads the fork's index.
  (let [n     (gensym)
        base  (fresh-base n)
        dir   (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        (v/retract! f (v/handle-of f '(ownerOf Ann Muffet) 'CxOverlay))
        (v/close! f))
      (let [grown (grown-base n ::grown [dir] '[(dog Ace) (ownerOf Bob Rex)])]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cut"
                              (with-redefs [ostore/end-follow! (fn [_] (throw (ex-info "cut" {})))]
                                (v/fork grown {:backend :disk-log :dir dir}))))
        (disk/close-dir! dir)
        (let [f (v/fork grown {:backend :disk-log :dir dir})]
          (is (= '#{(ownerOf Bob Rex)} (sentences (v/sentexes-matching f '(ownerOf ?x ?y) 'CxOverlay))))
          (is (seq (v/sentexes-matching f '(mammal Ace) 'CxOverlay)))
          (is (= [] (index-against-reindex f)))
          (v/close! f))
        (v/clear! grown))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

(deftest close-releases-a-durable-forks-own-directory-and-never-the-bases
  ;; `v/close!` on the fork, not `disk/close-dir!` on the path — the fork's writable half
  ;; takes the same exclusive lock and holds the same handles as any durable KB, so
  ;; without a `:dir` of its own the directory could not be handed on short of exiting
  ;; the JVM.  A second open of the same directory is the proof the lock came back.
  (let [base (fresh-base 9)
        dir  (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        ;; canonical both sides — the store canonicalizes, so `/var` arrives as `/private/var`
        (is (= (.getCanonicalPath (File. (str dir)))
               (.getCanonicalPath (File. (str (:dir f)))))
            "a durable fork carries its own directory")
        (v/close! f))
      (testing "the directory is free, so it mounts again"
        (let [f2 (v/fork base {:backend :disk-log :dir dir})]
          (is (= '#{(dog Muffet) (dog Rex)}
                 (sentences (v/sentexes-matching f2 '(dog ?x) 'CxOverlay)))
              "with both halves of the merged contents intact")
          (v/close! f2)))
      (testing "and the base is untouched — it is mounted read-only and shared"
        (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay)))))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

;; ---- the empty-base degeneracy, at KB level -------------------------------

(deftest a-fork-of-an-empty-base-is-an-ordinary-kb
  ;; The suite-parity run in miniature: with nothing to merge, every code path above
  ;; must reduce to the plain backend's.  (`VAELII_TEST_BACKEND=overlay` runs the whole
  ;; suite this way — see scripts/test-backends.sh.)
  (let [base (doto (v/open-kb (assoc (base-opts 9) :recover? false)) (v/clear!))
        f    (v/fork base)]
    (tu/with-terms [dog Muffet CxThis]
      (v/assert f (list 'genl dog 'thing) CxThis {:strength :monotonic})
      (v/assert-rule f [(list dog '?x)] (list 'mammal '?x) CxThis {:direction :forward})
      (v/assert f (list dog Muffet) CxThis {:strength :monotonic})
      (is (= 1 (count (v/sentexes-matching f (list dog '?x) CxThis))))
      (is (= #{(list 'mammal Muffet)} (sentences (v/sentexes-matching f (list 'mammal '?x) CxThis))))
      (is (v/isa? f Muffet 'thing))
      (v/retract! f (v/handle-of f (list dog Muffet) CxThis))
      (is (empty? (v/sentexes-matching f (list 'mammal '?x) CxThis)) "and retraction sweeps"))
    (is (zero? (v/sentex-count base)) "the empty base stayed empty")
    (v/clear! f)))

(deftest a-fork-inherits-the-naming-policy
  ;; A fork is a hypothesis over the base's own content, so it has to hold that content
  ;; to the base's conventions.  A fork that quietly held a lenient corpus to `:strict`
  ;; answers a different question from the one the caller asked, and nothing in the call
  ;; says so.
  (let [base (doto (v/open-kb (assoc (base-opts 10) :naming :warn :recover? false))
               (v/clear!))]
    (try
      (let [f (v/fork base)]
        (is (= :warn (:naming f)))
        (v/clear! f))
      (testing "and the fork's own opts still win"
        (let [g (v/fork base {:naming :strict})]
          (is (= :strict (:naming g)))
          (v/clear! g)))
      (finally (v/clear! base)))))

(deftest defaulting-onto-the-shared-ram-space-twice-is-noticed
  ;; Naming the space is the ordinary way to say which store a KB is on; naming
  ;; *neither* it nor a directory is the default — and doing that twice
  ;; is one store behind two KB values, which is what `(def kb2 (open-kb {}))` looks
  ;; like when a REPL means "start clean".  The second KB recovers the first's records,
  ;; and thereafter a write through either is invisible to the other, since belief is
  ;; per-KB.  Both answers are legitimate values, so only a warning can say it.
  ;;
  ;; The counter rather than the log line: nothing in this suite captures trove output,
  ;; and the guard's whole decision is which opts maps it counts.  Space 0 is never
  ;; opened here — it is outside the suite's block (testing.md).
  (let [counter  @#'kb/default-ram-space-opens
        note!    #'kb/note-default-ram-space!
        counted? (fn [opts rkind]
                   (let [before @counter]
                     (note! opts rkind)
                     (not= before @counter)))
        prior    @counter]
    (try
      (testing "an in-RAM open naming no space is counted"
        (reset! counter 0)
        (is (counted? {} :memory))
        (is (counted? {:backend :memory} :memory))
        (is (= 2 @counter)))
      (testing "naming it is deliberate sharing and is not"
        (reset! counter 0)
        (is (not (counted? {:space 2} :memory)))
        (is (not (counted? {:space 0} :memory))
            "writing the default out is how a caller says the sharing is meant")
        (is (zero? @counter)))
      (testing "durable records under a named directory are keyed by it and take a lock, so not those"
        (reset! counter 0)
        (is (not (counted? {:dir "/tmp/whatever"} :disk)))
        (is (zero? @counter)))
      (testing "a disk open naming neither a directory nor a space lands on the default space-0 and is counted"
        (reset! counter 0)
        (is (counted? {:backend :disk-log} :disk))
        (is (= 1 @counter)))
      (testing "counting continues past the second, so the line stays a one-off"
        ;; the warning is keyed to the count reaching exactly 2: a line per open
        ;; would be noise in a process that legitimately opens many
        (reset! counter 0)
        (dotimes [_ 5] (note! {} :memory))
        (is (= 5 @counter)))
      (finally (reset! counter prior)))))

(deftest a-durable-fork-own-index-records-its-layout-and-is-layout-checked
  ;; The fork's own `:disk-log` index half carries the layout sentinel like any plain
  ;; `:disk-log` index: without one, the next `index-layout-version` bump would replay its
  ;; keys cleanly and miss every read whose shape moved — the base gets a clean
  ;; `:stale-index-layout` refusal, and without this the fork got silence.  The half
  ;; is the fork's own to rebuild, so a stale sentinel rebuilds from the fork's own
  ;; records rather than refusing.
  (let [base (fresh-base 9)
        dir  (tu/tmpdir "vaelii-overlay-")]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        (is (.isFile (java.io.File. (str dir "/index/layout.edn")))
            "the fork's own index half gets its sentinel at open"))
      (disk/close-dir! dir)
      ;; a sentinel naming another key layout: the shape an old build's fork leaves behind
      (spit (str dir "/index/layout.edn")
            (pr-str {:index-layout (dec kv/index-layout-version)}))
      (testing "remounted under a moved layout, the fork's own half is rebuilt"
        (let [f2 (v/fork base {:backend :disk-log :dir dir})]
          (is (= '#{(dog Muffet) (dog Rex)}
                 (sentences (v/sentexes-matching f2 '(dog ?x) 'CxOverlay)))
              "the fork-local fact is findable again")
          (is (= (pr-str {:index-layout kv/index-layout-version})
                 (slurp (str dir "/index/layout.edn")))
              "and the sentinel is current")))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

(deftest a-durable-base-under-a-moved-key-layout-is-refused-rather-than-mounted
  ;; `open-kb`'s layout check reads the *fork's* directory, so a base named by `:base` opts
  ;; slips past it — and a mounted index whose key shape moved reads as populated while
  ;; every query whose keys moved answers nothing.  The repair the layout check makes elsewhere is
  ;; a clear-and-rebuild, which is a write, and a base is mounted read-only: so this arm
  ;; refuses and names the directory to open as a KB of its own first.
  (let [dir    (tu/tmpdir "vaelii-overlay-")
        ;; a fresh fork space per call: the clear below marks the fork's space cleared
        ;; for the process, so a fork reopened on it would hide this base
        forked (fn []
                 (try (let [f (v/open-kb {:backend  :overlay
                                          :base     {:backend :disk-log :dir dir}
                                          :overlay  {:backend :memory :space [::fresh-fork (gensym)]}
                                          :recover? false})]
                        (v/clear! f)
                        :mounted)
                      (catch clojure.lang.ExceptionInfo e (ex-data e))))]
    (try
      (let [b (v/open-kb {:backend :disk-log :dir dir :recover? false})]
        (v/assert b '(dog Muffet) 'CxOverlay {:strength :monotonic})
        (is (.isFile (java.io.File. (str dir "/index/layout.edn")))
            "the base's own open wrote it"))
      (disk/close-dir! dir)
      (is (= :mounted (forked)) "a current sentinel is what a fork mounts over")
      (disk/close-dir! dir)
      ;; the sentinel an older build's key layout leaves behind
      (spit (str dir "/index/layout.edn")
            (pr-str {:index-layout (dec kv/index-layout-version)}))
      (let [d (forked)]
        (is (= :stale-index-layout (:type d)))
        (is (= (str dir "/index") (:dir d))
            "naming the directory whose index only its own KB may rebuild"))
      (testing "and opening that directory as a KB is what repairs it"
        (disk/close-dir! dir)
        (v/open-kb {:backend :disk-log :dir dir :recover? :auto})
        (disk/close-dir! dir)
        (is (= (pr-str {:index-layout kv/index-layout-version})
               (slurp (str dir "/index/layout.edn"))))
        (is (= :mounted (forked)) "after which the fork mounts"))
      (finally (disk/close-dir! dir) (tu/rm-rf! dir)))))

(deftest a-durable-fork-remount-keeps-its-removals-and-its-merged-counts
  ;; The fork's own index half is its *delta* over the base — delta counters over the
  ;; base counts, and removal records for the inherited postings it took out — so
  ;; the coverage check reads it through the merged mount, against the merged records:
  ;; the own half's counters against the fork's own record count disagree on every
  ;; healthy fork that has written anything, and an own-half rebuild would drop the
  ;; removals and leave own-only counters shadowing the base's.  So a remount under
  ;; `:recover? :auto` — the opts spelling, which runs the coverage check where `fork` passes
  ;; `:recover? false` — rebuilds nothing, the inherited fact the fork retracted stays
  ;; retracted, and the root count is the merged one.
  (let [base   (fresh-base 10)
        dir    (tu/tmpdir "vaelii-overlay-")
        owned  '(ownerOf Ann Muffet)
        logged (atom [])
        rebuilt #{::kb/fork-index-coverage-rebuilt ::kb/fork-index-layout-rebuilt}
        remount! (fn []
                   (reset! logged [])
                   (binding [trove/*log-fn* (fn [_ _ _ id _] (swap! logged conj id))]
                     (v/open-kb {:backend  :overlay
                                 :base     (base-opts 10)
                                 :overlay  {:backend :disk-log :dir dir}
                                 :recover? :auto})))
        check!  (fn [f]
                  (is (nil? (v/handle-of f owned 'CxOverlay))
                      "the inherited fact the fork retracted stays retracted")
                  (is (= '#{(dog Muffet) (dog Rex)}
                         (sentences (v/sentexes-matching f '(dog ?x) 'CxOverlay)))
                      "the inherited and the fork-local fact are both served")
                  (is (= (count (p/sentex-ids (:records f))) (v/sentex-count f))
                      "the root count is the merged record count, not the own half's")
                  (is (= (inc (v/sentex-count base)) (v/sentex-count f))
                      "base, plus (dog Rex) and its mammal conclusion, minus the retracted owner")
                  (is (not-any? rebuilt @logged)
                      "a healthy own half is not rebuilt"))]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        (v/retract! f (v/handle-of f owned 'CxOverlay))
        (is (nil? (v/handle-of f owned 'CxOverlay)) "the fork took the inherited fact out")
        (is (some? (v/handle-of base owned 'CxOverlay)) "and the base still holds it"))
      (disk/close-dir! dir)
      (testing "the first remount"
        (check! (remount!)))
      (disk/close-dir! dir)
      (testing "and the second — a remount writes nothing the coverage check would then misread"
        (check! (remount!)))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

(deftest a-fork-whose-own-index-lost-its-tail-is-rebuilt-on-remount
  ;; the damaged twin of the healthy remount above: the own half's log is shorter than
  ;; its clean marker recorded, so the coverage check rebuilds the merged index
  (let [base   (fresh-base 11)
        dir    (tu/tmpdir "vaelii-overlay-")
        logged (atom [])]
    (try
      (let [f (v/fork base {:backend :disk-log :dir dir})]
        (dotimes [i 12]
          (v/assert f (list 'dog (symbol (str "TmpPup" i))) 'CxOverlay)))
      (disk/close-dir! dir)
      (let [log (java.io.RandomAccessFile. (str dir "/index/kv.log") "rw")]
        (.setLength log (- (.length log) 64))
        (.close log))
      (let [f (binding [trove/*log-fn* (fn [_ _ _ id _] (swap! logged conj id))]
                (v/open-kb {:backend :overlay :base (base-opts 11)
                            :overlay {:backend :disk-log :dir dir} :recover? :auto}))]
        (is (some #{::kb/fork-index-coverage-rebuilt} @logged))
        (is (= 12 (count (filter #(re-find #"^TmpPup" (name (second (:sentence %))))
                                 (v/sentexes-matching f '(dog ?x) 'CxOverlay))))
            "every fork-local fact is served again"))
      (finally
        (disk/close-dir! dir)
        (tu/rm-rf! dir)
        (v/clear! base)))))

;; ---- what the capability entry points read off a fork ----------------------------
;; A fork's record store is a decorator over two others, so the two OPTIONAL capabilities
;; a base may carry have to reach it or be lost at the protocol: the `Tallying` samplers
;; `open-kb` asks before the KB has answered anything, and the `Prefetching` hint a
;; recovery walk gives a store whose fetch is a round trip.  Both are exercised against a
;; base that carries them, since none of the stores the engine ships does.

(defn- watched-base
  "`inner`, carrying the two capabilities a base may have and the engine's own stores do
  not: every prefetch hint recorded into `hints` by kind, and — when `fixed-id` is non-nil — a
  sampler that always names that one handle, so a test can put the base's sample on
  exactly the handle the fork is about to take out rather than hoping it lands there.

  A `reify` rather than a `with-redefs`: a protocol method dispatches on the value's type
  and never reads the var root, so a redef of one intercepts nothing and the test would
  pass for the buggy and the fixed code alike."
  [inner hints fixed-id]
  (reify
    p/RecordStore
    (put-sentex [_ sx] (p/put-sentex inner sx))
    (get-sentex [_ id] (p/get-sentex inner id))
    (delete-sentex! [_ id] (p/delete-sentex! inner id))
    (put-justification [_ d] (p/put-justification inner d))
    (get-justification [_ id] (p/get-justification inner id))
    (delete-justification! [_ id] (p/delete-justification! inner id))
    (next-id [_] (p/next-id inner))
    (put-provenance [_ id prov] (p/put-provenance inner id prov))
    (get-provenance [_ id] (p/get-provenance inner id))
    (delete-provenance! [_ id] (p/delete-provenance! inner id))
    (sentex-ids [_] (p/sentex-ids inner))
    (justification-ids [_] (p/justification-ids inner))
    (mark-premise [_ id st] (p/mark-premise inner id st))
    (unmark-premise! [_ id] (p/unmark-premise! inner id))
    (premise-ids [_] (p/premise-ids inner))
    (premise-strength [_ id] (p/premise-strength inner id))
    (clear-records! [_] (p/clear-records! inner))

    p/Tallying
    (sentex-tally        [_] (cap/count-sentexes inner))
    (justification-tally [_] (cap/count-justifications inner))
    (a-sentex-id         [_] (or fixed-id (cap/some-sentex-id inner)))
    (a-justification-id  [_] (cap/some-justification-id inner))
    (a-premise-id        [_] (or fixed-id (cap/some-premise-id inner)))

    p/Prefetching
    (prefetch-sentexes!       [_ ids] (swap! hints update :sentexes (fnil into []) ids) nil)
    (prefetch-justifications! [_ ids] (swap! hints update :justifications (fnil into []) ids) nil)))

(defn- clear-fork-space!
  "Empty what a `:memory` fork on `(fork-opts n)` keeps between opens: its records, its
  index, and the bookkeeping `mount/meta-kv` holds in a space of its own (tombstones,
  released marks, the cleared flag).  Clearing the records alone leaves a second run's
  fork reading the first run's tombstones."
  [n]
  (p/clear-records! (mem/memory-record-store (fork-opts n)))
  (p/kv-clear! (mem/memory-kv-backend (fork-opts n)))
  (p/kv-clear! (mount/meta-kv :memory (fork-opts n))))

(deftest closing-an-ephemeral-fork-drops-its-space-and-a-named-one-keeps-it
  ;; an ephemeral fork's own half lives on a space the engine allocated and handed to no
  ;; caller, so `close!` drops it; a space the caller named is the remount spelling
  (let [base   (fresh-base 13)
        held   #(set (concat (keys @@#'mem/record-spaces) (keys @@#'mem/index-spaces)))
        before (held)
        f      (v/fork base)
        _      (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
        own    (remove before (held))]
    (v/close! f)
    (is (= [true []] [(boolean (seq own)) (vec (remove before (held)))])
        "the fork held spaces of its own, and close! dropped every one")
    (is (= '#{(dog Muffet)} (sentences (v/sentexes-matching base '(dog ?x) 'CxOverlay)))
        "the base is untouched")
    (clear-fork-space! 14)
    (let [g (v/fork base (fork-opts 14))]
      (v/assert g '(dog Rex) 'CxOverlay {:strength :monotonic})
      (v/close! g)
      (is (contains? (held) (:space (fork-opts 14))) "a named space outlives the close"))
    (clear-fork-space! 14)
    (v/clear! base)))

(deftest a-fork-whose-construction-throws-drops-its-engine-space
  (let [base   (fresh-base 13)
        held   #(set (concat (keys @@#'mem/record-spaces) (keys @@#'mem/index-spaces)))
        before (held)
        thrown (try (with-redefs [kb/register-reasoners! (fn [& _] (throw (ex-info "boom" {})))]
                      (v/fork base))
                    nil
                    (catch clojure.lang.ExceptionInfo e (ex-message e)))]
    (is (= ["boom" []] [thrown (vec (remove before (held)))]))
    (v/clear! base)))

(defn- fork-over
  "A fork whose base records are `store` — the `:base-stores` road `core/fork` takes,
  spelled out so a test can hand in a wrapped base.  The fork's own space starts empty."
  [base store n]
  (clear-fork-space! n)
  (v/open-kb {:backend :overlay
              :base-stores {:records store :index (:index base) :clock (:clock base)}
              :overlay (fork-opts n)
              :recover? :auto}))

(deftest a-forks-sampler-never-names-a-handle-the-merged-contents-dropped
  ;; `Tallying`'s samplers are how `open-kb`'s recovery branch and `kb/write-hazards` ask
  ;; *does this store hold anything* without materializing `base u overlay - tombstoned`.
  ;; So the answer has to be a handle `get-sentex` answers for, and `nil` has to mean
  ;; empty: a fork that deleted the one record its base happened to sample is not an
  ;; empty fork, and reading it as one would skip the recovery that fork needs.
  (let [base    (fresh-base 21)
        before  (base-snapshot base)
        victim  (v/handle-of base '(dog Muffet) 'CxOverlay)
        watched (watched-base (:records base) (atom {}) victim)]
    (testing "the fixed sample holds, so the fallback is under test rather than a coincidence"
      (is (= victim (p/a-sentex-id watched)))
      (is (= victim (p/a-premise-id watched))))

    (testing "a tombstoned base handle is never the sample"
      (let [f    (fork-over base watched 21)
            recs (:records f)]
        (is (= victim (cap/some-sentex-id recs)) "before the retraction it is the sample")
        (v/retract! f victim)
        (let [h (cap/some-sentex-id recs)
              p (cap/some-premise-id recs)]
          (is (some? h) "a fork that deleted one record still holds the rest")
          (is (not= victim h) "and never names the handle it tombstoned")
          (is (contains? (set (p/sentex-ids recs)) h) "the sample is in the merged handle set")
          (is (some? (p/get-sentex recs h)) "and it fetches")
          (is (some? p) "the premise sampler survives the same deletion")
          (is (contains? (set (p/premise-ids recs)) p)))))

    (testing "nor is a released one"
      (let [f    (fork-over base watched 23)
            recs (:records f)]
        (p/unmark-premise! recs victim)
        (let [p (cap/some-premise-id recs)]
          (is (some? p) "releasing one inherited mark does not empty the premise set")
          (is (not= victim p) "and the released handle is not the sample")
          (is (contains? (set (p/premise-ids recs)) p)))))

    (testing "an empty fork over an empty base samples nil, which is what nil means"
      (let [e     (doto (v/open-kb (assoc (base-opts 24) :recover? false)) (v/clear!))
            f     (fork-over e (watched-base (:records e) (atom {}) nil) 24)
            recs  (:records f)]
        (is (nil? (cap/some-sentex-id recs)))
        (is (nil? (cap/some-justification-id recs)))
        (is (nil? (cap/some-premise-id recs)))
        (is (zero? (cap/count-sentexes recs)) "and the merged tally agrees")
        (v/clear! e)))

    (is (= before (base-snapshot base)) "and none of it wrote the base")
    (v/clear! base)))

(deftest a-forks-recovery-walk-hints-the-base-that-can-use-one
  ;; A fork gets its own belief by `recover`ing over the MERGED contents, so it walks every
  ;; record and justification it inherits — which over a base whose fetch is a network
  ;; round trip is the one place `Prefetching` pays for itself.  The decorators are the
  ;; only thing between that walk and the base, so a hint they swallowed would be lost
  ;; with nothing to show it.
  (let [base   (fresh-base 25)
        before (base-snapshot base)
        hints  (atom {})
        f      (fork-over base (watched-base (:records base) hints nil) 25)]
    (testing "the entry point sees the capability through both decorators"
      (is (some? (cap/prefetcher (:records f)))
          "a frozen base's hint is forwarded, not refused at the protocol")
      (is (some? (cap/justification-prefetcher (:records f)))))
    (testing "and the open's own recover used it"
      (is (seq (:justifications @hints))
          "recover walks the merged justifications and hints the base's chunk")
      (is (every? #(contains? (set (p/justification-ids (:records base))) %)
                  (:justifications @hints))
          "every hinted handle is one the base actually holds"))
    (testing "so does the record walk a reindex makes"
      (reset! hints {})
      (v/reindex f)
      (is (seq (:sentexes @hints)) "reindex fetches every live record and hints them")
      (is (= (set (p/sentex-ids (:records f))) (set (:sentexes @hints)))
          "the hint covers the merged handle set, which is what the walk consumes"))
    (is (= before (base-snapshot base)) "and hinting wrote nothing")
    (v/clear! base)))

(deftest every-write-op-on-a-frozen-base-is-refused-by-name
  ;; `a-frozen-base-refuses-every-write` above takes one op per half.  This takes the
  ;; whole list of ops, because invariant 1 of docs/overlay.md is structural rather than
  ;; reviewed: a base shared by N forks is only shared if *nothing* can write it, and a
  ;; single method that forwarded to the base instead of refusing is exactly the hole
  ;; that claim rules out.  Each refusal names the op in `:op`, which is what a caller
  ;; reading the ex-data can act on, so that is what is asserted.
  (let [b   (frozen/frozen-kv (mem/memory-kv-backend {:space [::frozen-ops]}))
        r   (frozen/frozen-records (mem/memory-record-store {:space [::frozen-ops]}))
        ops [["kv-put"               #(p/kv-put b [:x] 1)]
             ["kv-delete"            #(p/kv-delete b [:x])]
             ["kv-increment"         #(p/kv-increment b [:x])]
             ["kv-decrement"         #(p/kv-decrement b [:x])]
             ["kv-add-to-set"        #(p/kv-add-to-set b [:x] 1)]
             ["kv-remove-from-set"   #(p/kv-remove-from-set b [:x] 1)]
             ["kv-batch"             #(p/kv-batch b [[:kv-put [:x] 1]])]
             ["kv-load"              #(p/kv-load b [[[:x] 1]])]
             ["kv-clear!"            #(p/kv-clear! b)]
             ["put-sentex"           #(p/put-sentex r {:sentence '(dog Muffet)})]
             ["delete-sentex!"       #(p/delete-sentex! r 1)]
             ["put-justification"    #(p/put-justification r {:consequent 1})]
             ["delete-justification!" #(p/delete-justification! r 1)]
             ["put-provenance"       #(p/put-provenance r 1 {:informant :test})]
             ["delete-provenance!"   #(p/delete-provenance! r 1)]
             ["mark-premise"         #(p/mark-premise r 1 :default)]
             ["unmark-premise!"      #(p/unmark-premise! r 1)]
             ["clear-records!"       #(p/clear-records! r)]]
        ;; one `is` over the whole table, not one per op: the runners compare a test's
        ;; assertion count across configurations, so it must not read the length of this
        ;; vector
        outcome (into {} (map (fn [[op f]]
                                [op (try (f)
                                         :no-refusal
                                         (catch clojure.lang.ExceptionInfo e (ex-data e)))]))
                      ops)]
    (is (= (into #{} (map first) ops)
           (into #{} (comp (filter (fn [[_ d]] (= :frozen-base (:type d)))) (map key))
                 outcome))
        "every write op on either half refuses as :frozen-base, and none forwards")
    (is (= (into {} (map (fn [[op _]] [op op])) ops)
           (into {} (map (fn [[op d]] [op (:op d)])) outcome))
        "and each refusal names the op the caller called")
    (is (and (nil? (p/kv-get b [:x])) (set? (p/sentex-ids r)))
        "while the reads on both halves still answer")))

(deftest an-overlay-with-nothing-to-fork-is-refused-by-name
  ;; The one mistake the fork API invites: `:overlay` names a decorator, and a decorator
  ;; with nothing under it is not an empty KB — it is a request with a required half
  ;; missing.  Answered with a plain backend it would be a KB that reads and writes
  ;; correctly and forks nothing, which nothing downstream can tell from a fork whose base
  ;; was empty, so the refusal names both ways the base can be given instead.
  (let [d (try (v/open-kb {:backend :overlay :overlay (fork-opts 30) :recover? false})
               nil
               (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :no-base (:type d)) "a fork with no base is refused rather than answered")))

;; ---- a read beside the fork's writer ---------------------------------------

(defn- parking-records
  "A `RecordStore` over `inner` whose `delete-sentex!` and `clear-records!` make their
  write, deliver `parked`, and wait for `release` — the fork's overlay half, held between
  the overlay's write and the fork's next one."
  [inner parked release]
  #_{:clj-kondo/ignore [:missing-protocol-method]}
  (reify p/RecordStore
    (next-id [_] (p/next-id inner))
    (put-sentex [_ sx] (p/put-sentex inner sx))
    (get-sentex [_ id] (p/get-sentex inner id))
    (sentex-ids [_] (p/sentex-ids inner))
    (justification-ids [_] (p/justification-ids inner))
    (delete-sentex! [_ id] (p/delete-sentex! inner id) (deliver parked true) @release nil)
    (get-provenance [_ id] (p/get-provenance inner id))
    (delete-provenance! [_ id] (p/delete-provenance! inner id))
    (clear-records! [_] (p/clear-records! inner) (deliver parked true) @release nil)))

(deftest a-read-beside-a-fork-writer-never-answers-the-base-record-behind-an-override
  ;; The fork overrides a base record, then deletes it or clears.  A read made while the
  ;; overlay's copy is gone and the fork's own bookkeeping is not yet written answers the
  ;; override or nothing — the fork before the call or after it — and never the base's
  ;; record, which the fork never held.
  (doseq [[label op] [["a deletion" (fn [recs h] (p/delete-sentex! recs h))]
                      ["a clear" (fn [recs _] (p/clear-records! recs))]]]
    (testing label
      (let [base    (doto (mem/memory-record-store {:space [::torn-base 1]}) p/clear-records!)
            inner   (doto (mem/memory-record-store {:space [::torn-fork 1]}) p/clear-records!)
            meta    (doto (mem/memory-kv-backend {:space [::torn-meta 1]}) p/kv-clear!)
            h       (p/put-sentex base {:sentence '(dog Muffet) :context 'CxOverlay})
            parked  (promise)
            release (promise)
            recs    (ostore/overlay-record-store (parking-records inner parked release) base meta)]
        (try
          (p/put-sentex recs {:id h :sentence '(dog Rex) :context 'CxOverlay})
          (is (= '(dog Rex) (:sentence (p/get-sentex recs h))) "the override wins the read")
          (let [writer (future (op recs h))]
            (is (deref parked 10000 false) "the writer reached the overlay's write")
            (let [read (:sentence (p/get-sentex recs h))]
              (deliver release true)
              @writer
              (is (not= '(dog Muffet) read) "the read beside the write is not the base's record")
              (is (nil? (p/get-sentex recs h)) "and the finished write leaves nothing at the handle")))
          (finally
            (deliver release true)
            (p/clear-records! base)
            (p/clear-records! inner)
            (p/kv-clear! meta)))))))

;; ---- replacing the base --------------------------------------------------

(defn- dump-of
  "An export dump in a fresh directory of a cleared `:memory` KB on space `sp` holding
  `(dog x)` for each of `names`, asserted in the order given, then each `[sentence opts]`
  of `more`.  `frame`, a rule `assert` expands, is spliced in as one frame
  (`rtt/splice-refused-frame!`)."
  [sp names & [{:keys [more frame]}]]
  (let [src (doto (v/open-kb {:backend :memory :space sp :recover? false}) v/clear!)
        out (str (tu/tmpdir "vaelii-overlay-") "/dump")]
    (doseq [n names] (v/assert src (list 'dog n) 'CxOverlay {:strength :monotonic}))
    (doseq [[s o] more] (v/assert src s 'CxOverlay o))
    (v/export! src out)
    (v/clear! src)
    (when frame (rtt/splice-refused-frame! (File. out) frame 'CxOverlay {:strength :default}))
    out))

(defn- dogs [kb] (sentences (v/sentexes-matching kb '(dog ?x) 'CxOverlay)))

(defn- stop-at [phase]
  (fn [p] (when (= phase p) (throw (ex-info "stopped" {:phase p})))))

(deftest a-rebase-stopped-before-the-replay-asserts-the-forks-writes-at-the-next-open
  ;; the hook's throw leaves the directory as a crash at that phase leaves it
  (doseq [[phase base-dogs] [[:emptied '#{(dog Muffet)}]
                             [:refilled '#{(dog Muffet) (dog Bolt)}]]]
    (testing (name phase)
      (let [dir  (tu/tmpdir "vaelii-overlay-")
            d1   (dump-of [::rebase-src phase 1] '[Muffet Fido])
            d2   (dump-of [::rebase-src phase 2] '[Bolt Fido Muffet])
            opts {:backend :overlay
                  :base    {:backend :disk-log :dir (str dir "/base")}
                  :overlay {:backend :disk-log :dir (str dir "/own")}}]
        (try
          (let [f (v/open-kb opts)]
            (v/import! f d1 {:rebase? true})
            (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic :creator 'Ann})
            (v/retract! f (v/handle-of f '(dog Fido) 'CxOverlay))
            (is (= {:phase phase}
                   (ex-data (try (binding [rebase/*phase-hook* (stop-at phase)]
                                   (v/import! f d2 {:rebase? true}))
                                 nil
                                 (catch clojure.lang.ExceptionInfo e e)))))
            (is (rebase/pending? f) "the stopped rebase left its marker")
            (v/close! f)
            (disk/close-dir! (str dir "/base")))
          (let [f (v/open-kb opts)]
            (try
              (is (= (conj base-dogs '(dog Rex)) (dogs f))
                  "the fork's own fact is back and the base premise it retracted stays retracted")
              (is (= 'Ann (:creator (v/provenance f (v/handle-of f '(dog Rex) 'CxOverlay)))))
              (is (not (rebase/pending? f)) "and the marker is gone")
              (finally (v/close! f) (disk/close-dir! (str dir "/base")))))
          (finally
            (tu/rm-rf! dir)
            (tu/rm-rf! (str (.getParent (java.io.File. ^String d1))))
            (tu/rm-rf! (str (.getParent (java.io.File. ^String d2))))))))))

(deftest a-rebase-stopped-inside-the-import-keeps-the-writes-the-partial-base-cannot-hold
  (let [dir    (tu/tmpdir "vaelii-overlay-")
        d1     (dump-of [::partial-src 1] '[Muffet Yap Zed])
        d2     (dump-of [::partial-src 2] '[Bolt Muffet Yap Zed])
        opts   {:backend :overlay
                :base    {:backend :disk-log :dir (str dir "/base")}
                :overlay {:backend :disk-log :dir (str dir "/own")}}
        stop   (fn before-yap-and-zed [{:keys [phase done total]}]
                 (when (and (= :sentexes phase) (= done (dec total)))
                   (throw (ex-info "stopped" {:phase phase}))))
        except (fn [f] (list 'except (v/sentex-handle (v/handle-of f '(dog Zed) 'CxOverlay))))
        close  (fn [f] (v/close! f) (disk/close-dir! (str dir "/base")))
        stopped-pull (fn [f]
                       (is (= {:phase :sentexes}
                              (ex-data (try (v/import! f d2 {:rebase? true :report-every 1
                                                             :on-progress stop})
                                            nil
                                            (catch clojure.lang.ExceptionInfo e e)))))
                       (close f))
        reopen (fn []
                 (let [logged (atom [])
                       f      (binding [trove/*log-fn*
                                        (fn [_ _ _ id payload]
                                          (when (= ::rebase/pending-replayed id)
                                            (swap! logged conj (:data (force payload)))))]
                                (v/open-kb opts))
                       [r]    @logged]
                   (is (= ['CxSeen] (mapv :context (:unresolved r))) "the open reports the except")
                   (is (= '[[(dog Yap) CxOverlay]] (:kept r)) "and the retraction")
                   (is (rebase/pending? f) "and the marker keeps both")
                   f))]
    (try
      (let [f (v/open-kb opts)]
        (v/import! f d1 {:rebase? true})
        (v/assert f '(genlCx CxSeen CxOverlay))
        (v/assert f (except f) 'CxSeen)
        (v/retract! f (v/handle-of f '(dog Yap) 'CxOverlay))
        (stopped-pull f))
      (stopped-pull (reopen))
      (let [f (reopen)]
        (try
          (v/import! f d2 {:rebase? true})
          (is (= '#{(dog Bolt) (dog Muffet) (dog Zed)} (dogs f)) "the retraction holds")
          (is (v/handle-of f (except f) 'CxSeen) "the except names the new base's record")
          (is (not (rebase/pending? f)))
          (finally (close f))))
      (finally
        (tu/rm-rf! dir)
        (run! #(tu/rm-rf! (str (.getParent (java.io.File. ^String %)))) [d1 d2])))))

(deftest a-stopped-rebase-keeps-a-retraction-whose-sentence-a-non-premise-record-holds
  (doseq [{:keys [row d1 d2 removed writes stop kept]}
          [{:row     :a-fork-rule-derives-it-again-during-the-replay
            :d1      ['[Muffet Yap Zed]] :d2 ['[Bolt Muffet Yap Zed]]
            :removed '(dog Yap)
            :writes  [['(implies (cat ?x) (dog ?x)) {:direction :forward}] ['(cat Yap) {}]]
            :stop    (fn [{:keys [phase done total]}] (and (= :sentexes phase) (= done (dec total))))
            :kept    '[[(dog Yap) CxOverlay]]}
           {:row     :the-stopped-import-stored-an-expanded-form-and-its-premise-mark
            :d1      ['[Muffet] {:more  [['(implies (cat ?x) (animal ?x)) {:direction :forward}]
                                         ['(cat Tom) {}]]
                                 :frame '(implies (pig ?x) (and (dog ?x) (pet ?x)))}]
            :d2      ['[Bolt Muffet] {:more  [['(implies (cat ?x) (animal ?x)) {:direction :forward}]
                                              ['(cat Tom) {}]]
                                      :frame '(implies (pig ?x) (and (dog ?x) (pet ?x)))}]
            :removed '(implies (pig ?x) (pet ?x))
            :stop    (fn [{:keys [phase]}] (= :justifications phase))
            :kept    []}]]
    (testing (name row)
      (let [dir    (tu/tmpdir "vaelii-overlay-")
            d1     (apply dump-of [::kept-src row 1] d1)
            d2     (apply dump-of [::kept-src row 2] d2)
            opts   {:backend :overlay
                    :base    {:backend :disk-log :dir (str dir "/base")}
                    :overlay {:backend :disk-log :dir (str dir "/own")}}
            close  (fn [f] (v/close! f) (disk/close-dir! (str dir "/base")))
            held?  (fn [f] (some->> (v/handle-of f removed 'CxOverlay) (v/premise? f)))]
        (try
          (let [f (v/open-kb opts)]
            (v/import! f d1 {:rebase? true})
            (v/retract! f (v/handle-of f removed 'CxOverlay))
            (doseq [[s o] writes] (v/assert f s 'CxOverlay o))
            (is (= {:phase :stopped}
                   (ex-data (try (v/import! f d2 {:rebase? true :report-every 1
                                                  :on-progress #(when (stop %)
                                                                  (throw (ex-info "stopped" {:phase :stopped})))})
                                 nil
                                 (catch clojure.lang.ExceptionInfo e e)))))
            (close f))
          (let [logged (atom [])
                f      (binding [trove/*log-fn*
                                 (fn [_ _ _ id payload]
                                   (when (= ::rebase/pending-replayed id)
                                     (swap! logged conj (:data (force payload)))))]
                         (v/open-kb opts))]
            (try
              (is (= [kept (boolean (seq kept)) false]
                     [(:kept (first @logged)) (rebase/pending? f) (boolean (held? f))]))
              (v/import! f d2 {:rebase? true})
              (is (= [false false] [(boolean (held? f)) (rebase/pending? f)]))
              (finally (close f))))
          (finally
            (tu/rm-rf! dir)
            (run! #(tu/rm-rf! (str (.getParent (File. ^String %)))) [d1 d2])))))))

(defn- parked-or-done?
  "Has `t` parked on a lock or a condition, or finished?  A rebase hook that waits for this
  lets a read the rebase does not hold off answer from the fork as the phase leaves it."
  [^Thread t]
  (contains? #{Thread$State/WAITING Thread$State/TIMED_WAITING Thread$State/BLOCKED
               Thread$State/TERMINATED}
             (.getState t)))

(deftest a-read-during-a-rebase-answers-the-fork-before-the-rebase-or-after-it
  (doseq [backend [:memory :disk-log] phase [:emptied :refilled]]
    (testing (str (name backend) " " (name phase))
      (let [dir  (tu/tmpdir "vaelii-overlay-")
            d1   (dump-of [::reader-src backend phase 1] '[Muffet Fido])
            d2   (dump-of [::reader-src backend phase 2] '[Bolt Fido Muffet])
            half (fn [k] (if (= :memory backend)
                           {:backend :memory :space [::reader k phase]}
                           {:backend :disk-log :dir (str dir "/" (name k))}))
            f    (v/open-kb {:backend :overlay :base (half :base) :overlay (half :own)})
            read (promise)
            t    (doto (Thread. ^Runnable #(deliver read (dogs f))) (.setDaemon true))]
        (try
          (v/import! f d1 {:rebase? true})
          (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
          (let [before (dogs f)]
            (binding [rebase/*phase-hook*
                      (fn [p] (when (= phase p)
                                (.start t)
                                (while (not (parked-or-done? t)) (Thread/onSpinWait))))]
              (v/import! f d2 {:rebase? true}))
            (let [after (dogs f)]
              (is (not= before after) "the rebase changes the answer")
              (is (contains? #{before after} (deref read 10000 ::timeout)))))
          (finally
            (.join t 10000)
            (v/clear! f)
            (v/close! f)
            (when (= :disk-log backend) (disk/close-dir! (str dir "/base")))
            (tu/rm-rf! dir)
            (tu/rm-rf! (str (.getParent (java.io.File. ^String d1))))
            (tu/rm-rf! (str (.getParent (java.io.File. ^String d2))))))))))

(deftest a-read-during-the-replay-of-an-earlier-rebases-writes-answers-the-fork-after-it
  (let [dir  (tu/tmpdir "vaelii-overlay-")
        ds   (mapv #(dump-of [::pending-reader %1] %2) [1 2 3] '[[Muffet Fido] [Bolt Fido] [Max Fido]])
        f    (v/open-kb {:backend :overlay
                         :base    {:backend :disk-log :dir (str dir "/base")}
                         :overlay {:backend :disk-log :dir (str dir "/own")}})
        read (promise)
        t    (doto (Thread. ^Runnable #(deliver read (dogs f))) (.setDaemon true))]
    (try
      (v/import! f (ds 0) {:rebase? true})
      (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
      (is (thrown? clojure.lang.ExceptionInfo
                   (binding [rebase/*phase-hook* (stop-at :refilled)]
                     (v/import! f (ds 1) {:rebase? true}))))
      (is (rebase/pending? f))
      (binding [rebase/*phase-hook*
                (fn [p] (when (= :pending p)
                          (.start t)
                          (while (not (parked-or-done? t)) (Thread/onSpinWait))))]
        (v/import! f (ds 2) {:rebase? true}))
      (is (= '#{(dog Max) (dog Fido) (dog Rex)} (dogs f)))
      (is (= (dogs f) (deref read 10000 ::timeout)))
      (finally
        (.join t 10000)
        (v/clear! f)
        (v/close! f)
        (disk/close-dir! (str dir "/base"))
        (tu/rm-rf! dir)
        (run! #(tu/rm-rf! (str (.getParent (java.io.File. ^String %)))) ds)))))

(deftest an-on-replayed-fn-that-throws-ends-the-rebase-with-the-forks-writes-asserted
  (let [ds (mapv #(dump-of [::replayed-throw %1] %2) [1 2] '[[Muffet] [Bolt Muffet]])
        f  (v/open-kb {:backend :overlay
                       :base    {:backend :memory :space [::replayed-throw :base]}
                       :overlay {:backend :memory :space [::replayed-throw :own]}})]
    (try
      (v/import! f (ds 0) {:rebase? true})
      (v/assert f '(dog Rex) 'CxOverlay {:strength :monotonic})
      (is (= "replayed" (try (v/import! f (ds 1) {:rebase? true
                                                  :on-replayed (fn [_ _] (throw (ex-info "replayed" {})))})
                             nil
                             (catch clojure.lang.ExceptionInfo e (ex-message e)))))
      (is (= '#{(dog Bolt) (dog Muffet) (dog Rex)} (dogs f)))
      (finally
        (v/clear! f)
        (v/close! f)
        (run! #(tu/rm-rf! (str (.getParent (java.io.File. ^String %)))) ds)))))

(defn- follow-base
  []
  (let [space [::follow (gensym)]
        base  (doto (v/open-kb {:backend :memory :space space :recover? false})
                (v/clear!))]
    [base space]))

(defn- await-blocked-or-done
  "Yield until `th` blocks or `rt` realizes, bounded so a broken lock cannot spin forever."
  [^Thread th rt]
  (when th
    (loop [n 0]
      (when (and (not (realized? rt))
                 (not (#{Thread$State/WAITING Thread$State/BLOCKED} (.getState th)))
                 (< n 100000))
        (Thread/yield)
        (recur (inc n))))))

(defn- seed-scene!
  [base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
  (v/assert base (list 'genl tmp_dog tmp_animal) CxTmpP {:strength :monotonic})
  (v/assert base (list tmp_dog TmpRex) CxTmpP {:strength :monotonic})
  (v/assert f (list tmp_cat TmpTom) CxTmpP {:strength :monotonic})
  (v/assert f (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})
  (v/assert base (list tmp_bear TmpBaloo) CxTmpP {:strength :monotonic})
  (v/assert base (list 'genl tmp_bear tmp_animal) CxTmpP {:strength :monotonic})
  (v/assert base (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})
  (v/retract! base (v/handle-of base (list tmp_dog TmpRex) CxTmpP))
  (is (= #{(list tmp_bear TmpBaloo)}
         (sentences (v/sentexes-matching f (list tmp_bear '?x) CxTmpP)))))

(deftest a-base-arrival-is-read-raw-at-the-base-s-own-handle
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (let [hb (v/handle-of base (list tmp_bear TmpBaloo) CxTmpP)]
          (is (= [[hb (list tmp_bear TmpBaloo)]]
                 (mapv (juxt :id :sentence) (v/find-sentexes f TmpBaloo)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-arrival-joins-the-fork-s-matches
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (is (= #{(list tmp_bear TmpBaloo)}
               (sentences (v/sentexes-matching f (list tmp_bear '?x) CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-genl-edge-joins-the-fork-s-taxonomy
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (is (contains? (v/genls f tmp_bear) tmp_animal))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-arrival-answers-the-fork-s-queries
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (is (= #{TmpBaloo}
               (set (map #(get % '?x) (v/ask f (list tmp_animal '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-retraction-leaves-the-fork-s-matches-and-reads
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (is (empty? (v/find-sentexes f TmpRex)))
        (is (empty? (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-duplicate-sentence-reads-one-base-handle
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (let [hb (v/handle-of base (list tmp_fox TmpReynard) CxTmpP)]
          (is (= [hb] (mapv :id (v/find-sentexes f TmpReynard))))
          (is (= [hb] (mapv :id (v/sentexes-matching f (list tmp_fox '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-s-context-count-follows-the-base-once-per-sentence
  (tu/with-terms [tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (seed-scene! base f tmp_dog tmp_animal tmp_cat tmp_bear tmp_fox CxTmpP TmpTom TmpBaloo TmpReynard TmpRex)
        (is (= (inc (long (v/count-in-context base CxTmpP)))
               (long (v/count-in-context f CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-rule-fires-on-a-base-arrival-and-sweeps-on-its-retraction
  (tu/with-terms [tmp_cat tmp_pet TmpTom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert-rule f (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP {:direction :forward})
        (v/assert base (list tmp_cat TmpTom) CxTmpP {:strength :monotonic})
        (is (= #{(list tmp_pet TmpTom)}
               (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
        (v/retract! base (v/handle-of base (list tmp_cat TmpTom) CxTmpP))
        (is (empty? (v/sentexes-matching f (list tmp_pet '?x) CxTmpP)))
        (is (= 1 (long (v/count-in-context f CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-rule-arriving-after-a-fork-fact-fires-over-it
  (tu/with-terms [tmp_bird tmp_feathered Tweety CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert f (list tmp_bird Tweety) CxTmpP {:strength :monotonic})
        (v/assert-rule base (list (list tmp_bird '?x)) (list tmp_feathered '?x) CxTmpP
                       {:direction :forward})
        (is (= #{(list tmp_feathered Tweety)}
               (sentences (v/sentexes-matching f (list tmp_feathered '?x) CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-genl-retraction-leaves-the-fork-s-taxonomy
  (tu/with-terms [tmp_cat tmp_animal TmpTom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list 'genl tmp_cat tmp_animal) CxTmpP {:strength :monotonic})
        (v/assert base (list tmp_cat TmpTom) CxTmpP {:strength :monotonic})
        (is (contains? (v/genls f tmp_cat) tmp_animal))
        (v/retract! base (v/handle-of base (list 'genl tmp_cat tmp_animal) CxTmpP))
        (is (not (contains? (v/genls f tmp_cat) tmp_animal)))
        (is (empty? (v/ask f (list tmp_animal '?x) CxTmpP)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(defn- order-permutations
  [xs]
  (if (empty? xs)
    [[]]
    (for [i (range (count xs))
          :let [x (nth xs i)
                rest-xs (into (subvec (vec xs) 0 i) (subvec (vec xs) (inc i)))]
          tail (order-permutations rest-xs)]
      (cons x tail))))

(deftest a-fork-s-belief-is-order-independent-across-base-arrivals-and-retractions
  (tu/with-terms [tmp_cat tmp_animal tmp_fox TmpTom TmpReynard CxTmpP]
    (let [ops   [{:where :base :form (list 'genl tmp_cat tmp_animal)}
                 {:where :base :form (list tmp_cat TmpTom)}
                 {:where :fork :form (list tmp_fox TmpReynard)}]
          build! (fn [base f xs order]
                   (doseq [i order :let [{:keys [where form]} (nth xs i)]]
                     (if (= where :base)
                       (v/assert base form CxTmpP {:strength :monotonic})
                       (v/assert f form CxTmpP {:strength :monotonic}))))
          read  (fn [kb]
                  {:cat   (sentences (v/sentexes-matching kb (list tmp_cat '?x) CxTmpP))
                   :fox   (sentences (v/sentexes-matching kb (list tmp_fox '?x) CxTmpP))
                   :genls (v/genls kb tmp_cat)
                   :count (long (v/count-in-context kb CxTmpP))})
          retract! (fn [base f {:keys [where form]}]
                     (if (= where :base)
                       (v/retract! base (v/handle-of base form CxTmpP))
                       (v/retract! f (v/handle-of f form CxTmpP))))
          open  (fn [] (let [[b sp] (follow-base)] [b (v/fork b) sp]))]
      (doseq [p (range (count ops))]
        (let [without (into (subvec (vec ops) 0 p) (subvec (vec ops) (inc p)))
              [rb rf rsp] (open)]
          (try
            (build! rb rf without (range (count without)))
            (let [ref (read rf)]
              (doseq [order (order-permutations (range (count ops)))]
                (let [[base f sp] (open)]
                  (try
                    (build! base f ops order)
                    (retract! base f (nth ops p))
                    (is (= ref (read f)) (str "retracting premise " p " in order " order))
                    (finally (v/close! f) (tu/drop-space! sp))))))
            (finally (v/close! rf) (tu/drop-space! rsp))))))))

(deftest a-fork-emptied-key-takes-the-members-a-live-base-adds
  (tu/with-terms [tmpOwnerOf Ann Muffet Bob Fido CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmpOwnerOf Ann Muffet) CxTmpP {:strength :monotonic})
        (v/retract! f (v/handle-of f (list tmpOwnerOf Ann Muffet) CxTmpP))
        (is (empty? (v/sentexes-matching f (list tmpOwnerOf '?x '?y) CxTmpP)))
        (v/assert base (list tmpOwnerOf Bob Fido) CxTmpP {:strength :monotonic})
        (is (= #{(list tmpOwnerOf Bob Fido)}
               (sentences (v/sentexes-matching f (list tmpOwnerOf '?x '?y) CxTmpP))))
        (is (= 1 (long (v/count-in-context f CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-duplicate-fork-premise-outlives-the-base-s-retraction
  (tu/with-terms [tmp_fox TmpReynard CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hf (v/assert f (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})]
          (let [hb (v/assert base (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})]
            (is (= [hb] (mapv :id (v/find-sentexes f TmpReynard))))
            (is (= hb (v/handle-of f (list tmp_fox TmpReynard) CxTmpP))))
          (is (= #{(list tmp_fox TmpReynard)}
                 (sentences (v/sentexes-matching f (list tmp_fox '?x) CxTmpP))))
          (v/retract! base (v/handle-of base (list tmp_fox TmpReynard) CxTmpP))
          (is (= #{(list tmp_fox TmpReynard)}
                 (sentences (v/sentexes-matching f (list tmp_fox '?x) CxTmpP))))
          (is (v/believed? f hf))
          (is (some? (v/sentex f hf)))
          (is (= 1 (long (v/count-in-context f CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-s-counters-follow-a-base-that-changes-after-them
  (tu/with-terms [tmp_dog Muffet Fido Rex CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h1 (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
              h2 (v/assert base (list tmp_dog Fido) CxTmpP {:strength :monotonic})]
          (v/retract! f h1)
          (is (= 1 (long (v/count-with-functor f tmp_dog))))
          (v/retract! base h2)
          (is (= 0 (long (v/count-with-functor f tmp_dog))))
          (is (= 0 (long (v/count-in-context f CxTmpP))))
          (is (empty? (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))
          (v/assert base (list tmp_dog Rex) CxTmpP {:strength :monotonic})
          (is (= 1 (long (v/count-with-functor f tmp_dog))))
          (is (= #{(list tmp_dog Rex)}
                 (sentences (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-s-counter-follows-a-base-retraction-of-a-handle-it-also-retracted
  (tu/with-terms [tmp_dog Muffet Fido CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h1 (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
              _  (v/assert base (list tmp_dog Fido) CxTmpP {:strength :monotonic})]
          (v/retract! f h1)
          (v/retract! base h1)
          (is (= 1 (long (v/count-with-functor f tmp_dog))))
          (is (= 1 (long (v/count-in-context f CxTmpP))))
          (is (= #{(list tmp_dog Fido)}
                 (sentences (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-shared-set-member-is-counted-once
  (tu/with-terms [tmp_dog Muffet Fido CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/assert base (list tmp_dog Fido) CxTmpP {:strength :monotonic})
        (is (= (count (v/terms f)) (long (v/term-count f))))
        (is (= 4 (long (v/term-count f))))
        (is (= 2 (long (v/count-with-functor f tmp_dog))))
        (is (= #{(list tmp_dog Muffet) (list tmp_dog Fido)}
               (sentences (v/sentexes-matching f (list tmp_dog '?x) CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp)))))
  (tu/with-terms [tmp_dog Muffet Fido CxTmpP]
    (let [[base sp] (follow-base)]
      (try
        (v/assert base (list tmp_dog Fido) CxTmpP {:strength :monotonic})
        (let [f (v/fork base)]
          (try
            (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
            (is (= (count (v/terms f)) (long (v/term-count f))))
            (is (= 4 (long (v/term-count f))))
            (finally (v/close! f))))
        (finally (tu/drop-space! sp))))))

(deftest a-base-rule-retraction-removes-its-postings-from-the-fork
  (tu/with-terms [tmp_cat tmp_pet TmpTom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert-rule base (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                               {:direction :forward})
              rule-key? (fn [[k _]]
                          (and (vector? k)
                               (contains? #{:rule-antecedent :rule-consequent
                                            :rule-consequent-head :rule-extent
                                            :exception-index :exception-keys}
                                          (first k))))
              raw (:overlay (mount/kv-backend-of (:index f)))]
          (v/assert f (list tmp_cat TmpTom) CxTmpP {:strength :monotonic})
          (is (= #{(list tmp_pet TmpTom)}
                 (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
          (is (empty? (filter rule-key? (p/kv-entries raw))))
          (v/retract! base h)
          (is (empty? (v/sentexes-matching f (list tmp_pet '?x) CxTmpP)))
          (is (empty? (reads/as-stored-rules-by-consequent-global (:index f) tmp_pet)))
          (is (empty? (filter rule-key? (p/kv-entries raw)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-follows-a-base-arrival-and-retraction
  (tu/with-terms [tmp_dog tmp_cat Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/reindex f)
        (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
        (is (= #{(list tmp_cat Tom)}
               (sentences (v/sentexes-matching f (list tmp_cat '?x) CxTmpP))))
        (is (= 2 (long (v/count-in-context f CxTmpP))))
        (v/retract! base (v/handle-of base (list tmp_dog Muffet) CxTmpP))
        (is (empty? (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))
        (is (= 1 (long (v/count-in-context f CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-held-alias-handle-resolves-in-naming-digest-and-edit
  (tu/with-terms [tmp_fox TmpReynard CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hf (v/assert f (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})]
          (v/assert f (list 'except (list 'sentexHandle hf)) CxTmpP)
          (v/assert base (list tmp_fox TmpReynard) CxTmpP {:strength :monotonic})
          (let [hb (v/handle-of base (list tmp_fox TmpReynard) CxTmpP)]
            (is (= (v/digest f hb) (v/digest f hf)))
            (is (= (v/digests f [hb]) (v/digests f [hf])))
            (is (seq (v/sentexes-naming f hf))))
          (v/edit! f {:remove [hf]})
          (is (empty? (v/sentexes-matching f (list tmp_fox '?x) CxTmpP)))
          (is (seq (v/sentexes-matching base (list tmp_fox '?x) CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-nested-read-under-a-base-write-does-not-deadlock
  (tu/with-terms [tmp_dog tmp_cat Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (let [fut (future
                    (kb/reading f
                                (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
                                (count (v/sentexes-matching f (list tmp_cat '?x) CxTmpP))))]
          (is (= 0 (deref fut 5000 :timeout)))
          (is (= 2 (long (v/sentex-count f))))
          (is (= #{(list tmp_cat Tom)}
                 (sentences (v/sentexes-matching f (list tmp_cat '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest closing-a-fork-stops-its-base-notifying-it
  (tu/with-terms [tmp_cat TmpTom CxTmpP]
    (let [[base sp] (follow-base)]
      (try
        (let [f (v/fork base)
              follower (follow/follower-of f)]
          (v/close! f)
          (v/assert base (list tmp_cat TmpTom) CxTmpP {:strength :monotonic})
          (is (empty? @(:queue follower))))
        (finally (tu/drop-space! sp))))))

(deftest merge-round-trip-keeps-the-fork-s-handles-and-beliefs
  (tu/with-terms [tmp_dog tmp_animal tmp_mammal tmp_cat tmpOwnerOf Muffet Rex Ann Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list 'genl tmp_dog tmp_animal) CxTmpP {:strength :monotonic})
        (v/assert-rule base (list (list tmp_dog '?x)) (list tmp_mammal '?x) CxTmpP
                       {:direction :forward})
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/assert base (list tmpOwnerOf Ann Muffet) CxTmpP {:strength :monotonic})
        (let [hrex (v/assert f (list tmp_dog Rex) CxTmpP {:strength :monotonic})
              hmm  (v/handle-of f (list tmp_mammal Rex) CxTmpP)
              hann (v/handle-of f (list tmpOwnerOf Ann Muffet) CxTmpP)]
          (v/retract! f hann)
          (v/merge! f)
          (is (= #{(list tmp_dog Muffet) (list tmp_dog Rex)}
                 (sentences (v/sentexes-matching base (list tmp_dog '?x) CxTmpP))))
          (is (= #{(list tmp_mammal Muffet) (list tmp_mammal Rex)}
                 (sentences (v/sentexes-matching base (list tmp_mammal '?x) CxTmpP))))
          (is (empty? (v/sentexes-matching base (list tmpOwnerOf '?x '?y) CxTmpP)))
          (is (= hrex (v/handle-of base (list tmp_dog Rex) CxTmpP)))
          (is (= hmm (v/handle-of base (list tmp_mammal Rex) CxTmpP)))
          (is (v/believed? base hrex))
          (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
          (is (= #{(list tmp_cat Tom)}
                 (sentences (v/sentexes-matching f (list tmp_cat '?x) CxTmpP))))
          (is (= (long (v/count-in-context base CxTmpP))
                 (long (v/count-in-context f CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-applies-provenance-and-strength-overrides
  (tu/with-terms [tmp_dog Muffet Fido CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmp_dog Muffet) CxTmpP)]
          (v/add-provenance f h {:creator 'Tester})
          (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
          (v/merge! f)
          (is (= 'Tester (:creator (v/provenance base h))))
          (is (= :monotonic (p/premise-strength (:records base) h)))
          (is (v/believed? base h)))
        (let [h (v/assert base (list tmp_dog Fido) CxTmpP)]
          (v/add-provenance base h {:creator 'Base})
          (v/add-provenance f h {:creator 'Fork})
          (v/merge! f)
          (is (= 'Fork (:creator (v/provenance base h)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-merged-premise-the-base-contradicts-is-stored-and-settled
  (tu/with-terms [tmpLikes Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmpLikes Ann Bob) CxTmpP)
        (let [hd (v/assert f (list 'not (list tmpLikes Ann Bob)) CxTmpP {:strength :monotonic})]
          (v/merge! f)
          (is (= 2 (count (v/find-sentexes base Ann))))
          (is (= #{(list 'not (list tmpLikes Ann Bob))}
                 (sentences (v/sentexes-matching base (list 'not (list tmpLikes '?x '?y)) CxTmpP))))
          (is (empty? (v/sentexes-matching base (list tmpLikes '?x '?y) CxTmpP)))
          (is (v/believed? base hd)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-sibling-fork-receives-a-merge-as-a-base-write
  (tu/with-terms [tmp_dog tmp_cat Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f1 (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (let [f2 (v/fork base)]
          (try
            (v/assert f1 (list tmp_cat Tom) CxTmpP {:strength :monotonic})
            (v/retract! f1 (v/handle-of base (list tmp_dog Muffet) CxTmpP))
            (is (= #{(list tmp_dog Muffet)}
                   (sentences (v/sentexes-matching f2 (list tmp_dog '?x) CxTmpP))))
            (v/merge! f1)
            (is (empty? (v/sentexes-matching f2 (list tmp_dog '?x) CxTmpP)))
            (is (= #{(list tmp_cat Tom)}
                   (sentences (v/sentexes-matching f2 (list tmp_cat '?x) CxTmpP))))
            (is (= 1 (long (v/count-in-context f2 CxTmpP))))
            (finally (v/close! f2))))
        (finally (v/close! f1) (tu/drop-space! sp))))))

(deftest merge-applies-a-fork-s-provenance-deletion
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})]
          (v/add-provenance base h {:creator 'Base})
          (is (some? (v/provenance base h)))
          (p/delete-provenance! (:records f) h)
          (is (nil? (v/provenance f h)))
          (v/merge! f)
          (is (nil? (v/provenance base h))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-sweeps-what-a-retracted-fork-premise-supported
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert-rule base (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                       {:direction :forward})
        (let [h (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})]
          (is (= #{(list tmp_pet Tom)}
                 (sentences (v/sentexes-matching base (list tmp_pet '?x) CxTmpP))))
          (v/retract! f h)
          (v/merge! f)
          (is (empty? (v/sentexes-matching base (list tmp_cat '?x) CxTmpP)))
          (is (empty? (v/sentexes-matching base (list tmp_pet '?x) CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-write-inside-a-reading-applies-pending-base-deltas
  (tu/with-terms [tmp_dog tmp_cat Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (kb/reading f
                    (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
                    (v/assert f (list tmp_dog Tom) CxTmpP {:strength :monotonic})
                    (is (= #{(list tmp_cat Tom)}
                           (sentences (v/sentexes-matching f (list tmp_cat '?x) CxTmpP))))
                    (is (= 3 (long (v/count-in-context f CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-indexes-only-a-touched-base-handle
  (tu/with-terms [tmp_dog tmp_cat tmp_pet Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)
          calls (atom 0)
          orig reindex/reindex]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/assert-rule f (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                       {:direction :forward})
        (v/reindex f)
        (with-redefs [reindex/reindex (fn [kb] (swap! calls inc) (orig kb))]
          (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
          (is (= #{(list tmp_pet Tom)}
                 (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
          (is (= 4 (long (v/count-in-context f CxTmpP))))
          (is (zero? @calls))
          (v/retract! base (v/handle-of base (list tmp_dog Muffet) CxTmpP))
          (is (empty? (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))
          (is (= 3 (long (v/count-in-context f CxTmpP))))
          (is (zero? @calls)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-unindexes-a-retracted-base-rule
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)
          calls (atom 0)
          orig reindex/reindex]
      (try
        (let [hr (v/assert-rule base (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                                {:direction :forward})]
          (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
          (is (= #{(list tmp_pet Tom)}
                 (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
          (v/reindex f)
          (with-redefs [reindex/reindex (fn [kb] (swap! calls inc) (orig kb))]
            (v/retract! base hr)
            (is (empty? (v/sentexes-matching f (list tmp_pet '?x) CxTmpP)))
            (is (empty? (reads/as-stored-rules-by-consequent-global (:index f) tmp_pet)))
            (is (zero? @calls))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-shared-handle-set-member-is-counted-once-and-unhid
  (let [k [:trie :handles [:tmp_p]]
        mk-base #(mem/->MemoryKvBackend (atom %))]
    (is (kv/handle-key? k))
    (let [base (mk-base {k #{1 2}})
          ov (okv/overlay-kv (mk-base {}) base)]
      (p/kv-put ov k #{2 3})
      (is (= #{2 3} (p/kv-members ov k)))
      (is (= 2 (long (p/kv-count ov k))))
      (p/kv-remove-from-set base k 2)
      (okv/forget-base-member! ov 2)
      (is (= #{2 3} (p/kv-members ov k)))
      (is (= 2 (long (p/kv-count ov k)))))
    (let [base (mk-base {k #{1}})
          ov (okv/overlay-kv (mk-base {}) base)]
      (p/kv-remove-from-set ov k 1)
      (is (= 0 (long (p/kv-count ov k))))
      (okv/unhide-member! ov k 1)
      (is (= #{1} (p/kv-members ov k)))
      (is (= 1 (long (p/kv-count ov k)))))
    (let [base (mk-base {})
          ov (okv/overlay-kv (mk-base {}) base)]
      (p/kv-add-to-set ov k 7)
      (is (= 1 (long (p/kv-count ov k))))
      (p/kv-add-to-set base k 7)
      (okv/unhide-member! ov k 7)
      (is (= 1 (long (p/kv-count ov k))))
      (p/kv-remove-from-set base k 7)
      (okv/forget-base-member! ov 7)
      (is (= #{7} (p/kv-members ov k)))
      (is (= 1 (long (p/kv-count ov k)))))))

(deftest a-cleared-overlay-put-stores-the-full-handle-set-count
  (let [k [:trie :handles [:tmp_p]]
        base (mem/->MemoryKvBackend (atom {k #{1 2}}))
        ov (okv/overlay-kv (mem/->MemoryKvBackend (atom {})) base)]
    (p/kv-clear! ov)
    (p/kv-put ov k #{5 6 7})
    (is (= #{5 6 7} (p/kv-members ov k)))
    (is (= 3 (long (p/kv-count ov k))))
    (p/kv-remove-from-set base k 1)
    (okv/forget-base-member! ov 1)
    (is (= 3 (long (p/kv-count ov k))))))

(deftest merge-forces-a-genlCx-strength-override
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (let [h (v/assert-inert base (list 'genlCx CxTmpP 'CxUniverse) 'CxUniverse)
              tms (reasoning/tms base)]
          (is (not (jtms/forced? tms :mono h)))
          (v/assert f (list 'genlCx CxTmpP 'CxUniverse) 'CxUniverse {:strength :monotonic})
          (v/merge! f)
          (is (jtms/forced? tms :mono h))
          (is (= :monotonic (p/premise-strength (:records base) h))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-indexes-an-arriving-base-rule
  (tu/with-terms [tmp_dog tmp_mammal Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/reindex f)
        (v/assert-rule base (list (list tmp_dog '?x)) (list tmp_mammal '?x) CxTmpP
                       {:direction :forward})
        (is (= #{(list tmp_mammal Muffet)}
               (sentences (v/sentexes-matching f (list tmp_mammal '?x) CxTmpP))))
        (is (seq (reads/as-stored-rules-by-consequent-global (:index f) tmp_mammal)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-shadowed-overlay-ignores-unhide-member
  (let [k [:trie :handles [:tmp_p]]
        base (mem/->MemoryKvBackend (atom {k #{1 2}}))
        ov (okv/overlay-kv (mem/->MemoryKvBackend (atom {})) base)]
    (p/kv-clear! ov)
    (p/kv-put ov k #{1})
    (is (= 1 (long (p/kv-count ov k))))
    (okv/unhide-member! ov k 1)
    (is (= 1 (long (p/kv-count ov k))))
    (is (= #{1} (p/kv-members ov k)))))

(deftest a-cleared-overlay-delete-drops-the-handle-set-count
  (let [k [:trie :handles [:tmp_p]]
        base (mem/->MemoryKvBackend (atom {k #{1 2}}))
        ov (okv/overlay-kv (mem/->MemoryKvBackend (atom {})) base)]
    (p/kv-clear! ov)
    (p/kv-put ov k #{5 6 7})
    (p/kv-delete ov k)
    (is (empty? (p/kv-members ov k)))
    (is (zero? (long (p/kv-count ov k))))
    (p/kv-remove-from-set base k 1)
    (okv/forget-base-member! ov 1)
    (is (zero? (long (p/kv-count ov k))))))

(deftest a-cleared-fork-retains-the-first-event-s-old-sentex-per-handle
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})]
          (v/reindex f)
          (kb/respell-sentex! base (p/get-sentex (:records base) h) (list tmpRel Bob Ann))
          (let [follower (follow/follower-of f)
                tok (some-> @(:queue follower) first meta :old-token)]
            (is (some? tok))
            (is (some? (follow/old-sentex follower tok)))
            (is (not-any? #(= :vaelii.impl.overlay.kv/old-sentex (first %))
                          (p/kv-entries (mount/kv-backend-of (:index f)))))
            (v/retract! base h)
            (is (empty? (sentences (v/sentexes-matching f (list tmpRel '?x '?y) CxTmpP))))
            (is (zero? (long (v/count-in-context f CxTmpP))))
            (is (nil? (follow/old-sentex follower tok)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-posts-an-arriving-mint
  (tu/with-terms [tmp_kind tmpOwns Rex Max Bone CxTmpP]
    (tu/with-entailing
      (let [[base sp] (follow-base)
            f (v/fork base)]
        (try
          (v/assert base (list 'genl tmp_kind 'thing) CxTmpP {:strength :monotonic})
          (v/assert base (list 'arg tmpOwns 1 tmp_kind) CxTmpP {:strength :monotonic})
          (v/assert base (list tmpOwns Rex Bone) CxTmpP {:strength :monotonic})
          (v/reindex f)
          (v/assert base (list tmpOwns Max Bone) CxTmpP {:strength :monotonic})
          (let [h (v/handle-of f (list tmp_kind Max) CxTmpP)]
            (is (some? h))
            (is (contains? (set (reads/as-stored-mints-about-global (:index f) Max)) h)))
          (finally (v/close! f) (tu/drop-space! sp)))))))

(deftest a-reindexed-fork-invalidates-a-removed-base-rule-cache
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hr (v/assert base
                           (list 'set/lazyForwardRule
                                 (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
                           CxTmpP)]
          (v/reindex f)
          (is (true? (kb/stores-engine-rule? f :lazy)))
          (v/retract! base hr)
          (v/count-in-context f CxTmpP)
          (is (false? (kb/stores-engine-rule? f :lazy))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-retained-old-sentex-is-hidden-from-merged-entries-and-counts
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)]
      (try
        (let [h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})
              sx (p/get-sentex (:records base) h)
              k [:trie :handles [:tmp_p]]
              ov (okv/overlay-kv (mem/->MemoryKvBackend (atom {}))
                                 (mem/->MemoryKvBackend (atom {k #{1 2}})))]
          (okv/remember-old! ov 99 sx)
          (is (= sx (okv/old-sentex ov 99)))
          (is (not-any? #(= :vaelii.impl.overlay.kv/old-sentex (first %)) (p/kv-entries ov)))
          (is (= #{1 2} (p/kv-members ov k)))
          (is (= 2 (long (p/kv-count ov k))))
          (okv/forget-old! ov [99])
          (is (nil? (okv/old-sentex ov 99))))
        (finally (v/close! base) (tu/drop-space! sp))))))

(deftest unregistering-a-fork-clears-retained-old-sentexes
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)
          closed? (atom false)]
      (try
        (let [h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})]
          (v/reindex f)
          (kb/respell-sentex! base (p/get-sentex (:records base) h) (list tmpRel Bob Ann))
          (let [follower (follow/follower-of f)
                tok (some-> @(:queue follower) first meta :old-token)]
            (is (some? tok))
            (is (some? (follow/old-sentex follower tok)))
            (follow/unregister! f)
            (is (nil? (follow/old-sentex follower tok)))
            (reset! closed? true)))
        (finally (when-not @closed? (v/close! f)) (tu/drop-space! sp))))))

(deftest a-cleared-fork-applies-a-second-old-sentex-during-apply
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})
              orig reindex/unindex-one!
              respelled? (atom false)]
          (v/reindex f)
          (kb/respell-sentex! base (p/get-sentex (:records base) h) (list tmpRel Bob Ann))
          (with-redefs [reindex/unindex-one!
                        (fn [& args]
                          (let [r (apply orig args)]
                            (when-not @respelled?
                              (reset! respelled? true)
                              (kb/respell-sentex! base (p/get-sentex (:records base) h)
                                                  (list tmpRel Ann Bob)))
                            r))]
            (is (empty? (sentences (v/sentexes-matching f (list tmpRel Bob Ann) CxTmpP)))))
          (is (= #{(list tmpRel Ann Bob)}
                 (sentences (v/sentexes-matching f (list tmpRel '?x '?y) CxTmpP))))
          (is (= 1 (long (v/count-in-context f CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-invalidates-a-removed-base-rule-cache
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hr (v/assert base
                           (list 'set/lazyForwardRule
                                 (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
                           CxTmpP)]
          (is (true? (kb/stores-engine-rule? f :lazy)))
          (v/retract! base hr)
          (v/count-in-context f CxTmpP)
          (is (false? (kb/stores-engine-rule? f :lazy))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest closing-a-fork-clears-retained-old-sentexes
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)
          closed? (atom false)]
      (try
        (let [h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})]
          (v/reindex f)
          (kb/respell-sentex! base (p/get-sentex (:records base) h) (list tmpRel Bob Ann))
          (let [follower (follow/follower-of f)
                tok (some-> @(:queue follower) first meta :old-token)]
            (is (some? tok))
            (is (some? (follow/old-sentex follower tok)))
            (v/close! f)
            (reset! closed? true)
            (is (nil? (follow/old-sentex follower tok)))))
        (finally (when-not @closed? (v/close! f)) (tu/drop-space! sp))))))

(deftest a-reindexed-fork-replaces-a-base-rule
  (tu/with-terms [tmp_cat tmp_pet tmp_mammal Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [rule (list 'set/lazyForwardRule
                         (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
              hr (v/assert base rule CxTmpP)
              _  (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})]
          (v/reindex f)
          (is (true? (kb/stores-engine-rule? f :lazy)))
          (let [gen0 (:gen @(reasoning/engine-rules f))]
            (kb/respell-sentex! base (p/get-sentex (:records base) hr) ; replacement-event simulation
                                (list 'set/lazyForwardRule
                                      (list 'implies (list tmp_cat '?x) (list tmp_mammal '?x))))
            (v/count-in-context f CxTmpP)
            (is (> (:gen @(reasoning/engine-rules f)) (or gen0 0)))
            (is (empty? (reads/as-stored-rules-by-consequent-global (:index f) tmp_pet)))
            (is (some #{hr} (reads/as-stored-rules-by-consequent-global (:index f) tmp_mammal)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-fork-forgets-rule-caches-on-a-base-rule-replacement
  (tu/with-terms [tmp_cat tmp_pet tmp_mammal Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [rule (list 'set/lazyForwardRule
                         (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
              hr (v/assert base rule CxTmpP)]
          (is (true? (kb/stores-engine-rule? f :lazy)))
          (let [gen0 (:gen @(reasoning/engine-rules f))
                mgen0 (:gen @(reasoning/mint-rules f))]
            (kb/respell-sentex! base (p/get-sentex (:records base) hr) ; replacement-event simulation
                                (list 'set/lazyForwardRule
                                      (list 'implies (list tmp_cat '?x) (list tmp_mammal '?x))))
            (v/count-in-context f CxTmpP)
            (is (> (:gen @(reasoning/engine-rules f)) (or gen0 0)))
            (is (> (:gen @(reasoning/mint-rules f)) (or mgen0 0)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-durable-fork-remount-clears-a-persisted-old-sentex
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          dir (tu/tmpdir "vaelii-overlay-")]
      (try
        (let [f  (v/fork base {:backend :disk-log :dir dir})
              h  (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})
              sx (p/get-sentex (:records base) h)
              ov (mount/kv-backend-of (:index f))]
          (v/reindex f)
          (okv/remember-old! ov 99 sx)
          (is (some? (okv/old-sentex ov 99)))
          (with-redefs [okv/clear-old! (fn [_] nil)]
            (v/close! f))
          (let [f2  (v/fork base {:backend :disk-log :dir dir})
                ov2 (mount/kv-backend-of (:index f2))]
            (try
              (is (nil? (okv/old-sentex ov2 99)))
              (is (not-any? #(= :vaelii.impl.overlay.kv/old-sentex (first %))
                            (p/kv-entries (:overlay ov2))))
              (finally (v/close! f2)))))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir) (tu/drop-space! sp))))))

(deftest closing-a-durable-fork-twice-is-safe-with-a-retained-old-sentex
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          dir (tu/tmpdir "vaelii-overlay-")]
      (try
        (let [f (v/fork base {:backend :disk-log :dir dir})
              h (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})]
          (v/reindex f)
          (kb/respell-sentex! base (p/get-sentex (:records base) h) (list tmpRel Bob Ann))
          (let [tok (some-> @(:queue (follow/follower-of f)) first meta :old-token)]
            (is (some? tok))
            (is (some? (follow/old-sentex (follow/follower-of f) tok)))
            (let [seen (atom nil)
                  orig okv/clear-old!]
              (with-redefs [okv/clear-old! (fn [o]
                                             (reset! seen (some? (okv/old-sentex o tok)))
                                             (orig o))]
                (is (= f (v/close! f))))
              (is (true? @seen)))
            (is (= f (v/close! f)))
            (is (empty? (disk/opened dir)))
            (let [f2 (v/fork base {:backend :disk-log :dir dir})]
              (try
                (is (some? f2))
                (is (nil? (follow/old-sentex (follow/follower-of f2) tok)))
                (finally (v/close! f2))))))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir) (tu/drop-space! sp))))))

(deftest closing-a-durable-fork-releases-its-lock-when-old-clear-fails
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          dir (tu/tmpdir "vaelii-overlay-")]
      (try
        (let [f  (v/fork base {:backend :disk-log :dir dir})
              h  (v/assert base (list tmpRel Ann Bob) CxTmpP {:strength :monotonic})
              sx (p/get-sentex (:records base) h)
              ov (mount/kv-backend-of (:index f))]
          (v/reindex f)
          (okv/remember-old! ov 99 sx)
          (is (seq (disk/opened dir)))
          (with-redefs [okv/clear-old!
                        (fn [_] (throw (ex-info "overlay fault" {:type :store-unusable})))]
            (is (= f (v/close! f))))
          (is (empty? (disk/opened dir)))
          (let [f2 (v/fork base {:backend :disk-log :dir dir})]
            (try (is (some? f2)) (finally (v/close! f2)))))
        (finally (disk/close-dir! dir) (tu/rm-rf! dir) (tu/drop-space! sp))))))

(deftest a-base-symmetric-respell-under-a-fork-override-keeps-the-fork-spelling
  (tu/with-terms [tmpRel Ann Bob CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmpRel Bob Ann) CxTmpP {:strength :monotonic})]
          (v/assert f (list tmpRel Bob Ann) CxTmpP {:strength :monotonic})
          (is (some? (p/get-sentex (:overlay (:records f)) h)))
          (v/assert base (list 'symmetric tmpRel) CxTmpP)
          (is (= (list tmpRel Ann Bob) (:sentence (p/get-sentex (:records base) h))))
          (is (= #{(list tmpRel Bob Ann)}
                 (sentences (v/sentexes-matching f (list tmpRel '?x '?y) CxTmpP))))
          (let [old-sx (p/get-sentex (:records f) h)
                new-sx (p/get-sentex (:records base) h)
                ov (mount/kv-backend-of (:index f))]
            (is (p/kv-member? ov [:trie :handles (vec (sx/path old-sx))] h))
            (is (not (p/kv-member? ov [:trie :handles (vec (sx/path new-sx))] h)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-rule-retraction-sweeps-fork-derived-conclusions
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hr (v/assert-rule base (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                                {:direction :forward})
              _  (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})]
          (is (= #{(list tmp_pet Tom)}
                 (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
          (v/retract! base hr)
          (is (empty? (v/sentexes-matching f (list tmp_pet '?x) CxTmpP)))
          (is (= 1 (long (v/count-in-context f CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-holds-the-fork-write-lock
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (let [entered (promise)
              release (promise)
              orig ostore/rebase!]
          (with-redefs [ostore/rebase! (fn [rs refill]
                                         (deliver entered true)
                                         @release
                                         (orig rs refill))]
            (try
              (let [mt (future (v/merge! f))]
                (is (= true (deref entered 5000 :timeout)))
                (let [started (promise)
                      rt (future (deliver started (Thread/currentThread))
                                 (v/count-in-context f CxTmpP))
                      ^Thread th (deref started 5000 nil)]
                  (await-blocked-or-done th rt)
                  (is (some? th))
                  (is (not (realized? rt)))
                  (is (and th (#{Thread$State/WAITING Thread$State/BLOCKED} (.getState th))))
                  (deliver release true)
                  (is (map? (deref mt 5000 :timeout)))
                  (is (number? (deref rt 5000 :timeout)))))
              (finally (deliver release true)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-keeps-an-inert-fork-record-without-a-node
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert-inert f (list tmp_dog Muffet) CxTmpP)]
          (v/merge! f)
          (is (some? (p/get-sentex (:records base) h)))
          (is (not (jtms/known-datum? (reasoning/tms base) h))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-write-does-not-wait-on-a-fork-lock
  (tu/with-terms [tmp_cat Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [entered (promise)
              release (promise)
              holder (future (ostore/excluding-readers (:records f)
                                                       (fn [] (deliver entered true) @release)))]
          (try
            (is (= true (deref entered 5000 :timeout)))
            (let [wt (future (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic}))]
              (is (not= :timeout (deref wt 10000 :timeout))))
            (finally (deliver release true)))
          (is (not= :timeout (deref holder 5000 :timeout))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-clear-keeps-fork-writes-and-follows-later-writes
  (tu/with-terms [tmp_dog tmp_cat Muffet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (v/assert f (list tmp_cat Tom) CxTmpP {:strength :monotonic})
        (v/clear! base)
        (is (= #{(list tmp_cat Tom)}
               (sentences (v/sentexes-matching f (list tmp_cat '?x) CxTmpP))))
        (is (empty? (v/sentexes-matching f (list tmp_dog '?x) CxTmpP)))
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (is (= #{(list tmp_dog Muffet)}
               (sentences (v/sentexes-matching f (list tmp_dog '?x) CxTmpP))))
        (is (= 2 (long (v/count-in-context f CxTmpP))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-premise-strength-change-reaches-the-fork-tms
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmp_dog Muffet) CxTmpP)]
          (v/count-in-context f CxTmpP)
          (is (= :default (jtms/premise-strength (reasoning/tms f) h)))
          (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
          (v/count-in-context f CxTmpP)
          (is (= :monotonic (jtms/premise-strength (reasoning/tms f) h))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest a-base-rule-arrival-invalidates-the-fork-cache
  (tu/with-terms [tmp_cat tmp_pet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (is (false? (kb/stores-engine-rule? f :lazy)))
        (v/assert base (list 'set/lazyForwardRule
                             (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
                  CxTmpP)
        (v/count-in-context f CxTmpP)
        (is (true? (kb/stores-engine-rule? f :lazy)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-refuses-a-fork-without-a-live-base-kb
  (let [n (gensym)
        base (fresh-base n)
        f (v/open-kb {:backend :overlay :base (base-opts n) :overlay (fork-opts n)
                      :recover? false})]
    (try
      (let [e (try (v/merge! f) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (= :frozen-base (:type (ex-data e)))))
      (finally (v/close! f) (v/clear! base) (tu/drop-space! [::fork n])))))

(deftest a-base-genl-retraction-rederives-a-fork-rule-through-a-fork-route
  (tu/with-terms [tmp_a tmp_b tmp_c tmp_d Muffet CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [he (v/assert base (list 'genl tmp_a tmp_b) CxTmpP {:strength :monotonic})]
          (v/assert base (list tmp_a Muffet) CxTmpP {:strength :monotonic})
          (v/assert f (list 'genl tmp_a tmp_d) CxTmpP {:strength :monotonic})
          (v/assert f (list 'genl tmp_d tmp_b) CxTmpP {:strength :monotonic})
          (v/assert-rule f (list (list tmp_b '?x)) (list tmp_c '?x) CxTmpP
                         {:direction :forward})
          (is (= #{(list tmp_c Muffet)}
                 (sentences (v/sentexes-matching f (list tmp_c '?x) CxTmpP))))
          (v/retract! base he)
          (is (= #{(list tmp_c Muffet)}
                 (sentences (v/sentexes-matching f (list tmp_c '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-reports-its-counts
  (tu/with-terms [tmp_dog Muffet Fido Rex CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
        (let [h2 (v/assert base (list tmp_dog Fido) CxTmpP {:strength :monotonic})]
          (v/assert f (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
          (v/assert f (list tmp_dog Rex) CxTmpP {:strength :monotonic})
          (v/retract! f h2)
          (let [res (v/merge! f)]
            (is (= 1 (:sentexes res)))
            (is (= 1 (:overrides res)))
            (is (= 1 (:retracted res)))
            (is (zero? (:justifications res)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-moves-a-fork-rule
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [hr (v/assert-rule f (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                                {:direction :forward})]
          (is (= 1 (:sentexes (v/merge! f))))
          (is (= hr (v/handle-of base (list 'set/forwardRule
                                            (list 'implies (list tmp_cat '?x) (list tmp_pet '?x)))
                                 CxTmpP)))
          (is (some #{hr} (reads/as-stored-rules-by-consequent-global (:index base) tmp_pet)))
          (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
          (is (= #{(list tmp_pet Tom)}
                 (sentences (v/sentexes-matching base (list tmp_pet '?x) CxTmpP)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest merge-keeps-inert-provenance-off-a-believed-derived-base-record
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert-rule base (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                       {:direction :forward})
        (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
        (let [h (v/handle-of base (list tmp_pet Tom) CxTmpP)]
          (is (some? h))
          (is (v/believed? base h))
          (v/add-provenance f h {:inert true})
          (v/merge! f)
          (is (not (true? (:inert (v/provenance base h)))))
          (is (v/believed? base h)))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest raw-in-rejects-an-out-held-or-superseded-datum
  (doseq [tms [(jtms/create-tms) (dense-jtms/create-dense-tms)]]
    (jtms/ensure-node tms 99 0)
    (jtms/set-forced tms :held [99] true)
    (is (false? (jtms/raw-in? tms 99)))
    (jtms/ensure-node tms 97 0)
    (jtms/supersede tms {97 :displaced})
    (is (false? (jtms/raw-in? tms 97)))
    (jtms/add-premise tms 98 :default)
    (jtms/set-forced tms :held [98] true)
    (is (true? (jtms/raw-in? tms 98)))
    (jtms/add-premise tms 96 :default)
    (jtms/supersede tms {96 :displaced})
    (is (true? (jtms/raw-in? tms 96))))
  (let [tms (dense-jtms/create-dense-tms)]
    (jtms/add-premise tms 95 :default)
    (binding [observe/*write-record* (java.util.IdentityHashMap.)]
      (jtms/add-premise tms 94 :default)
      (let [before (dense-jtms/before-network tms)]
        (is (true? (jtms/raw-in? before 95)))))))

(deftest merge-reports-a-moved-justification
  (tu/with-terms [tmp_cat tmp_pet Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (v/assert-rule f (list (list tmp_cat '?x)) (list tmp_pet '?x) CxTmpP
                       {:direction :forward})
        (v/assert f (list tmp_cat Tom) CxTmpP {:strength :monotonic})
        (is (= #{(list tmp_pet Tom)}
               (sentences (v/sentexes-matching f (list tmp_pet '?x) CxTmpP))))
        (let [hf (v/handle-of f (list tmp_pet Tom) CxTmpP)
              jid (:id (first (v/supporting-justifications f hf)))
              res (v/merge! f)
              h (v/handle-of base (list tmp_pet Tom) CxTmpP)]
          (is (pos? (:justifications res)))
          (is (some? h))
          (is (v/believed? base h))
          (is (some #{jid} (map :id (v/supporting-justifications base h)))))
        (finally (v/close! f) (tu/drop-space! sp))))))

(deftest clear-raw-preserves-or-clears-retained-olds
  (tu/with-terms [tmp_dog Muffet CxTmpP]
    (let [[base sp] (follow-base)]
      (try
        (let [h (v/assert base (list tmp_dog Muffet) CxTmpP {:strength :monotonic})
              sx (p/get-sentex (:records base) h)
              ov (okv/overlay-kv (mem/->MemoryKvBackend (atom {}))
                                 (mem/->MemoryKvBackend (atom {})))]
          (okv/remember-old! ov 7 sx)
          (p/kv-put ov [:x] 1)
          (okv/clear-raw-keeping-olds! ov)
          (is (= sx (okv/old-sentex ov 7)))
          (is (nil? (p/kv-get ov [:x])))
          (okv/clear-raw! ov)
          (is (nil? (okv/old-sentex ov 7))))
        (finally (v/close! base) (tu/drop-space! sp))))))

(deftest a-base-removal-waits-on-the-fork-overlay-lock
  (tu/with-terms [tmp_cat Tom CxTmpP]
    (let [[base sp] (follow-base)
          f (v/fork base)]
      (try
        (let [h (v/assert base (list tmp_cat Tom) CxTmpP {:strength :monotonic})
              fork (mount/kv-backend-of (:index f))
              lock (:lock fork)
              entered (promise)
              release (promise)
              holder (future (locking lock
                               (deliver entered true)
                               @release))]
          (try
            (is (= true (deref entered 5000 :timeout)))
            (let [started (promise)
                  rt (future (deliver started (Thread/currentThread))
                             (v/retract! base h))
                  ^Thread th (deref started 5000 nil)]
              (await-blocked-or-done th rt)
              (is (some? th))
              (is (not (realized? rt)))
              (is (and th (#{Thread$State/WAITING Thread$State/BLOCKED} (.getState th))))
              (deliver release true)
              (is (not= :timeout (deref holder 5000 :timeout)))
              (is (not= :timeout (deref rt 5000 :timeout))))
            (finally (deliver release true))))
        (finally (v/close! f) (tu/drop-space! sp))))))
