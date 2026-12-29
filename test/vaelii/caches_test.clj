;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.caches-test
  "What `vaelii.core/caches` promises, and the two things about it that are easy to get
  wrong.

  **A number's scope.**  A row carries `:scope` for what its entries count and
  `:counters` for what its hit and miss counters count, and the literal cache is exactly
  the case where they differ: entries are this KB's and the counters are global
  `AtomicLong`s across every KB in the process.  Reading the second as though it were the
  first attributes another KB's work to this one, so it is asserted with two live KBs
  rather than by reading the keyword back.

  **Completeness.**  A diagnostics list that quietly omits a cache is worse than no list:
  a reader concludes the engine holds nothing else.  Two tests enforce it — a fixed set,
  so adding a cache is a visible change in a diff, and a scan of the sources for the
  **bounded**-cache idiom, so a cache spelled with a `…-limit` / `…-budget` /
  `…-capacity` constant and no registration fails here rather than going unnoticed.  The
  scan reaches exactly that far and no further: an *unbounded* cache has no constant to
  find — `:taxonomy-closures` is one, retired by a generation bump rather than by size —
  so the fixed set is what catches those, and it catches them only by being read."
  (:require [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.literal-cache :as lc]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu])
  (:import [java.io File]))

(defn- reset-profile-after
  "The cache profile and the memory-pressure guard are process-wide and outlive a KB, so a
  test that set a scale, drove pressure, or attached the guard and left it would change what
  every later test reads.  Restore the default and detach the guard after each."
  [f]
  (try (f) (finally (caches/uninstall-memory-guard!) (caches/reset-profile))))

(use-fixtures :each (tu/neutral-fresh tu/fresh) reset-profile-after)

(defn- row [kb id] (first (filter #(= id (:cache %)) (v/caches kb))))

(defn- with-registered
  "Run `f` with `descriptor` in the register, and take it out again — the register is
  process-wide and outlives a KB, so a test that left one behind would change what every
  later test sees the page holding."
  [descriptor f]
  (let [reg @#'caches/registry]
    (try (caches/register-cache descriptor)
         (f)
         (finally (swap! reg dissoc (:cache descriptor))))))

;; ---- the structure of a row -------------------------------------------------

(tu/deftest-kb every-row-says-what-it-counts-and-what-it-is-about
  (let [rows (v/caches kb)]
    (is (seq rows) "the registry is populated by the namespaces that hold caches")
    (doseq [{:keys [cache label scope unit note entries limit hits misses counters]} rows]
      (testing (str cache)
        (is (keyword? cache))
        (is (and (string? label) (seq label)))
        (is (#{:kb :process} scope) "a row is about this KB or about this process")
        (is (and (string? unit) (seq unit))
            "entries mix units across caches, so a bare integer column compares nothing")
        (is (and (string? note) (seq note))
            "what it holds, and what retires an entry — the unit alone does not say")
        (is (or (nil? entries) (nat-int? entries)))
        (is (or (nil? limit) (pos-int? limit)))
        (is (= (some? hits) (some? misses)) "counted on both sides or on neither")
        (is (= (some? hits) (some? counters))
            "a counted cache says whose counters those are; an uncounted one has none")))))

(tu/deftest-kb a-row-is-data-all-the-way-down
  ;; `caches` is a public read: it is served over the remote surface and rendered on a
  ;; page, so a row has to be a value both can carry.  The descriptor a cache registers
  ;; holds three *functions* — `:read`, `:clear` and `:reset-counters` — and what a
  ;; caller needs of the last two is already on the row as `:clearable?` and `:counters`.
  ;; One left in reads as `#function[…]` on the page and refuses to serialize on the
  ;; wire, and only the two caches that keep process-wide counters would show it.
  (let [rows (v/caches kb)]
    (is (seq rows))
    (doseq [row rows]
      (testing (str (:cache row))
        (doseq [[k v] row]
          (is (not (fn? v))
              (str "a row carries no function — " k " does")))))
    (testing "and the two that would have leaked one are in the answer"
      (is (some #(= :literal-matches (:cache %)) rows))
      (is (some :counters rows) "at least one row reports process-wide counters"))))

(tu/deftest-kb a-namespace-registers-its-caches-by-being-loaded
  ;; Which is what lets an unloaded one hold no row: a process with no metric-time
  ;; reasoner has no metric closures, and a row of zeroes would claim a cache that does
  ;; not exist.  Asserted in the positive direction, because the negative one depends on
  ;; what every other namespace in the run happens to have loaded first.
  (is (some? (row kb :literal-matches)) "a namespace core loads is registered")
  (require 'vaelii.impl.stp)
  (is (some? (row kb :metric-closures))
      "and one it does not is registered the moment something requires it"))

(tu/deftest-kb the-order-is-a-function-of-the-content
  ;; Ranked by entries descending, a row that cannot be counted last, ties on the cache's
  ;; own name — never on registration order, which is namespace load order and so is not
  ;; a property of the process's state.
  (let [rows (v/caches kb)
        key' (fn [r] [(- (long (or (:entries r) -1))) (name (:cache r))])]
    (is (= (map :cache rows) (map :cache (sort-by key' rows))))
    (is (= (map :cache rows) (map :cache (v/caches kb)))
        "and two reads of an unchanged process agree")
    (let [counted (take-while (comp some? :entries) rows)]
      (is (every? (comp nil? :entries) (drop (count counted) rows))
          "a nil entry count is not a small number, so it sorts last"))))

;; ---- whose numbers are whose --------------------------------------------

(tu/deftest-kb the-literal-cache-counts-entries-and-hits-per-kb
  (let [other (doto (v/open-kb tu/plain-memory-space) (tu/clear-kb!))
        lit   #(row % :literal-matches)]
    (try
      (v/clear-caches kb {:counters? true})
      (is (= :kb (:scope    (lit kb))))
      (is (= :kb (:counters (lit kb))))
      (tu/with-terms [parentOf Tom Bob CxFarm]
        (v/assert other (list parentOf Tom Bob) CxFarm)
        (v/clear-caches other {:counters? true})
        (let [mine (:hits (lit kb))]
          (dotimes [_ 2] (doall (v/prove other (list parentOf Tom '?y) CxFarm)))
          (is (pos? (:hits (lit other))) "the second ask of one literal is served")
          (is (= mine (:hits (lit kb))) "and this KB, asked nothing, counts none of it"))
        (is (zero? (:entries (lit kb)))
            "and the entries are not shared: this KB was asked nothing"))
      (finally (v/clear-caches other) (v/clear! other)))))

(tu/deftest-kb a-bound-that-can-be-rebound-is-read-where-it-is-read
  ;; A descriptor is built once, at namespace load. Capturing a `^:dynamic` bound into it
  ;; would report the root value while the engine enforced the binding — and being
  ;; rebindable is the only reason either of these vars is dynamic, so the stale reading
  ;; is the one a reader would meet. `:limit` takes a thunk for exactly this.
  (is (= 1000000 (:limit (row kb :symbol-pool))))
  (binding [sx/*symbol-pool-limit* 8]
    (is (= 8 (:limit (row kb :symbol-pool)))
        "the pool flushes at 8 here, so the page must not say a million"))
  (binding [provers/*closure-answer-limit* 5]
    (is (= 5 (:limit (row kb :closure-answers)))
        "a bound routed through the profile reads the binding too")))

;; ---- the tunable profile ------------------------------------------------

(tu/deftest-kb the-default-profile-is-the-shipped-bounds
  ;; The invariant the whole scale rests on: at scale 1.0 with no override, a routed cache
  ;; enforces and reports exactly the number it shipped with, so the goldens and the cost
  ;; budgets are the ones the engine always had.
  (is (= {:scale 1.0 :pressure 1.0 :overrides {}} (v/cache-profile)))
  (is (= 4096   (:limit (row kb :literal-matches))))
  (is (= 256    (:limit (row kb :resident))))
  (is (= 256    (:limit (row kb :path-consistency))))
  (is (= 8192   (:limit (row kb :relation-decode))))
  (is (= 100000 (:limit (row kb :closure-answers))))
  (is (= 4096 (caches/limit-of :literal-matches 4096))
      "and limit-of returns the shipped default untouched, not a rounded copy of it"))

(tu/deftest-kb a-scale-moves-every-routed-cache-and-restores
  (v/set-cache-scale 0.5)
  (is (= 2048 (:limit (row kb :literal-matches))) "half the shipped 4096")
  (is (= 128  (:limit (row kb :resident))))
  (is (= 128  (:limit (row kb :path-consistency))))
  (v/set-cache-scale 4)
  (is (= 16384 (:limit (row kb :literal-matches))) "four times the shipped 4096")
  (is (= 1024  (:limit (row kb :resident))))
  (is (= 1.0 (:scale (v/set-cache-scale 1.0))))
  (is (= 4096 (:limit (row kb :literal-matches))) "and 1.0 is the shipped bound again"))

(tu/deftest-kb the-scale-floors-rather-than-shrinking-to-uselessness
  (v/set-cache-scale 0.0001)
  (is (= 16 (:limit (row kb :resident)))
      "a scale that would compute fewer than min-limit is read as min-limit")
  (is (= 16 (:limit (row kb :literal-matches)))))

(tu/deftest-kb a-scale-past-the-range-of-a-long-saturates-rather-than-throwing
  ;; `(long ##Inf)` throws, and every counted cache reads its bound on its store path, so
  ;; a scale the refusal admits left every query in the process throwing until reset
  (tu/with-terms [parentOf Tom Bob CxFarm]
    (v/assert kb (list parentOf Tom Bob) CxFarm)
    (doseq [scale [##Inf 1e300]]
      (v/set-cache-scale scale)
      (is (= Long/MAX_VALUE (:limit (row kb :literal-matches))) (str "at " scale))
      (is (nil? (:error (row kb :literal-matches))) (str "the row reads at " scale))
      (is (= [{'?x Bob}] (vec (v/query kb (list parentOf Tom '?x) CxFarm)))
          (str "a query answers at " scale)))))

(tu/deftest-kb the-symbol-pool-is-structural-and-the-scale-leaves-it-alone
  ;; The interning pool's check runs per symbol interned — the hottest path on a load — and
  ;; scaling it risks the sharing it exists for, so it keeps its own dynamic bound and is
  ;; not routed through the scale.
  (v/set-cache-scale 0.25)
  (is (= 1000000 (:limit (row kb :symbol-pool))) "the pool is not scaled by the profile")
  (is (= 1024 (:limit (row kb :literal-matches))) "while a routed cache is"))

(tu/deftest-kb an-override-fixes-a-cache-bound-and-the-scale-does-not-move-it
  (v/set-cache-scale 0.5)
  (v/set-cache-limit :resident 1000)
  (is (= 1000 (:limit (row kb :resident))) "the override wins over the scale")
  (is (= 2048 (:limit (row kb :literal-matches))) "a cache with no override still scales")
  (is (= {:resident 1000} (:overrides (v/cache-profile))))
  (v/set-cache-limit :resident nil)
  (is (= 128 (:limit (row kb :resident))) "clearing the override returns it to the scale")
  (is (= {} (:overrides (v/cache-profile)))))

(tu/deftest-kb a-bad-scale-or-override-is-refused-by-name
  (doseq [bad [-1 "big" nil]]
    (is (= :unknown-option
           (:type (try (v/set-cache-scale bad)
                       (catch clojure.lang.ExceptionInfo e (ex-data e)))))
        (str "a scale of " (pr-str bad) " is refused, not read as the nearest legal one")))
  (is (= :unknown-option
         (:type (try (v/set-cache-limit "resident" 10)
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))))
      "an id that is not a keyword is refused")
  (doseq [bad [-5 0 2.5]]
    (is (= :unknown-option
           (:type (try (v/set-cache-limit :resident bad)
                       (catch clojure.lang.ExceptionInfo e (ex-data e)))))
        (str "a limit of " (pr-str bad) " is refused"))))

(tu/deftest-kb an-override-moves-the-row-it-names-or-is-refused
  ;; `set-cache-limit` promises a bound "regardless of the scale".  Every registered row
  ;; either takes the override — its reported :limit becomes the overriding number — or
  ;; refuses it: an override recorded for a bound nothing reads through the profile is a setting reported
  ;; and enforced nowhere.
  (let [outcome (fn [id]
                  (try (v/set-cache-limit id 7)
                       (let [l (:limit (row kb id))]
                         (v/set-cache-limit id nil)
                         [:overridden l])
                       (catch clojure.lang.ExceptionInfo e
                         [(:type (ex-data e)) (:cache (ex-data e))])))
        rows    (v/caches kb)
        ;; one assertion over every row rather than one per row: which rows exist is a
        ;; property of which namespaces the run loaded, and the assertion count must not
        ;; depend on it
        outcomes (into (sorted-map) (map (juxt :cache (comp outcome :cache))) rows)]
    (is (= {} (into {} (remove (fn [[id o]] (#{[:overridden 7] [:unknown-option id]} o))) outcomes))
        "every row takes the override or refuses it")
    (testing "the rows outside the profile are the refused ones"
      (is (= {:symbol-pool       [:unknown-option :symbol-pool]
              :taxonomy-closures [:overridden 7]}
             (select-keys outcomes [:symbol-pool :taxonomy-closures])))
      (is (every? (fn [{id :cache limit :limit}] (or (some? limit) (= [:unknown-option id] (outcomes id))))
                  rows)
          "a row with no count to override refuses one")
      (is (= [:overridden 7] (outcomes :literal-matches)) "and a profile-scaled row takes it"))
    (testing "a refused override leaves no override behind, and clearing one is accepted"
      (is (= {} (:overrides (v/cache-profile))))
      (is (= {} (:overrides (v/set-cache-limit :symbol-pool nil)))))))

;; ---- the memory-pressure guard ------------------------------------------

(deftest pressure-response-decides-by-the-two-water-marks
  ;; A pure function of the post-collection reading and the current pressure, so the
  ;; decision is checked without a heap that is actually full.
  (is (= :shrink (caches/pressure-response 0.90 1.0)) "over the high-water mark")
  (is (= :shrink (caches/pressure-response 0.86 0.5)) "and again while already shrunk")
  (is (= :grow   (caches/pressure-response 0.50 0.5)) "under the low mark with room to grow")
  (is (= :hold   (caches/pressure-response 0.50 1.0)) "under the low mark but already at the ceiling")
  (is (= :hold   (caches/pressure-response 0.70 1.0)) "between the marks")
  (is (= :hold   (caches/pressure-response 0.70 0.5)) "between the marks, either way"))

(tu/deftest-kb a-shrink-lowers-pressure-and-the-bound-and-a-grow-raises-them
  (is (= 256 (:limit (row kb :resident))) "the shipped bound at pressure 1.0")
  (caches/shrink! [])
  (is (= 0.5 (:pressure (v/cache-profile))))
  (is (= 128 (:limit (row kb :resident))) "half, under pressure 0.5")
  (caches/shrink! [])
  (is (= 0.25 (:pressure (v/cache-profile))))
  (is (= 64 (:limit (row kb :resident))))
  (caches/grow!)
  (is (< 0.25 (:pressure (v/cache-profile))) "and a grow raises pressure")
  (dotimes [_ 10] (caches/grow!))
  (is (= 1.0 (:pressure (v/cache-profile))) "capped at the operator's scale")
  (is (= 256 (:limit (row kb :resident))) "so the bound is the shipped one again"))

(tu/deftest-kb the-pressure-floor-keeps-a-fraction-rather-than-running-cold
  (dotimes [_ 20] (caches/shrink! []))
  (is (= 0.125 (:pressure (v/cache-profile))) "pressure never reaches zero")
  (is (= 32 (:limit (row kb :resident)))
      "so a cache under sustained pressure still holds an eighth of its bound"))

(tu/deftest-kb pressure-trims-an-override-even-though-the-scale-does-not
  ;; The decision behind the guard: an override the operator set with set-cache-limit stands
  ;; against the scale but not against a filling heap.  The scale leaves an overridden bound
  ;; alone; pressure shrinks it like any other counted cache, because an override the guard
  ;; could not reach would
  ;; keep the heap short of the reclaim the guard exists to force.
  (v/set-cache-scale 0.5)
  (v/set-cache-limit :resident 1000)
  (is (= 1000 (:limit (row kb :resident))) "the scale does not move an overridden bound")
  (caches/shrink! [])
  (is (= 500 (:limit (row kb :resident))) "but pressure 0.5 halves the override")
  (dotimes [_ 20] (caches/shrink! []))
  (is (= 125 (:limit (row kb :resident)))
      "and the floor is pressure-min (0.125) times the override, not min-limit"))

(deftest a-trim-keeps-the-target-rather-than-emptying-the-map
  ;; The "not too much" property, on the plain-map helper the trims share: past its target a
  ;; cache keeps that many entries where a wholesale clear keeps none, so the reads the
  ;; survivors serve are not all recomputed at once.
  (let [a (atom (into {} (map (fn [i] [i i])) (range 100)))]
    (is (= 60 (caches/trim-map! a 40)) "dropped the excess")
    (is (= 40 (count @a)) "and kept the target, not zero")
    (is (zero? (caches/trim-map! a 40)) "a map already at the target is left alone")
    (is (= 40 (count @a)))))

(tu/deftest-kb a-shrink-trims-a-registered-cache-to-its-lowered-bound
  (let [a (atom (into {} (map (fn [i] [i i])) (range 100)))]
    (with-registered
      {:cache :probe-trim :label "Probe" :scope :process :unit "probes"
       :limit (caches/limit-thunk :probe-trim 80) :counters nil :note "a probe."
       :read (fn [_] {:entries (count @a)})
       :trim (fn [_ target] (caches/trim-map! a target))}
      (fn []
        (is (= 80 (:limit (row kb :probe-trim))) "the effective bound at pressure 1.0")
        (let [{:keys [dropped]} (caches/shrink! [])]   ; pressure 0.5 -> bound 40
          (is (= 40 (:limit (row kb :probe-trim))))
          (is (= 40 (count @a)) "trimmed to the lowered bound, not emptied")
          (is (>= dropped 60) "and the shrink reports what it dropped"))))))

(tu/deftest-kb a-trim-that-throws-is-logged-and-costs-only-its-cache
  (let [logged (atom [])]
    (with-registered
      {:cache :probe-bad-trim :label "Probe" :scope :process :unit "probes"
       :limit (caches/limit-thunk :probe-bad-trim 80) :counters nil :note "a probe."
       :read (fn [_] {:entries 0})
       :trim (fn [_ _] (throw (IllegalStateException. "trim broke")))}
      (fn []
        (binding [trove/*log-fn* (fn [_ns _coords _level id payload]
                                   (swap! logged conj [id (force payload)]))]
          (is (map? (caches/shrink! []))))))
    (is (some (fn [[id p]] (and (= ::caches/trim-failed id)
                                (re-find #"probe-bad-trim" (:msg p))
                                (= "trim broke" (ex-message (:error p)))))
              @logged))))

(tu/deftest-kb a-kb-scoped-shrink-hands-the-trim-each-live-kb
  ;; trim-to-bounds! runs a :process cache's trim once and a :kb cache's trim once for each
  ;; live KB, handing it the KB — the path the literal cache's per-KB trim takes, which the
  ;; :process probe above does not reach.  Driven with shrink! [kb] rather than a real
  ;; collection.
  (let [seen (atom [])
        a    (atom (into {} (map (fn [i] [i i])) (range 100)))]
    (with-registered
      {:cache :probe-kb-trim :label "Probe" :scope :kb :unit "probes"
       :limit (caches/limit-thunk :probe-kb-trim 80) :counters nil :note "a probe."
       :read (fn [_] {:entries (count @a)})
       :trim (fn [k target] (swap! seen conj k) (caches/trim-map! a target))}
      (fn []
        (is (= 80 (:limit (row kb :probe-kb-trim))) "the effective bound at pressure 1.0")
        (let [{:keys [dropped]} (caches/shrink! [kb])]   ; pressure 0.5 -> bound 40
          (is (= [kb] @seen) "the :kb trim received the live KB, once")
          (is (= 40 (count @a)) "trimmed to the lowered bound, not emptied")
          (is (>= dropped 60)))))))

(tu/deftest-kb the-listener-body-shrinks-grows-and-holds-by-the-reading
  ;; on-collection is the listener's body: it reads the old-generation fraction from a
  ;; collection's after-usage map, decides by pressure-response, and drives shrink!, grow! or a
  ;; hold — pulling the KBs a shrink trims from the guard's own :kbs thunk.  Every piece is
  ;; tested apart from this one; this drives the assembled chain with usage maps rather than a
  ;; real collection, which is what the body was lifted out of the listener to allow.
  (let [on-collection @#'caches/on-collection
        guard   @#'caches/guard
        old-gen (fn [used] (doto (java.util.HashMap.)
                             (.put "G1 Old Gen"
                                   (java.lang.management.MemoryUsage. 0 used 1000 1000))))
        kbs0    (:kbs @guard)]
    ;; The :kbs thunk is set on the guard directly rather than by install-memory-guard!.  An
    ;; installed listener runs this same on-collection on every collection the JVM makes.  A
    ;; collection during this test reads an old generation under pressure-low, and the
    ;; listener then grows the pressure these assertions read, one 1.5 step per collection.
    ;; the-guard-attaches-to-the-collectors-and-detaches covers install-memory-guard!.
    (swap! guard assoc :kbs (fn [] [kb]))
    (try
      (is (= 1.0 (:pressure (v/cache-profile))))
      (on-collection (old-gen 900))
      (is (= 0.5 (:pressure (v/cache-profile))) "a reading over the high mark shrinks")
      (on-collection (old-gen 900))
      (is (= 0.25 (:pressure (v/cache-profile))) "and again while already shrunk")
      (on-collection (old-gen 700))
      (is (= 0.25 (:pressure (v/cache-profile))) "a reading between the marks holds")
      (on-collection (old-gen 100))
      (is (< 0.25 (:pressure (v/cache-profile))) "a reading under the low mark grows")
      (testing "a collection that names no old-gen pool leaves pressure where it is"
        (let [p (:pressure (v/cache-profile))]
          (on-collection (java.util.HashMap.))
          (is (= p (:pressure (v/cache-profile))))))
      (finally (swap! guard assoc :kbs kbs0)))))

(deftest the-guard-attaches-to-the-collectors-and-detaches
  (is (false? (:installed? (caches/memory-guard))) "nothing attached to start")
  (let [g (caches/install-memory-guard! {:kbs (constantly [])})]
    (is (true? (:installed? g)) "it attaches to the JVM's collectors"))
  (is (true? (:installed? (caches/memory-guard))))
  (let [g (caches/uninstall-memory-guard!)]
    (is (false? (:installed? g)) "and detaches again")
    (is (= 1.0 (:pressure g)) "restoring pressure on the way out")))

(tu/deftest-kb the-heap-mark-sets-on-its-pool-and-clears-under-the-mark
  ;; `kb` was opened by open-kb, which armed the mark; no guard is installed, so the flag
  ;; clears by the pool's own collection usage
  (let [on-threshold @#'caches/on-threshold
        critical     @#'caches/critical
        exceeded     java.lang.management.MemoryNotificationInfo/MEMORY_COLLECTION_THRESHOLD_EXCEEDED
        pool         (:heap-mark (caches/memory-guard))
        at           (fn [frac] (with-redefs-fn {#'caches/pool-fraction (constantly frac)}
                                  #(caches/heap-critical?)))]
    (is (some? pool) "this JVM's collector has an old-generation pool")
    (is (false? (:installed? (caches/memory-guard))))
    (try
      (on-threshold exceeded "Another Pool")
      (is (false? (at 0.95)) "a notification for another pool sets nothing")
      (on-threshold java.lang.management.MemoryNotificationInfo/MEMORY_THRESHOLD_EXCEEDED pool)
      (is (false? (at 0.95)) "a usage-threshold notification sets nothing")
      (on-threshold exceeded pool)
      (is (true? (at 0.95)) "the pool's collection threshold sets it")
      (is (true? (at 0.95)) "and it holds while the pool reads over the mark")
      (is (false? (at 0.5)) "a reading under the mark clears it")
      (is (false? (at 0.95)) "and it stays clear until the next notification")
      (finally (vreset! critical false)))))

(tu/deftest-kb under-the-guard-a-young-collection-reading-over-the-mark-stops-nothing-the-pool-reads-under
  ;; the guard's after-usage on a young collection counts dead tenured objects, so the flag
  ;; it sets holds only while the armed pool reads over the mark.  `:installed?` is set on
  ;; the guard directly so no real collection's listener call races the assertions.
  (let [on-collection @#'caches/on-collection
        guard         @#'caches/guard
        critical      @#'caches/critical
        p0            (:pressure (v/cache-profile))
        at            (fn [frac] (with-redefs-fn {#'caches/pool-fraction (constantly frac)}
                                   #(caches/heap-critical?)))]
    (is (some? (:heap-mark (caches/memory-guard))))
    (try
      (swap! guard assoc :installed? true)
      (on-collection (doto (java.util.HashMap.)
                       (.put "G1 Old Gen" (java.lang.management.MemoryUsage. 0 950 1000 1000))))
      (is (true? (at 0.95)) "the guard's reading sets the flag, which holds over the mark")
      (is (false? (at 0.5)) "the pool reading under the mark clears it")
      (finally (swap! guard assoc :installed? false)
               (vreset! critical false)
               (@#'caches/set-pressure! p0)))))

(deftest the-pool-reading-is-the-lower-of-the-collection-usage-and-the-usage-now
  (let [pf   @#'caches/pool-fraction
        pool (fn [coll now]
               (reify java.lang.management.MemoryPoolMXBean
                 (getCollectionUsage [_] (when coll (java.lang.management.MemoryUsage. 0 coll 1000 1000)))
                 (getUsage [_] (java.lang.management.MemoryUsage. 0 now 1000 1000))))]
    (is (== 0.4 (pf (pool 950 400) 1000)) "a young collection reclaimed what the last cycle counted")
    (is (== 0.95 (pf (pool 950 980) 1000)) "a filling pool reads its collection usage")
    (is (nil? (pf (pool nil 980) 1000)) "a pool with no collection usage reads nil")))

(deftest the-old-generation-fraction-is-read-from-the-tenured-pool
  (let [ogf @#'caches/old-gen-fraction
        m   (doto (java.util.HashMap.)
              (.put "G1 Old Gen"    (java.lang.management.MemoryUsage. 0 900 1000 1000))
              (.put "G1 Eden Space" (java.lang.management.MemoryUsage. 0 50 100 -1)))]
    (is (== 0.9 (ogf m)) "used over max on the old-gen pool, not eden")
    (is (nil? (ogf (java.util.HashMap.)))
        "a collector that names no old-gen pool reads nil, and the guard then holds")))

;; ---- a row answers for itself, and fails for itself ---------------------

(tu/deftest-kb a-read-that-throws-costs-its-own-row-and-no-other
  ;; The register is open — any namespace may declare a descriptor — so a read here runs
  ;; code this namespace never saw. A diagnostic is worth most while something is already
  ;; wrong, which is exactly when it must not be the next thing to break.
  (let [broken {:cache :probe-unreadable :label "Probe" :scope :kb :unit "probes"
                :limit nil :counters nil :note "a probe."
                :read (fn [_] (throw (ex-info "the read blew up" {})))}]
    (with-registered broken
      (fn []
        (let [rows (v/caches kb)
              r    (row kb :probe-unreadable)]
          (is (< 1 (count rows)) "every other row still answered")
          (is (some? (row kb :literal-matches)))
          (is (nil? (:entries r)))
          (is (str/includes? (:error r) "the read blew up")
              "and the broken one says what happened")))))
  (is (nil? (row kb :probe-unreadable)) "and the probe left no trace")
  (is (every? (comp nil? :error) (v/caches kb))
      "nothing the engine actually registers fails to read"))

(tu/deftest-kb a-clear-that-throws-costs-its-own-entry-and-no-other
  (let [broken {:cache :probe-unclearable :label "Probe" :scope :kb :unit "probes"
                :limit nil :counters nil :note "a probe."
                :read  (fn [_] {:entries 0})
                :clear (fn [_] (throw (ex-info "the clear blew up" {})))}]
    (with-registered broken
      (fn []
        (tu/with-terms [parentOf Tom Bob CxFarm]
          (v/assert kb (list parentOf Tom Bob) CxFarm)
          (doall (v/prove kb (list parentOf Tom '?y) CxFarm))
          (let [{:keys [cleared entries]} (v/clear-caches kb)
                by-id (into {} (map (juxt :cache identity)) cleared)]
            (is (pos? entries) "the caches that could be dropped were")
            (is (zero? (:entries (row kb :literal-matches))))
            (is (str/includes? (:error (by-id :probe-unclearable)) "the clear blew up"))
            (is (zero? (:entries (by-id :probe-unclearable)))
                "a clear that threw dropped nothing, and says nothing else")))))))

;; ---- what the page costs ------------------------------------------------

(tu/deftest-kb reading-the-page-does-not-move-the-numbers-it-reports
  ;; The claim behind "it can be polled": a row is a count off a map the engine already
  ;; holds, never a query.  A page that queried the KB to describe it would report its
  ;; own reads, and a poll would climb the miss counter it is displaying.
  (tu/with-terms [parentOf Tom Bob CxFarm]
    (v/assert kb (list parentOf Tom Bob) CxFarm)
    (v/clear-caches kb)
    (doall (v/prove kb (list parentOf Tom '?y) CxFarm))
    (let [before (row kb :literal-matches)]
      (dotimes [_ 5] (v/caches kb))
      (let [after (row kb :literal-matches)]
        (is (= (:entries before) (:entries after)))
        (is (= (:hits before) (:hits after)))
        (is (= (:misses before) (:misses after)))))))

;; ---- the clear ----------------------------------------------------------

(tu/deftest-kb a-clear-costs-the-next-ask-a-miss-and-costs-belief-nothing
  (tu/with-terms [parentOf Tom Bob CxFarm]
    (v/assert kb (list parentOf Tom Bob) CxFarm)
    (v/clear-caches kb {:counters? true})
    (doall (v/prove kb (list parentOf Tom '?y) CxFarm))
    (doall (v/prove kb (list parentOf Tom '?y) CxFarm))
    (let [warm (row kb :literal-matches)]
      (is (pos? (:hits warm)) "the second ask was served from the cache")
      (is (pos? (:hit-rate warm)))
      ;; the counters go only because this call asked for them; the entry drop below is
      ;; what a plain clear does, and the miss after it is the measurement
      (let [report (v/clear-caches kb {:counters? true})
            cold   (row kb :literal-matches)]
        (is (pos? (:entries report)) "and the clear says how much it dropped")
        (is (every? #(and (keyword? (:cache %)) (nat-int? (:entries %)))
                    (:cleared report)))
        (is (zero? (:entries cold)))
        (is (zero? (:hits cold)))
        (doall (v/prove kb (list parentOf Tom '?y) CxFarm))
        (is (pos? (:misses (row kb :literal-matches)))
            (str "the ask that was a hit is a miss again — which is what makes a clear "
                 "a measuring instrument rather than an edit"))
        (is (v/ask? kb (list parentOf Tom Bob) CxFarm)
            "and nothing that was believed stopped being believed")))))

(tu/deftest-kb a-clear-is-scoped-to-its-argument-and-the-counter-reset-is-asked-for
  ;; A plain clear zeroes no counter. `:counters? true` zeroes the process counters,
  ;; which every KB reports, and this KB's own tallies, and no other KB's.
  (let [other (doto (v/open-kb tu/plain-memory-space) (tu/clear-kb!))
        lit   #(row % :literal-matches)]
    (try
      (tu/with-terms [parentOf Tom Bob CxFarm]
        (v/assert other (list parentOf Tom Bob) CxFarm)
        (v/clear-caches other {:counters? true})
        (dotimes [_ 2] (doall (v/prove other (list parentOf Tom '?y) CxFarm)))
        (is (pos? (:hits (lit other))))
        (let [held (:entries (lit other))
              rate (:hits (lit other))]
          (is (pos? held))
          (let [report (v/clear-caches kb)]
            (is (not (contains? report :counters-reset))
                "a clear that was not asked to reset counters does not report doing so"))
          (is (= rate (:hits (lit other)))
              "clearing this KB left the other's rate alone")
          (is (= held (:entries (lit other)))
              "and did not touch a single entry of the other KB's")
          (is (v/ask? other (list parentOf Tom Bob) CxFarm)
              "nor anything it believed")
          ;; and the opt-in half: asked for, it does reach, and says what it zeroed
          (let [report (v/clear-caches kb {:counters? true})]
            (is (= (set (map :cache (filter #(= :process (:counters %)) (v/caches kb))))
                   (set (map :cache (:counters-reset report))))
                "the wider control names the caches it reset: every row counting per process")
            (is (every? #(and (keyword? (:cache %)) (nat-int? (:hits %)))
                        (:counters-reset report))
                "and what each of them held, so the measurement is not merely lost")
            (is (some #(= :R1 (:row %)) (:tallies-reset report))
                "and this KB's own tallies, the literal cache's among them")
            (is (zero? (:hits (lit kb))) "which are this KB's")
            (is (= rate (:hits (lit other))) "and leave the other KB's alone")
            (is (= held (:entries (lit other)))
                "while still costing the other KB no entry"))))
      (finally (v/clear-caches other) (v/clear! other)))))

(tu/deftest-kb an-unknown-clear-caches-option-is-refused
  (is (thrown? clojure.lang.ExceptionInfo (v/clear-caches kb {:counter? true})))
  (is (= :unknown-option
         (:type (try (v/clear-caches kb {:counter? true})
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))))
      "the near-miss spelling is refused like every other bound on a run"))

(tu/deftest-kb the-rows-the-counter-reset-is-about-are-answerable-from-the-read
  ;; The `:counters? true` opt is the one control here wider than its KB argument, and a
  ;; caller has to be able to say which caches it would reach without naming one in prose
  ;; that would outlive it — which is how the page writes the warning above its button.
  (let [wide (->> (v/caches kb)
                  (filter #(= :process (:counters %)))
                  (map :cache)
                  set)]
    (is (= #{:closure-neighbours} wide))))

(tu/deftest-kb the-structural-caches-are-left-alone-and-the-page-can-say-which
  (let [rows  (v/caches kb)
        kept  (into #{} (comp (remove :clearable?) (map :cache)) rows)
        going (into #{} (comp (filter :clearable?) (map :cache)) rows)]
    (is (contains? kept :symbol-pool)
        (str "dropping the pool costs the sharing every symbol minted before it was "
             "paying for, and buys no measurement — nothing counts a pool hit"))
    (is (contains? kept :compiled-algebras))
    (is (contains? going :literal-matches))
    (is (= going (into #{} (map :cache) (:cleared (v/clear-caches kb))))
        "and the clear touches exactly the rows that said it would")))

;; ---- completeness -------------------------------------------------------

(def ^:private expected-caches
  "Every cache registered by a namespace `vaelii.core` loads.  A set rather than a
  count, so adding one is a visible change in a diff and not merely a number that moved."
  #{:literal-matches :resident :stored-handles :closure-neighbours :closure-answers
    :held-values :justification-dedup :symbol-pool :compiled-algebras :relation-decode
    :path-consistency :network-support :taxonomy-closures :taxonomy-supporters
    :hot-records :rete-alpha :source-parses :preservation-crossing :arity-lengths})

(def ^:private optional-caches
  "Caches registered by a namespace core does **not** load, so whether they are present
  depends on what else the run required.  Held apart from `expected-caches` rather than folded
  into it: `expected-caches` is a claim about what every process holds, and one that moved with
  the test order would be a claim about nothing."
  #{:metric-closures :metric-reconstructions})

(tu/deftest-kb the-expected-caches-are-what-this-process-holds
  (let [registered (into #{} (map :cache) (v/caches kb))]
    (is (empty? (set/difference expected-caches registered))
        (str "a cache in `expected-caches` that no namespace registers — either it is gone, in "
             "which case its entry goes with it, or its registration was dropped"))
    (is (empty? (set/difference registered expected-caches optional-caches))
        (str "a cache the page shows that `expected-caches` does not name. Adding one changes "
             "what the page claims the engine holds — name it here in the same commit, "
             "and check it has a :unit and a :note that say what an entry is"))))

;; A bounded cache in this engine is spelled one way: a `…-limit` / `…-budget` /
;; `…-capacity` constant, and a wholesale clear when the count reaches it.  So the
;; constants are enumerable, and each one either names a cache with a row or is not a
;; cache bound at all — which is a sentence somebody has to write down.
(def ^:private limit-form
  #"\(def[a-z-]* (?:\^[^\s]+ )*(\*?[a-z][a-z0-9-]*(?:limit|budget|capacity)\*?)[\s\n]")

(def ^:private not-a-cache-bound
  "Limit-shaped constants in `src/` that bound something other than a cache, each with
  what it does bound.  Explicit rather than a pattern: a pattern excusing `*-budget*`
  would excuse the taxonomy's scoped memo, which is a cache bound and has a row."
  {"retired-values-limit"     (str "caches.clj — the retired values one tally keeps while the "
                                   "derived-state instrument runs, for comparing a miss's "
                                   "recompute; instrument state, not a cache a read is served from")
   "min-limit"           (str "caches.clj — the floor `limit-of` never scales a bound "
                              "below; a clamp on the tunable bound, not a cache of its own")
   "set-limit"           (str "caches.clj — the setter that overrides one cache's bound; a "
                              "function, not a constant, and it writes a bound rather than "
                              "being one")
   "set-cache-limit"     "core.clj — the public setter wrapping `caches/set-limit`"
   "default-limit"       "quality.clj — how many findings a report lists"
   "unmentioned-scan-limit" (str "quality.clj — how many term-index postings `unmentioned` "
                                 "reads for one functor before it answers :stored-in "
                                 ":unscanned; a per-read walk bound, nothing retained")
   "bounded-reach-limit" (str "inherit.clj — how far a `genl` reach is walked "
                              "before membership turns to a walk per term; the set is held "
                              "in the question's memo (`inherit/*memo*`), not a cache")
   "whole-reach-limit"   (str "inherit.clj — the most terms one term's reach is walked whole "
                              "for; held in the question's memo (`inherit/*memo*`), dropped "
                              "with the question or pass, not a cache")
   "whole-reach-budget"  (str "inherit.clj — the most terms the whole reaches one question's "
                              "memo holds may come to, the least recently read dropped past "
                              "it; the memo is dropped with the question or pass, not a "
                              "registered cache")
   "move-ancestor-limit" (str "taxonomy.clj — this bounds the ancestor terms shared across "
                              "readers in `*move-ancestors*` per settle and separately "
                              "in each `move-batch` (T10). Neither serves a later write.")
   "spec-walk-limit"     (str "checks.clj — how many specializations of a moved type the "
                              "argument-hold refresh walks before reading every stored "
                              "declaration; a walk bound, nothing retained")
   "dense-table-limit"   (str "qcn.clj — whether a composition table is built whole or "
                              "per base relation; a build decision, and the table is not "
                              "evicted")
   "disk-cache-capacity" "config.clj — the reader for the hot-record LRU, which has a row"
   "asp-solve-limit"     (str "config.clj — the conflicts one ASP solve may spend before "
                              "its search stops; a search bound, nothing retained")
   "asp-time-limit"      (str "config.clj — the seconds one ASP solve may run before the "
                              "backend is interrupted; a time bound, nothing retained")
   "classify-resolution-budget" (str "config.clj — the reader for the solve-free "
                                     "classifier's per-cluster search ceiling "
                                     "(VAELII_CLASSIFY_RESOLUTION_BUDGET); a per-read "
                                     "search bound, nothing retained")
   "wrap-body-limit"     "guard.clj — the HTTP request-body ceiling"
   "graph-side-budget"   "web.clj — how many expansions a term page's picture may spend"
   "graph-edge-budget"   (str "web.clj — how many more expansions one side of a term "
                              "page's picture may spend reading the edges among its nodes")
   "graph-row-limit"     (str "web.clj — how many direct neighbours one node of a term "
                              "page's picture may have and still have a row drawn; a "
                              "per-read bound, nothing retained")
   "default-node-budget" (str "inference.clj — how many nodes the debugger's bounded "
                              "search-tree walk expands before it stops; a per-read "
                              "search bound, not a retained cache")
   "*exposure-instance-budget*" (str "taxonomy.clj — how many candidate instances one "
                                     "bounded arbitration or merge sweep enumerates")
   "regex-step-budget"   (str "core.clj — how many characters a `find-terms` regex may "
                              "read against one term before it is refused too costly; a "
                              "per-match evaluation bound, nothing retained")
   "regex-scan-budget"   (str "core.clj — how many characters one `find-terms` regex may "
                              "read across the whole vocabulary before it is refused; the "
                              "scan-wide half of the same bound, nothing retained")
   "match-step-budget"   (str "provers.clj — how many characters one `matchesPattern` match "
                              "may read before it is refused too costly; a per-match "
                              "evaluation bound, nothing retained")
   "gain-term-posting-limit" (str "checks.clj — how many postings a term a `genlCx` move's "
                                  "gain types may hold for the argument holds to read its "
                                  "postings in place of the readers' tuples; a per-move "
                                  "read bound, nothing retained")
   "default-describe-limit" (str "core.clj — how many entries one of `describe`'s bounded "
                                 "lists carries; a per-read truncation of an answer computed "
                                 "fresh each call, nothing retained")
   "contrary-limit" (str "special.clj — how many contraries of one predicate a re-check "
                         "queues a marker each for; a per-settle queueing bound, nothing "
                         "retained")})

(def ^:private bound-to-cache
  "The cache each remaining constant bounds.  Every one of them is a row on the page,
  which is the claim: a bounded cache the engine holds is one a reader can see."
  {"cache-limit"           :literal-matches
   "*closure-answer-limit*" :closure-answers
   "resident-limit"        :resident
   "pc-cache-limit"        :path-consistency
   "decode-cache-limit"    :relation-decode
   "compiled-cache-limit"  :compiled-algebras
   "closure-cache-limit"   :metric-closures
   "*symbol-pool-limit*"   :symbol-pool
   "generation-limit"      :symbol-pool
   "closure-memo-limit"    :taxonomy-closures
   "lengths-cache-limit"   :arity-lengths
   "supporter-cache-limit" :taxonomy-supporters
   "parse-memo-limit"      :source-parses
   "clock-frame-limit"     :resident
   "holds-limit"           :resident})

(defn- limit-constants
  "Every limit-shaped constant defined under `src/`."
  []
  (into (sorted-set)
        (comp (filter #(.isFile ^File %))
              (filter #(str/ends-with? (.getPath ^File %) ".clj"))
              (mapcat #(map second (re-seq limit-form (slurp %)))))
        (file-seq (io/file "src"))))

(tu/deftest-kb every-bounded-cache-in-the-sources-is-one-the-page-can-show
  (let [found   (limit-constants)
        known   (into (set (keys not-a-cache-bound)) (keys bound-to-cache))
        strays  (remove known found)
        missing (remove found known)]
    (is (empty? strays)
        (str "a bounded constant nothing here accounts for: " (sort strays)
             ". If it bounds a cache, register that cache with `caches/register-cache`"
             " so the page can show it, and add it to `bound-to-cache`; if it bounds"
             " anything else, say what in `not-a-cache-bound`."))
    (is (empty? missing)
        (str "accounted for here but no longer in the sources: " (sort missing)
             ". A stale entry excuses a name nothing defines."))
    (testing "and each cache bound names a cache that is registered"
      ;; `:metric-closures` among them: it is registered by a namespace `core` does not
      ;; load, so it is checked by loading that namespace rather than against `caches`.
      (require 'vaelii.impl.stp)
      (let [registered (into #{} (map :cache) (v/caches kb))]
        (doseq [[nm id] (sort bound-to-cache)]
          (is (contains? registered id)
              (str nm " bounds " id ", which no namespace registered")))))))

;; ---- the weighted LRU ---------------------------------------------------

(deftest the-weighted-lru-evicts-the-coldest-by-weight
  (let [lim (atom 10)
        lru (caches/weighted-lru (fn [] @lim) count)]
    (caches/lru-put! lru :a [1 2 3])
    (caches/lru-put! lru :b [1 2 3])
    (caches/lru-put! lru :c [1 2 3])
    (testing "a read makes an entry the most recent"
      (is (= [1 2 3] (caches/lru-get lru :a))))
    (caches/lru-put! lru :d [1 2 3])
    (testing "past the bound, the least recently used goes: b, not the re-read a"
      (is (nil? (caches/lru-get lru :b)))
      (is (some? (caches/lru-get lru :a)))
      (is (= 9 (caches/lru-weight lru)))
      (is (= 3 (caches/lru-size lru))))
    (testing "replacing a value re-weighs it"
      (caches/lru-put! lru :a [1])
      (is (= 7 (caches/lru-weight lru))))
    (testing "a trim keeps the recent half"
      (is (= 1 (caches/lru-trim! lru 5)))
      (is (<= (caches/lru-weight lru) 5)))
    (testing "a value heavier than the bound is answered and not held"
      (reset! lim 4)
      (is (= [1 2 3 4 5] (caches/lru-put! lru :big [1 2 3 4 5])))
      (is (nil? (caches/lru-get lru :big)))
      (is (<= (caches/lru-weight lru) 4)))
    (testing "a clear empties it"
      (caches/lru-clear! lru)
      (is (= [0 0] [(caches/lru-size lru) (caches/lru-weight lru)])))
    (testing "its tally counts each read as a hit or a miss, and each entry evicted"
      (is (= {:hits 2 :misses 2 :evicted 5}
             (select-keys (caches/tally-map (:tally lru)) [:hits :misses :evicted]))))))

(deftest a-write-to-one-kb-leaves-another-kb-s-clocked-entries-current
  (let [open (fn [tag] (v/open-kb {:backend :memory :space [::two-kbs tag] :recover? false}))
        a    (open :a)
        b    (open :b)
        lm   #(select-keys (lc/stats a) [:hits :misses])
        r3   #(select-keys (caches/tally-map (caches/tally-of (reasoning/qcn a) :R3)) [:hits :misses])]
    (try
      (tu/with-terms [livesIn marriedTo Ann Bob Dover CxTwo]
        (v/assert a (list livesIn Ann Dover) CxTwo)
        (v/assert b (list livesIn Bob Dover) CxTwo)
        (testing "a write to B leaves A's literal-match entry a hit"
          (dotimes [_ 2] (doall (res/matches-visible a (list livesIn '?x Dover) CxTwo)))
          (let [before (lm)]
            (v/assert b (list livesIn Ann Dover) CxTwo)
            (doall (res/matches-visible a (list livesIn '?x Dover) CxTwo))
            (is (= (update before :hits inc) (lm)))))
        (testing "a respell in B leaves A's correspondence read a hit"
          (dotimes [_ 2] (res/stored-correspondences a))
          (let [before (r3)
                n      (observe/respell-count (:clock b))]
            (v/assert b (list marriedTo Bob Ann) CxTwo)
            (v/assert b (list 'symmetric marriedTo) 'CxUniverse)
            (is (< n (observe/respell-count (:clock b))) "B respelled a stored sentex")
            (res/stored-correspondences a)
            (is (= (update before :hits inc) (r3))))))
      (finally (doseq [kb [a b]] (v/clear! kb) (v/close! kb))))))

(deftest a-write-through-another-value-over-one-store-retires-this-value-s-clocked-entries
  (let [space [::one-store (gensym)]
        b     (v/open-kb {:backend :memory :space space :recover? false})]
    (try
      (tu/with-terms [livesIn Ann Dover CxTwo]
        (let [h   (v/assert b (list livesIn Ann Dover) CxTwo {:strength :monotonic})
              a   (v/open-kb {:backend :memory :space space})
              ask #(set (map (fn [s] (get s '?x)) (v/ask a (list livesIn '?x Dover) CxTwo)))]
          (is (= #{Ann} (ask)))
          (let [n (observe/change-clock (:clock a))]
            (v/retract! b h)
            (is (< n (observe/change-clock (:clock a))) "B's retraction moved A's clock")
            (is (= #{} (ask)) "A no longer answers the retracted fact"))))
      (finally (v/clear! b) (v/close! b)))))
