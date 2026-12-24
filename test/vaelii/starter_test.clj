;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.starter-test
  "The starter schema loads and, with the test-world's cast beneath it, its rules and
  taxonomy behave."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.host.core-context :as core-context]
            [vaelii.host.seed :as seed]
            [vaelii.host.starter :as starter]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.defining :as defining]
            [vaelii.impl.io.shipped :as shipped]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.special :as special]
            [vaelii.starter :as public-starter]
            [vaelii.test-util :as tu]
            [vaelii.world :as world]))

(def ^:private starter-violations
  "The violations ledger as the starter load leaves it, read by the `:once` fixture
  before the test-world loads beneath it."
  (atom ::unread))

(def ^:private integrity-readers
  "Two shipped contexts that together see every middle context: CxWell's seven through
  CxRealWorld, which CxNormalPhysicalConditions sees, and CxTra, the other opt-in theory
  CxWell does not see."
  '[CxNormalPhysicalConditions CxTra])

(def ^:private starter-integrity
  "The default `kb-integrity` sweep over no candidate terms from each of
  `integrity-readers`, read by the `:once` fixture before the test-world loads beneath it."
  (atom ::unread))

(def ^:private starter-unrooted
  "The `:not-under-thing` sweep from each of `integrity-readers` over every term the
  starter declares `unary_predicate` in any context, read by the `:once` fixture before
  the test-world loads beneath it.  `:declared` is how many terms that is."
  (atom ::unread))

(defn- declared-unary-predicates
  "Every ground symbol a believed `(unary_predicate ?t)` sentex names, in any context."
  [kb]
  (into #{} (comp (map #(second (:sentence %)))
                  (filter #(and (symbol? %) (not (sx/variable? %)))))
        (v/sentexes-matching kb '(unary_predicate ?t))))

(use-fixtures :once (tu/loaded (fn [kb]
                                 (starter/load-into kb)
                                 (reset! starter-violations (v/violations kb))
                                 (reset! starter-integrity
                                         (into {} (for [c integrity-readers]
                                                    [c (dissoc (v/kb-integrity kb #{} c)
                                                               :work :elapsed-ms)])))
                                 (let [types (declared-unary-predicates kb)]
                                   (reset! starter-unrooted
                                           {:declared (count types)
                                            :reports  (into {} (for [c integrity-readers]
                                                                 [c (v/kb-integrity
                                                                     kb types c
                                                                     {:categories #{:not-under-thing}})]))}))
                                 (world/load-into kb))))
(use-fixtures :each (tu/neutral))

(deftest the-starter-loads-with-no-violation
  ;; The browser opens on the starter, so `/stats` shows this ledger to every first-time
  ;; reader.  A cut notice here says a sweep of the shipped ontology left clashes
  ;; unreported or content undecided.  The starter load closes on one deferred settle
  ;; whose region names every stored sentex, one of them a denial, and both retroactive
  ;; sweeps skip such a region
  ;; (`exposure_test/a-settle-over-the-whole-store-sweeps-nothing-and-files-no-cut`).
  ;; Swept, they reach 66,054 and 57,767 instances against the 8,192 budget.  Any other
  ;; entry is a defect the shipped files carry.
  (is (not= ::unread @starter-violations) "the fixture read the ledger")
  (is (empty? @starter-violations)
      (str "the starter load files violations: " (pr-str @starter-violations))))

(tu/deftest-kb the-shipped-ontology-passes-the-default-integrity-sweep
  ;; With no candidate terms the sweep runs the declaration and rule censuses, which read
  ;; every declaration and stored rule the reader sees.  A finding names a shipped rule a
  ;; declaration states, or a shipped declaration that clashes, in a middle file.
  (is (every? (fn [c] (some #(v/sees? kb % c) integrity-readers))
              (shipped/layer-contexts "middle"))
      "every middle context is seen by one of the readers")
  (is (= (zipmap integrity-readers (repeat {:status :audited :candidate-count 0}))
         @starter-integrity)))

(deftest every-type-the-starter-declares-reaches-thing
  (is (not= ::unread @starter-unrooted) "the fixture ran the sweep")
  (let [{:keys [declared reports]} @starter-unrooted]
    (is (pos? declared) "the starter declares unary predicates")
    (doseq [c integrity-readers
            :let [report (get reports c)]]
      (is (= declared (:candidate-count report)) (str c " audits every declared type"))
      (is (= :audited (:status report))
          (str "from " c ", " (count (:not-under-thing report))
               " types reach thing by no genl path: "
               (pr-str (mapv :term (:not-under-thing report)))
               (when (= :truncated (:status report))
                 (str ", and the sweep was truncated: " (pr-str (:reason report)))))))))

(tu/deftest-kb the-loaded-starter-holds-every-argument-type-derivation
  ;; `record-arg-types` records the derivations a store loaded around `assert` lacks.  The
  ;; starter and the test-world load through `assert`, so it records nothing over them: the
  ;; loaders draw every derivation, a decontextualized lift's copy included.
  (is (= 0 (:recorded (v/record-arg-types kb)))))

(tu/deftest-kb ^:slow the-constraint-only-reading-proves-every-sentence-the-entailment-derives
  ;; Each record the argument entailment alone holds up in the fixture is asked in its
  ;; context of the same starter and test-world loaded under the constraint-only reading,
  ;; which derives nothing.  Under that reading the fixture holds no such record.
  (let [mint-only? #'special/mint-only?
        derived    (sort-by pr-str
                            (for [h     (p/sentex-ids (:records kb))
                                  :when (mint-only? kb h)
                                  :let  [{:keys [sentence context]} (p/get-sentex (:records kb) h)]]
                              [context sentence]))
        off        (doto (v/open-kb (tu/isolated-space)) (tu/clear-kb!))]
    (try
      (binding [argument/*assertive-arg-types?* false]
        (-> off starter/load-into world/load-into)
        (is (empty? (remove (fn [[c s]] (v/ask? off s c)) derived))))
      (finally (tu/clear-kb! off)))))

(defn- authored-sentences
  "Every sentence the shipped ontology's own source files contain, paired with the context
  the starter loads it into: CxUniverse for every file under `kb/upper/`, and its own
  context for a file under `kb/middle/`.  Read from the classpath the way the starter
  reads them, so a file added to a layer is swept with no edit here."
  []
  (concat (for [f (core-context/upper-files)    s (seed/read-sentences f "upper")]  ['CxUniverse s])
          (for [c (shipped/layer-contexts "middle") s (seed/read-sentences c "middle")] [c s])))

(tu/deftest-kb starter-loading-preserves-contextual-type-defining-homes
  (doseq [t '[digital_artifact image video]]
    (is (v/ask? kb (list 'unary_predicate t) 'CxTra))
    (is (= #{'CxTra} (v/defining-contexts kb t))
        (str t " remains defined in its own theory"))))

(tu/deftest-kb every-sentence-the-starter-ships-is-well-formed-once-it-is-all-loaded
  ;; **Loading is not checking**, and the gap between the two is where the shipped
  ;; ontology can go wrong quietly.  `seed/load-sentences` asserts in file order and
  ;; retries, so a sentence is judged against whatever had arrived when its turn came —
  ;; and the argument checks are open-world, abstaining on a term the KB cannot yet place.
  ;; `(able bird flying)` was admitted exactly that way: `arg … 1 animal` had
  ;; nothing to say about `bird` before `(genl bird animal)` landed, and once it landed
  ;; nothing went back to look.  There is no retroactive `:arg-type` report, so
  ;; `violations` stayed empty and the KB shipped seven facts its own checker convicts.
  ;;
  ;; This is the check that closes it: every sentence an author wrote, put to `check`
  ;; against the FULLY loaded KB, where every declaration and every placement is in.  The
  ;; ordering that admitted it cannot hide it here.
  ;;
  ;; Authored sentences rather than stored ones, which is what lets this cover the rules:
  ;; a rule reaches the store split into slots and an `exceptWhen` as a `sentexHandle`
  ;; reference, both engine encodings that no `.txt` contains.  The stored side is swept
  ;; by `ontology-test/every-fact-the-starter-ships-satisfies-the-declarations-it-ships`,
  ;; which catches what a rule *derives* — six of those seven facts — and the two together
  ;; cover what either alone would miss.
  (let [authored (authored-sentences)
        guilty   (for [[c form] authored
                       :let  [[s opts problem] (sx/form-peel form)]
                       ;; `check` is `assert`'s; `assert-inert` stores an inert sentence
                       :when (not (:inert opts))
                       :let  [ps (or (some-> problem vector)
                                     (try (v/check kb s c opts)
                                          (catch clojure.lang.ExceptionInfo e
                                            [{:type (:type (ex-data e) :threw)
                                              :message (ex-message e)}])))]
                       :when (seq ps)]
                   [s c (mapv :type ps) (:message (first ps))])]
    (is (< 1000 (count authored))
        "the sweep found the shipped files — an empty read would pass vacuously")
    (is (empty? guilty)
        (str "shipped sentences their own KB convicts: " (vec guilty)))))

(def ^:private defining-functors
  "The functors whose sentence *defines or extends* the term it names, as opposed to
  merely using it.  A `(comment T …)` or `(arity T 2)` defines `T`; a `(genl sub super)`
  defines `sub` and **extends** `super`, since it adds to what the supertype's extent
  holds; a `disjoint` extends both sides.  An `(arg P 1 T)` defines `P` and only uses
  `T` — a constraint naming a type says nothing new about the type.

  Read as a list rather than as \"every functor\": a use is the common case and the
  test below is about the rare one."
  '#{comment unary_predicate binary_predicate ternary_predicate arity arg genlArg quotedArg
     arg1 arg2 arg3 interArg symmetric transitive asymmetric anti_symmetric anti_transitive
     reflexive irreflexive functional functionalInArg injective_predicate surjective_predicate bijective_predicate
     equivalence_relation unbounded_arity abducible_predicate closed_extent_predicate
     modal_predicate decontextualized_predicate forced_decontextualized_predicate
     instance_relation_predicate type_relation_predicate target_following_predicate
     reifiable_function unreifiable_function
     result genlResult transitiveInArgInverse transitiveInArg inverse relation_kind})

(defn- touched-terms
  "`term -> #{context}` over `sentences`, for the terms each one defines or extends."
  [pairs]
  (reduce (fn [acc [ctx s]]
            (if-not (seq? s)
              acc
              (let [[f & args] s]
                (cond
                  (= 'genl f)
                  (reduce #(update %1 %2 (fnil conj #{}) ctx) acc (filter symbol? (take 2 args)))
                  (contains? '#{disjoint sibling_disjoint orthogonal} f)
                  (reduce #(update %1 %2 (fnil conj #{}) ctx) acc (filter symbol? args))
                  (and (contains? defining-functors f) (symbol? (first args)))
                  (update acc (first args) (fnil conj #{}) ctx)
                  :else acc))))
          {}
          pairs))

(deftest a-term-two-middle-contexts-touch-is-defined-in-cxuniverse
  ;; Every middle context sees CxUniverse and not, in general, another middle context.  A
  ;; term defined in one middle context and extended from a second is a term the extending
  ;; context cannot see, and that is a defect: a `(genl animal organism)` written where
  ;; `organism` is not visible leaves `animal` unable to reach `thing` from there, so every
  ;; `arg` constraint written there convicts nothing in its own context.
  ;;
  ;; A term more than one middle context defines or extends belongs in CxUniverse.  Using
  ;; another context's term is not caught here; *extending* one breaks a closure.  A middle
  ;; context that sees another (CxTra sees CxSocial) is not beside it, so a
  ;; term the two touch passes when one context touching it is seen by every other.
  (let [pairs      (authored-sentences)
        up         (reduce (fn [m [_ s]]
                             (if (and (seq? s) (= 'genlCx (first s)))
                               (update m (second s) (fnil conj #{}) (nth s 2))
                               m))
                           {} pairs)
        sees       (fn sees [c]
                     (into #{c} (mapcat sees) (up c)))
        one-seen   (fn [cs] (some (fn [d] (every? #(contains? (sees %) d) cs)) cs))
        from       (fn [ctxs] (fn [[c _]] (contains? ctxs c)))
        middle     (set (shipped/layer-contexts "middle"))
        in-root    (set (keys (touched-terms (filter (from #{'CxUniverse}) pairs))))
        shared     (for [[t cs] (touched-terms (filter (from middle) pairs))
                         :when  (and (< 1 (count cs)) (not (contains? in-root t))
                                     (not (one-seen cs)))]
                     [t (sort cs)])]
    (is (seq middle) "the middle contexts were read")
    (is (empty? (sort shared))
        (str "two middle contexts define or extend these, and CxUniverse does not define"
             " the term: move it to an upper file: " (pr-str (sort shared))))))

(tu/deftest-kb a-unary-mark-is-a-premise-of-the-context-whose-edges-reach-the-type
  (is (empty? (for [s (v/sentexes-matching kb '(unary_predicate ?t) 'CxUniverse)
                    :when (and (= 'CxUniverse (:context s)) (v/premise? kb (:id s))
                               (not (#'defining/forced-arity-store? kb s)))
                    :let [t (second (:sentence s))]
                    :when (not (contains? (v/specs kb 'thing 'CxUniverse) t))]
                t))
      (str "CxUniverse states no mark for a type only a middle context's edges reach, past"
           " a forced arity-class store, which is scaffolding and not a definition"))
  (let [h (v/handle-of kb '(unary_predicate command_line_tool) 'CxTra)]
    (is (and h (v/premise? kb h)) "CxTra states the mark of its own type")
    (is (v/ask? kb '(unary_predicate command_line_tool) 'CxUniverse)
        "and the decontextualized lift answers it at every context")))

(tu/deftest-kb the-starter-stores-nothing-in-a-context-the-upper-layer-does-not-have
  ;; The upper files load into CxUniverse, so no sentex sits in a per-file context and no
  ;; `genlCx` edge names one.
  (let [gone '#{CxCore CxAbstract CxLife CxMeasure CxOrganism CxReflection CxSociety
                CxSpace CxTime}
        sxs  (map #(v/sentex kb %) (v/handles kb))]
    (is (empty? (filter (comp gone :context) sxs)))
    (is (empty? (for [s sxs :let [f (:sentence s)]
                      :when (and (seq? f) (= 'genlCx (first f)) (some gone (rest f)))]
                  f)))))

(tu/deftest-kb the-starter-load-warns-of-each-retired-symbol-a-stored-sentex-names
  (tu/with-terms [old_kind unused_kind Fido CxStore]
    (v/assert kb (list old_kind Fido) CxStore)
    (let [logged (atom [])]
      (with-redefs [seed/release-renames   (constantly {:retired #{old_kind unused_kind}})
                    core-context/load-into identity
                    seed/load-context      (fn [& _])]
        (binding [trove/*log-fn* (fn [_ns _coords level id payload]
                                   (when (= ::starter/retired-symbol id)
                                     (swap! logged conj [level (:data (force payload))])))]
          (starter/load-into kb)))
      (is (= [[:warn {:symbol old_kind :sentexes 1}]] @logged)))))

(tu/deftest-kb starter-loads-and-reasons
  (testing "the universal rule fires on natural-world facts, landing in CxNaturalWorld"
    (is (seq (v/sentexes-matching kb '(grandparentOf Tom Ann) 'CxNaturalWorld)))
    (is (empty? (v/sentexes-matching kb '(grandparentOf Tom Ann) 'CxUniverse))))
  (testing "the genl taxonomy answers isa? queries"
    (is (v/isa? kb 'Muffet 'animal))
    (is (v/isa? kb 'Tom 'thing))
    (is (v/isa? kb 'Tweety 'animal))                  ; penguin -> bird -> animal
    (is (not (v/isa? kb 'Tom 'dog)))))

(tu/deftest-kb starter-common-sense-reasoning
  (testing "defeasible flight: eagles fly by default, penguins (flightless birds) do not"
    (is (seq   (v/sentexes-matching kb '(able Sam flying) 'CxNaturalWorld)))
    (is (empty? (v/sentexes-matching kb '(able Tweety flying) 'CxNaturalWorld)))
    (is (seq   (v/sentexes-matching kb '(not (able Tweety flying)) 'CxNaturalWorld)))
    (is (empty? (v/conflicts kb))))                   ; the strict exception resolves cleanly
  (testing "the mortality default reaches every living individual"
    (is (seq (v/sentexes-matching kb '(mortal Tom) 'CxNaturalWorld)))
    (is (seq (v/sentexes-matching kb '(mortal Muffet) 'CxNaturalWorld))))
  (testing "predicate metadata answers via the generic provers"
    (is (v/ask? kb '(ancestorOf Tom Ann)))            ; transitive closure of parentOf
    (is (v/ask? kb '(childOf Bob Tom)))               ; inverse of parentOf
    (is (v/ask? kb '(siblingOf Carol Ann)))           ; symmetric
    (is (v/ask? kb '(tangiblePartOf Piston1 Car1))))  ; transitive
  (testing "functional birthYearOf makes a second, different value a clash"
    (is (tu/stored-in-clash? kb '(birthYearOf Tom 1971) 'CxSocialWorld))))

(tu/deftest-kb every-stored-sentence-satisfies-the-naming-invariants
  ;; `nm/problems` checks a functor per *literal*, so tightening it can invalidate
  ;; content that passes at the top level and not below it.  This test checks that: the
  ;; shipped schema (`resources/kb/**`) plus the whole test-world, every sentex the
  ;; load actually stored — **derived** conclusions included, which `assert` never
  ;; name-checks because they come out of the chainer rather than from a caller.
  (let [offenders (for [h  (p/sentex-ids (:records kb))
                        :let [sx (p/get-sentex (:records kb) h)
                              ps (nm/problems (:sentence sx) (:context sx))]
                        :when (seq ps)]
                    [h (:sentence sx) (:context sx) (vec ps)])]
    (is (< 500 (count (p/sentex-ids (:records kb)))) "the load is the size it should be")
    (is (= [] (vec offenders)))))

(tu/deftest-kb no-stored-justification-holds-its-own-conclusion-among-its-antecedents
  ;; the cast's rules conclude memberships their own antecedents match through `genl`,
  ;; `(mortal Eve)` among them (`chain/restates-an-antecedent?`)
  (let [recs (:records kb)
        own  (for [jid (p/justification-ids recs)
                   :let [j (p/get-justification recs jid)]
                   :when (some #{(:consequence j)} (:antecedents j))]
               (:sentence (p/get-sentex recs (:consequence j))))]
    (is (< 1000 (count (p/justification-ids recs))) "the load is the size it should be")
    (is (= [] (vec own)))))

(tu/deftest-kb starter-documents-its-vocabulary
  (testing "every ontology type carries exactly one comment"
    (doseq [t '[thing intangible tangible temporal
                substance made natural formation body_part food organism vehicle building
                animal plant mammal bird fish reptile insect person human dog cat
                lion mouse hare wolf tortoise ant grasshopper
                penguin eagle sparrow tree flower]]
      (is (= 1 (count (core-context/comment-of kb t))) (str "type " t))))
  (testing "every domain relation is documented"
    (doseq [p '[parentOf grandparentOf childOf ancestorOf siblingOf marriedTo
                motherOf fatherOf
                likes eats owns tangiblePartOf locatedIn able abilityType
                mortal birthYearOf olderThan
                weightOf heightOf heavierThan tallerThan
                signOf trendOf derivativeOf greaterInMagnitudeThan
                qualitativeSum qualitativeDifference qualitativeProduct]]
      (is (seq (core-context/comment-of kb p)) (str "relation " p)))))

(tu/deftest-kb every-shipped-unit-converts-to-a-base-in-its-own-dimension
  ;; The unit table is the one place the schema ships individuals, and a half-stated
  ;; unit is worse than an absent one: the provers read `dimensionOf` to decide
  ;; comparability and `conversionFactor` to normalize, so a unit with one and not the
  ;; other silently answers nothing rather than failing.  This test checks that.
  (let [dimension  (into {} (map (fn [sx] (let [[_ u d] (:sentence sx)] [u d])))
                         (v/sentexes-with-functor kb 'dimensionOf {:believed? true}))
        conversion (into {} (map (fn [sx] (let [[_ u b f] (:sentence sx)] [u [b f]])))
                         (v/sentexes-with-functor kb 'conversionFactor {:believed? true}))]
    (is (seq dimension) "the table is not empty")
    (is (= (set (keys dimension)) (set (keys conversion)))
        "every unit states both its dimension and its factor")
    (doseq [[unit [base factor]] conversion]
      (is (= (dimension unit) (dimension base))
          (str unit " converts to a base of another dimension"))
      (is (number? factor) (str unit "'s factor is a number"))
      (is (pos? factor) (str unit "'s factor is positive")))
    (testing "each dimension's base unit is its own base, at factor 1"
      (doseq [[_ [base _]] conversion]
        (is (= [base 1] (conversion base))
            (str base " is a base unit, so it converts to itself unchanged"))))))

(tu/deftest-kb a-unit-table-entry-types-its-unit-and-its-dimension
  ;; `(dimensionOf Kilogram Mass)` proves `(unit_of_measure Kilogram)` and
  ;; `(physical_dimension Mass)` from CxUniverse's declarations under either reading, and
  ;; stores no `(thing Kilogram)`
  (let [entries (v/sentexes-with-functor kb 'dimensionOf {:believed? true})]
    (is (seq entries))
    (doseq [{[_ unit dimension] :sentence c :context} entries]
      (is (v/ask? kb (list 'unit_of_measure unit) c) (str unit))
      (is (v/ask? kb (list 'physical_dimension dimension) c) (str dimension))
      (is (nil? (v/handle-of kb (list 'thing unit) c)) (str unit)))))

(defn- write-forms!
  [f forms]
  (spit (io/file f) (str/join "\n" (map pr-str forms))))

(defn- counting-asserts
  "`(f)`'s value and how many `v/assert` calls it made, as `[value n]`."
  [f]
  (let [n      (atom 0)
        assert v/assert]
    (with-redefs [v/assert (fn [& args] (swap! n inc) (apply assert args))]
      (let [r (f)] [r @n]))))

(defn- with-dump
  "Call `(f start loads root)` under a `load-into` that stores one sentence and counts its
  calls in the atom `loads`.  `(start)` answers `starter/load-through-dump` over `root`,
  on a space of its own per KB.  The checkout's own edits are out of the question here,
  so `edited-since-start?` answers false."
  [f]
  (tu/with-tmp
    (fn [root]
      (let [loads  (atom 0)
            spaces (atom 0)
            open   #(doto (v/open-kb (assoc tu/starter-build-space
                                            :space [::dump (swap! spaces inc)]))
                      tu/clear-kb!)]
        (with-redefs [starter/load-into           (fn [kb]
                                                    (swap! loads inc)
                                                    (v/assert kb '(genl dump_probe thing)
                                                              'CxUniverse))
                      starter/edited-since-start? (constantly false)]
          (f #(starter/load-through-dump open root) loads root))))))

(defn- holds-probe?
  [kb]
  (boolean (some->> (v/handle-of kb '(genl dump_probe thing) 'CxUniverse) (v/believed? kb))))

(defn- dumps
  "The entries under the dump directory `root`."
  [root]
  (vec (.list (io/file root))))

(deftest a-second-start-restores-the-starter-and-runs-no-load
  (with-dump
    (fn [start loads root]
      (is (holds-probe? (start)))
      (is (= 1 (count (dumps root))))
      (is (holds-probe? (start)))
      (is (= 1 @loads)))))

(deftest a-start-under-another-switch-reading-loads-and-replaces-the-dump
  (with-dump
    (fn [start loads root]
      (start)
      (let [before (dumps root)]
        (binding [checks/*prune-subsumed-mints?* (not checks/*prune-subsumed-mints?*)]
          (is (holds-probe? (start))))
        (is (= 2 @loads))
        (is (= 1 (count (dumps root))))
        (is (not= before (dumps root))))
      (binding [argument/*assertive-arg-types?* (not argument/*assertive-arg-types?*)]
        (start))
      (is (= 3 @loads)))))

(deftest a-dump-the-import-refuses-gives-way-to-a-load-and-a-new-dump
  (with-dump
    (fn [start loads root]
      (start)
      (spit (io/file root (first (dumps root)) "meta.edn") "{:unterminated")
      (is (holds-probe? (start)))
      (is (= 2 @loads))
      (is (holds-probe? (start)))
      (is (= 2 @loads)))))

(deftest a-file-edited-after-the-jvm-started-leaves-no-dump
  (with-dump
    (fn [start loads root]
      (with-redefs [starter/edited-since-start? (constantly true)]
        (is (holds-probe? (start))))
      (is (= [] (dumps root)))
      (is (= 1 @loads)))))

(deftest the-edit-check-finds-the-source-and-the-shipped-kb-directories
  (is (boolean? (#'starter/edited-since-start?))))

(deftest a-restart-over-an-unwritten-store-loads-only-the-sources-from-the-first-changed-one
  (tu/with-tmp
    (fn [root]
      (let [a     (io/file root "CxLayA.txt")
            b     (io/file root "CxLayB.txt")
            open  #(v/open-kb {:backend :disk-log :dir (str root "/store")})
            start (fn [f] (let [kb (open)]
                            (try (second (counting-asserts #(do (starter/load-sources kb [a b])
                                                                (f kb))))
                                 (finally (v/close! kb)))))
            seen  (fn [kb] [(v/sentex-count kb) (v/handle-of kb '(linkedTo Ann Bob) 'CxLayB)])
            state (atom nil)]
        (write-forms! a '[(genlCx CxLayA CxUniverse) (genlCx CxLayB CxLayA)
                          (implies (linkedTo ?x ?y) (nearTo ?x ?y))])
        (write-forms! b '[(linkedTo Ann Bob) (linkedTo Bob Cy)])
        (is (= 5 (start #(reset! state (seen %)))) "the first start loads both files")
        (is (= 0 (start #(is (= @state (seen %))))) "an unchanged start loads nothing")
        (write-forms! b '[(linkedTo Ann Bob) (linkedTo Bob Cy) (linkedTo Cy Dee)])
        (is (= 3 (start #(do (is (= (second @state) (second (seen %))))
                             (is (v/handle-of % '(linkedTo Cy Dee) 'CxLayB)))))
            "a changed second file loads it alone")
        (let [kb (open)] (v/assert kb '(linkedTo Dee Eve) 'CxLayB) (v/close! kb))
        (is (= 6 (start (fn [_]))) "a write since the load loads every source")
        (is (= 0 (start (fn [_]))) "and the reload records the store it left")))))

(deftest ^:slow a-restart-the-load-key-skips-takes-under-a-fifth-of-a-build-or-a-reload
  (tu/with-tmp
    (fn [root]
      (let [layer (io/file root "CxLayA.txt")
            open  #(v/open-kb {:backend :disk-log :dir (str root "/store")})
            start (fn [] (let [kb (open)
                               t0 (System/nanoTime)
                               n  (second (counting-asserts
                                           #(public-starter/load-into kb {:layers [(str layer)]})))]
                           (try [n (/ (- (System/nanoTime) t0) 1e6)] (finally (v/close! kb)))))]
        (write-forms! layer (into '[(genlCx CxLayA CxUniverse)]
                                  (for [i (range 50)] (list 'dog (symbol (str "Rex" i))))))
        (let [[built build-ms]   (start)
              [again again-ms]   (start)
              _                  (let [kb (open)] (v/assert kb '(dog Rex50) 'CxLayA) (v/close! kb))
              [reload reload-ms] (start)]
          (is (< 3000 built))
          (is (= 0 again))
          (is (< 3000 reload))
          (is (< again-ms (/ build-ms 5)) (str again-ms " ms against " build-ms " ms"))
          (is (< again-ms (/ reload-ms 5)) (str again-ms " ms against " reload-ms " ms")))))))

(defn- second-start
  "`(f kb)` on the second of two starts over a disk store under `root`: the first loads
  `sources`, then `edit!` runs, and the second loads `sources'`."
  [root sources edit! sources' f]
  (let [open #(v/open-kb {:backend :disk-log :dir (str root "/store")})]
    (let [kb (open)] (try (starter/load-sources kb sources) (finally (v/close! kb))))
    (edit!)
    (let [kb (open)] (try (starter/load-sources kb sources') (f kb) (finally (v/close! kb))))))

(deftest a-restart-retracts-a-sentence-its-changed-layer-dropped
  (tu/with-tmp
    (fn [root]
      (let [a (io/file root "CxLayA.txt")]
        (write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob) (linkedTo Bob Cy)])
        (is (nil? (second-start root [a] #(write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob)])
                                [a] #(v/handle-of % '(linkedTo Bob Cy) 'CxLayA))))))))

(deftest a-restart-lowers-a-strength-its-changed-layer-lowered
  (tu/with-tmp
    (fn [root]
      (let [a (io/file root "CxLayA.txt")]
        (write-forms! a '[(genlCx CxLayA CxUniverse) (set/monotonic (linkedTo Ann Bob))])
        (is (= :default
               (second-start root [a] #(write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob)])
                             [a] #(:strength (v/sentex % (v/handle-of % '(linkedTo Ann Bob) 'CxLayA))))))))))

(deftest a-restart-retracts-a-layer-dropped-from-the-end-of-the-list
  (tu/with-tmp
    (fn [root]
      (let [a (io/file root "CxLayA.txt")
            b (io/file root "CxLayB.txt")]
        (write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob)])
        (write-forms! b '[(genlCx CxLayB CxLayA) (linkedTo Bob Cy)])
        (is (nil? (second-start root [a b] (fn []) [a] #(v/handle-of % '(linkedTo Bob Cy) 'CxLayB))))))))

(deftest a-restart-keeps-the-exception-an-unchanged-layer-states-in-a-trimmed-context
  (tu/with-tmp
    (fn [root]
      (let [a    (io/file root "a" "CxLayA.txt")
            b    (io/file root "b" "CxLayA.txt")
            rule '(implies (linkedTo ?x ?y) (knows ?x ?y))
            in?  (fn [kb s] (boolean (some->> (v/handle-of kb s 'CxLayA) (v/believed? kb))))]
        (io/make-parents a)
        (io/make-parents b)
        (write-forms! a [(list 'genlCx 'CxLayA 'CxUniverse) (list 'set/forwardRule rule)
                         (list 'exceptWhen '(enemyOf ?x ?y) rule) '(enemyOf Ann Bob)])
        (write-forms! b '[(linkedTo Ann Bob)])
        (is (= [false true]
               (second-start root [a b] #(write-forms! b '[(linkedTo Ann Bob) (linkedTo Bob Cy)])
                             [a b] (fn [kb] [(in? kb '(knows Ann Bob)) (in? kb '(knows Bob Cy))]))))))))

(deftest a-restart-keeps-a-premise-no-recorded-layer-stated
  (doseq [[row before? after?] [["written before the first load" true false]
                                ["written after a load and recorded by the reload it forces" false true]]]
    (tu/with-tmp
      (fn [root]
        (let [a     (io/file root "CxLayA.txt")
              open  #(v/open-kb {:backend :disk-log :dir (str root "/store")})
              write #(let [kb (open)]
                       (try (v/assert kb '(linkedTo Cy Dee) 'CxLayA) (finally (v/close! kb))))
              start #(let [kb (open)] (try (starter/load-sources kb [a]) (% kb) (finally (v/close! kb))))]
          (write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob)])
          (when before? (write))
          (start (fn [_]))
          (when after? (write) (start (fn [_])))
          (write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob) (linkedTo Bob Cy)])
          (is (= [true true] (start (fn [kb] (mapv #(some? (v/handle-of kb % 'CxLayA))
                                                   '[(linkedTo Cy Dee) (linkedTo Bob Cy)]))))
              row))))))

(deftest a-restart-keeps-a-sentence-an-unchanged-layer-states-at-that-layer-s-strength
  (tu/with-tmp
    (fn [root]
      (let [a (io/file root "a" "CxLayA.txt")
            b (io/file root "b" "CxLayA.txt")]
        (io/make-parents a)
        (io/make-parents b)
        (write-forms! a '[(genlCx CxLayA CxUniverse) (linkedTo Ann Bob)])
        (write-forms! b '[(set/monotonic (linkedTo Ann Bob)) (linkedTo Bob Cy)])
        (is (= :default
               (second-start root [a b] #(write-forms! b '[(linkedTo Bob Cy)])
                             [a b] #(some->> (v/handle-of % '(linkedTo Ann Bob) 'CxLayA)
                                             (v/sentex %) :strength))))))))
