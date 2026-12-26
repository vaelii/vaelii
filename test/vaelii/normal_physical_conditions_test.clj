;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.normal-physical-conditions-test
  "CxNormalPhysicalConditions: the states of matter of stuff at ordinary room temperature
  and pressure, shipped as an opt-in theory below CxUniverse.  CxWell does not see the
  theory, so the everyday contexts below CxWell assume no temperature, and a user's own
  context opts in by placing itself under CxNormalPhysicalConditions.

  Stone, wood and `metal_stuff` are solid there by default.  Each rule but wood's excepts
  a portion in another phase.  A metal or stone the KB says nothing more about comes out
  solid, and a portion of mercury, liquid by its own rule, is not concluded solid.  None of
  these states holds in a context that does not see the theory: a stone is solid at room
  temperature, and the upper ontology says nothing about the temperature."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private NPC 'CxNormalPhysicalConditions)

;; Each reader answers a boolean, so a failing `is` prints the question and not the KB.
(defn- holds-isa  [x t ctx]       (boolean (v/isa? tu/*kb* x t ctx)))
(defn- in-clash?
  "Is the sentex `sentence` stored in `context` a member of a standing nogood?"
  [kb sentence context]
  (let [h (v/handle-of kb sentence context)]
    (boolean (and h (some #(contains? (:nogood %) h)
                          (concat (v/contradictions kb) (v/conflicts kb)))))))

(tu/deftest-kb the-theory-is-opt-in-below-cxuniverse
  (testing "the theory sees the upper ontology through CxUniverse"
    (is (tu/holds-sees NPC 'CxUniverse)))
  (testing "neither CxWell nor the upper ontology sees the theory"
    (is (not (tu/holds-sees 'CxWell NPC)))
    (is (not (tu/holds-sees 'CxUniverse NPC)))))

(tu/deftest-kb cxwell-concludes-no-state-of-matter
  ;; CxWell is the everyday context with no temperature assumed: a stone and a metal stated
  ;; there are not solid there.
  (tu/with-terms [Boulder Ingot]
    (v/assert kb (list 'stone Boulder) 'CxWell)
    (v/assert kb (list 'metal_stuff Ingot) 'CxWell)
    (is (not (holds-isa Boulder 'solid 'CxWell)))
    (is (not (tu/holds-ask (list 'solid Ingot) 'CxWell)))
    (is (not (holds-isa Ingot 'solid 'CxWell)))))

(tu/deftest-kb mercury-is-a-first-order-kind-of-metal-stuff
  (is (tu/holds-genl 'mercury 'metal_stuff 'CxUniverse))
  (is (tu/holds-ask '(type mercury) 'CxUniverse))
  (is (seq (v/sentexes-matching kb '(comment mercury ?c) 'CxUniverse))))

(tu/deftest-kb stone-and-wood-are-solid-under-normal-conditions
  (tu/with-terms [CxStuff CxRoom CxElsewhere Pebble Plank]
    (v/assert kb (list 'genlCx CxStuff 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom CxStuff) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom NPC) 'CxUniverse)
    (v/assert kb (list 'genlCx CxElsewhere CxStuff) 'CxUniverse)
    (v/assert kb (list 'genlCx CxElsewhere 'CxWell) 'CxUniverse)
    (v/assert kb (list 'stone Pebble) CxStuff)
    (v/assert kb (list 'wood Plank) CxStuff)
    (testing "a user context placed under the theory reads each one solid"
      (doseq [x [Pebble Plank]]
        (is (holds-isa x 'solid CxRoom) (str x " is solid in a room"))
        (is (tu/holds-ask (list 'solid x) CxRoom))))
    (testing "a context that does not see the theory concludes no state"
      (doseq [ctx [CxStuff CxElsewhere 'CxWell 'CxUniverse]
              x   [Pebble Plank]]
        (is (not (holds-isa x 'solid ctx)) (str x " is not concluded solid in " ctx))))
    (testing "a phase is a state, not a kind: each is a default rule, not a genl edge"
      (doseq [t '[stone wood]]
        (is (not (tu/holds-genl t 'solid NPC)))
        (is (not (tu/holds-genl t 'solid 'CxUniverse)))
        (is (tu/holds-ask (list 'declined_rule_macro (list 'Quote (list 'genl t 'solid))) NPC)))
      (doseq [x [Pebble Plank]]
        (is (= :default (v/defeat-class kb (v/handle-of kb (list 'solid x) CxRoom))))))))

(tu/deftest-kb glass-is-solid-by-kind-in-every-context
  (tu/with-terms [CxStuff Pane]
    (v/assert kb (list 'genlCx CxStuff 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'glass_stuff Pane) CxStuff)
    (is (tu/holds-genl 'glass_stuff 'solid 'CxUniverse))
    (is (holds-isa Pane 'solid CxStuff) "solid in a context that does not see the theory")
    (is (not (tu/holds-ask '(declined_rule_macro (Quote (genl glass_stuff solid))) NPC))
        "a glass that melts is no glass, so the edge is stated and no rule or decline")))

(tu/deftest-kb native-mercury-is-liquid-and-not-solid-under-normal-conditions
  (tu/with-terms [CxStuff CxRoom Bead]
    (v/assert kb (list 'genlCx CxStuff 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom CxStuff) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom NPC) 'CxUniverse)
    (v/assert kb (list 'stone Bead) CxStuff)
    (v/assert kb (list 'mercury Bead) CxStuff)
    (is (holds-isa Bead 'liquid CxRoom))
    (is (not (tu/holds-ask (list 'solid Bead) CxRoom)))
    (is (not (holds-isa Bead 'solid CxRoom)))
    (let [why (v/why-not kb (list 'solid Bead) CxRoom)]
      (is (= :excepted (:reason why))
          "a portion of native mercury is stone and mercury: the stone rule applied and its exception held")
      (is (= (list 'liquid Bead) (:exception why))
          "the exception reads the liquid state the mercury rule concludes, not mercury itself"))
    (is (empty? (filter #(some #{Bead} (flatten (map :sentence (:sides %))))
                        (concat (v/contradictions kb) (v/conflicts kb)))))))

(tu/deftest-kb metal-stuff-is-solid-by-default-and-mercury-is-the-exception
  (tu/with-terms [CxStuff CxRoom CxElsewhere Nail Droplet]
    (v/assert kb (list 'genlCx CxStuff 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom CxStuff) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxRoom NPC) 'CxUniverse)
    (v/assert kb (list 'genlCx CxElsewhere CxStuff) 'CxUniverse)
    (v/assert kb (list 'genlCx CxElsewhere 'CxWell) 'CxUniverse)
    (v/assert kb (list 'metal_stuff Nail) CxStuff)
    (v/assert kb (list 'mercury Droplet) CxStuff)
    (testing "a metal the KB says nothing more about is solid in a user context under the theory"
      (is (tu/holds-ask (list 'solid Nail) CxRoom))
      (is (holds-isa Nail 'solid CxRoom)))
    (testing "the conclusion is a default, which a later fact can block"
      (let [h (v/handle-of kb (list 'solid Nail) CxRoom)]
        (is h "the firing is placed in the context below the rule and the fact")
        (is (= :default (v/defeat-class kb h)))))
    (testing "mercury is liquid and is not concluded solid"
      (is (holds-isa Droplet 'liquid CxRoom))
      (is (not (tu/holds-genl 'mercury 'liquid NPC)) "liquid by a default rule, not a genl edge")
      (is (tu/holds-ask '(declined_rule_macro (Quote (genl mercury liquid))) NPC))
      (is (holds-isa Droplet 'metal_stuff CxRoom))
      (is (not (tu/holds-ask (list 'solid Droplet) CxRoom)))
      (is (not (holds-isa Droplet 'solid CxRoom)))
      (is (= :excepted (:reason (v/why-not kb (list 'solid Droplet) CxRoom)))
          "the rule applied and its exception held"))
    (testing "no clash is reported"
      (is (not (in-clash? kb (list 'mercury Droplet) CxStuff)))
      (is (not (in-clash? kb (list 'metal_stuff Nail) CxStuff)))
      (is (empty? (filter #(some #{Droplet Nail} (flatten (map :sentence (:sides %))))
                          (concat (v/contradictions kb) (v/conflicts kb))))))
    (testing "a context that does not see the theory concludes no state"
      (doseq [ctx [CxStuff CxElsewhere 'CxWell 'CxUniverse]]
        (is (not (tu/holds-ask (list 'solid Nail) ctx)) (str "Nail solid in " ctx))
        (is (not (holds-isa Droplet 'liquid ctx)) (str "Droplet liquid in " ctx))))))

(defn- slice [ctx year] (list 'CxTimeFn ctx (list 'DatetimeFn year)))

(defn- clashes-naming
  "The sentences of every standing nogood that names one of `terms`."
  [kb terms]
  (filter #(some (set terms) (flatten (map :sentence (:sides %))))
          (concat (v/contradictions kb) (v/conflicts kb))))

(tu/deftest-kb a-phase-stated-only-in-a-time-slice-is-excepted-in-that-slice
  (tu/with-terms [CxRoom Lump Ingot]
    (v/assert kb (list 'genlCx CxRoom NPC) 'CxUniverse)
    (v/assert kb (list 'stone Lump) CxRoom)
    (v/assert kb (list 'metal_stuff Ingot) CxRoom)
    (let [hot    (slice CxRoom "2000")
          june   (slice CxRoom "2000-06")
          cooled (slice CxRoom "2001")]
      (v/assert kb (list 'liquid Lump) hot)
      (v/assert kb (list 'gas Ingot) hot)
      (testing "each portion is solid in the room, and in the 2001 slice"
        (doseq [x [Lump Ingot]]
          (is (tu/holds-ask (list 'solid x) CxRoom) (str x " solid in the room"))
          (is (tu/holds-ask (list 'solid x) cooled) (str x " solid in 2001"))))
      (testing "in the 2000 slice each portion is in its stated phase and is not concluded solid"
        (is (tu/holds-ask (list 'liquid Lump) hot))
        (is (tu/holds-ask (list 'gas Ingot) hot))
        (doseq [x [Lump Ingot]]
          (is (not (tu/holds-ask (list 'solid x) hot)) (str x " not solid in 2000"))
          (is (= :excepted (:reason (v/why-not kb (list 'solid x) hot)))
              (str "the rule applied to " x " and its exception held in the slice"))))
      (testing "a slice of a time within 2000, June 2000, sees the 2000 phase and is excepted too"
        (is (tu/holds-ask (list 'liquid Lump) june))
        (is (tu/holds-ask (list 'gas Ingot) june))
        (doseq [x [Lump Ingot]]
          (is (not (tu/holds-ask (list 'solid x) june)) (str x " not solid in June 2000"))))
      (testing "nothing clashes"
        (is (empty? (clashes-naming kb [Lump Ingot])))))))

(tu/deftest-kb each-phase-apart-from-solid-is-an-exception-to-the-stone-and-metal-rules
  (let [phases (->> (v/sentexes-matching kb '(stuff_type_by_state_of_matter ?p) 'CxUniverse)
                    (map (comp second v/sentence-of))
                    (filter #(true? (v/ask? kb (list 'diachronicallyDisjoint % 'solid) 'CxUniverse)))
                    distinct
                    sort)]
    (is (<= 3 (count phases)) (str "the walk finds the phases apart from solid: " (pr-str phases)))
    (tu/with-terms [CxRoom]
      (v/assert kb (list 'genlCx CxRoom NPC) 'CxUniverse)
      (testing "the exceptions are kept listed, one per phase in each rule, so a phase apart from solid with no exception in the stone or metal_stuff rule fails here"
        (doseq [p phases, kind '[stone metal_stuff]]
          (tu/with-terms [Portion]
            (v/assert kb (list kind Portion) CxRoom)
            (v/assert kb (list p Portion) CxRoom)
            (is (not (tu/holds-ask (list 'solid Portion) CxRoom)) (str "a " p " " kind " is not concluded solid"))
            (is (= :excepted (:reason (v/why-not kb (list 'solid Portion) CxRoom)))
                (str "the " kind " rule applied and its " p " exception held"))))))))

(defn- tumbler-of-water
  "States, below CxUniverse and so without the theory, a container made of a portion that
  is glass in 2000, when a portion of water is liquid.  In 2001 a shard is glass and a
  tangible part of that portion.  Returns the two slices.  Glass is solid by kind, so the
  case needs no temperature."
  [kb CxKitchen Tumbler TumblerGlass Water Shard]
  (let [intact (slice CxKitchen "2000")
        broken (slice CxKitchen "2001")]
    (v/assert kb (list 'genlCx CxKitchen 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'container Tumbler) CxKitchen)
    (v/assert kb (list 'madeOf Tumbler TumblerGlass) CxKitchen)
    (v/assert kb (list 'glass_stuff TumblerGlass) intact)
    (v/assert kb (list 'liquid Water) intact)
    (v/assert kb (list 'glass_stuff Shard) broken)
    (v/assert kb (list 'tangiblePartOf Shard TumblerGlass) broken)
    [intact broken]))

(tu/deftest-kb a-tumbler-of-water-its-water-and-a-shard-of-its-glass
  (tu/with-terms [CxKitchen Tumbler TumblerGlass Water Shard]
    (let [[intact broken] (tumbler-of-water kb CxKitchen Tumbler TumblerGlass Water Shard)]
      (testing "the vessel is a made container, never stuff and never glass"
        (is (holds-isa Tumbler 'made CxKitchen))
        (is (true? (v/disjoint? kb 'container 'glass_stuff 'CxUniverse)))
        (is (true? (v/query? kb (list 'not (list 'glass_stuff Tumbler)) CxKitchen {:max-depth 5}))))
      (testing "the vessel's matter is glass, and so solid"
        (is (tu/holds-ask (list 'solid TumblerGlass) intact))
        (is (tu/holds-ask (list 'substance TumblerGlass) intact)))
      (testing "the portion of water is not concluded glass"
        (is (not (tu/holds-ask (list 'glass_stuff Water) intact))))
      (testing "in 2001 the shard is glass, solid and a part of the vessel's portion of glass"
        (is (tu/holds-ask (list 'glass_stuff Shard) broken))
        (is (tu/holds-ask (list 'solid Shard) broken))
        (is (tu/holds-ask (list 'tangiblePartOf Shard TumblerGlass) broken)))
      (testing "nothing clashes"
        (is (empty? (clashes-naming kb [Tumbler TumblerGlass Water Shard])))))))

(tu/deftest-kb ^:red the-water-in-a-glass-is-derived-no-glass
  (tu/with-terms [CxKitchen Tumbler TumblerGlass Water Shard]
    (let [[intact _] (tumbler-of-water kb CxKitchen Tumbler TumblerGlass Water Shard)]
      (is (true? (v/query? kb (list 'not (list 'glass_stuff Water)) intact {:max-depth 5}))
          "red until (vaelii#377) (diachronicallyDisjoint liquid solid) concludes (not (solid ?x)) from (liquid ?x) at one time; the clash check reads the pair, and with (genl glass_stuff solid) the denial of glass would follow"))))

(defn- melted-shard
  "States one portion term in a context below CxUniverse: a substance throughout, glass
  in 2000, liquid while molten in 2001 and glass again once cooled in 2002.  Returns the
  three slices."
  [kb CxFurnace Shard]
  (let [before (slice CxFurnace "2000")
        molten (slice CxFurnace "2001")
        after  (slice CxFurnace "2002")]
    (v/assert kb (list 'genlCx CxFurnace 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'substance Shard) CxFurnace)
    (v/assert kb (list 'glass_stuff Shard) before)
    (v/assert kb (list 'liquid Shard) molten)
    (v/assert kb (list 'glass_stuff Shard) after)
    [before molten after]))

(tu/deftest-kb a-shard-melted-and-cooled-leaves-glass-and-rejoins-it-as-one-portion
  (tu/with-terms [CxFurnace Shard]
    (let [[before molten after] (melted-shard kb CxFurnace Shard)]
      (testing "before melting and after cooling the portion is glass, and so solid"
        (doseq [ctx [before after]]
          (is (tu/holds-ask (list 'glass_stuff Shard) ctx) (pr-str ctx))
          (is (tu/holds-ask (list 'solid Shard) ctx) (pr-str ctx))))
      (testing "molten, the same portion is liquid, is not concluded glass, and is still a substance"
        (is (tu/holds-ask (list 'liquid Shard) molten))
        (is (not (tu/holds-ask (list 'glass_stuff Shard) molten)))
        (is (not (tu/holds-ask (list 'solid Shard) molten)))
        (is (tu/holds-ask (list 'substance Shard) molten)))
      (testing "nothing clashes"
        (is (empty? (clashes-naming kb [Shard])))))))

(tu/deftest-kb ^:red a-molten-shard-is-derived-no-glass
  (tu/with-terms [CxFurnace Shard]
    (let [[_ molten _] (melted-shard kb CxFurnace Shard)]
      (is (true? (v/query? kb (list 'not (list 'glass_stuff Shard)) molten {:max-depth 5}))
          "red until (vaelii#377) (diachronicallyDisjoint liquid solid) concludes (not (solid Shard)) from (liquid Shard) in the slice, the failing link from liquid through (genl glass_stuff solid)"))))
