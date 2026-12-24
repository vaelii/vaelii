;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.computing-test
  "The computing vocabulary of CxTra: the relations over software tools, their invocations
  and receipts, media resources and network names, shipped in the opt-in theory CxTra
  below CxUniverse.  CxWell does not see the theory, so a context below CxWell reads no
  computing relation, and a user's own context opts in by placing itself under CxTra.

  The twelve relations, their argument declarations and the seventeen kinds the relations
  are typed over are all stated in CxTra, so a context reads a kind's `genl` edges and
  its disjointness only where it sees the theory: CxUniverse and CxWell read none.
  One default rule reads an agent's `able` from its tools.  An invocation and a
  receipt are events, and so causal whatever the tool."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private CPT 'CxTra)

(def ^:private binary-relations
  '[toolName toolInvoked resourceUrl receipt probesPredicate dnsResolvesTo agentHasTool
    toolEnablesAbility hostedBy])

(def ^:private ternary-relations
  '[toolInvocationArg toolArgType toolArgComment])

(def ^:private kinds
  '[running_software software_tool command_line_tool mcp_tool read_only_software_tool
    write_capable_software_tool information digital_artifact hosted_object media_resource
    image video tool_invocation tool_receipt ip_address ipv4_address ipv6_address])

;; Each reader answers a boolean, so a failing `is` prints the question and not the KB.
(defn- declared-positions
  "The count of `arg` and `quotedArg` declarations of `p` that `ctx` reads."
  [p ctx]
  (+ (count (v/ask tu/*kb* (list 'arg p '?n '?t) ctx))
     (count (v/ask tu/*kb* (list 'quotedArg p '?n '?t) ctx))))

(defn- problem-types
  "The `:type` of each problem `check` reports for `sentence` in `ctx`, or of the argument
  conviction `assert` holds it inert under, under the constraint-only reading of the
  argument declarations."
  [sentence ctx]
  (tu/without-entailing
   (or (not-empty (mapv :type (v/check tu/*kb* sentence ctx)))
       (into [] (keep :type) [(tu/write-conviction tu/*kb* sentence ctx)]))))

(tu/deftest-kb the-theory-is-opt-in-below-cxuniverse
  (testing "the theory sees the upper ontology through CxUniverse"
    (is (tu/holds-sees CPT 'CxUniverse)))
  (testing "CxUniverse states the theory's context membership beside the other shipped contexts"
    (is (some #(v/premise? kb (:id %))
              (v/sentexes-matching kb (list 'context CPT) 'CxUniverse))))
  (testing "neither CxWell nor the upper ontology sees the theory"
    (is (not (tu/holds-sees 'CxWell CPT)))
    (is (not (tu/holds-sees 'CxUniverse CPT)))))

(tu/deftest-kb the-theory-declares-every-relation-and-comments-it-once
  (doseq [p binary-relations]
    (is (tu/holds-ask (list 'binary_predicate p) CPT) (str p " is binary in the theory")))
  (doseq [p ternary-relations]
    (is (tu/holds-ask (list 'ternary_predicate p) CPT) (str p " is ternary in the theory")))
  (doseq [p (concat binary-relations ternary-relations)]
    (is (= 1 (count (v/sentexes-matching kb (list 'comment p '?c) CPT)))
        (str p " carries one comment in the theory"))
    (is (pos? (declared-positions p CPT)) (str p " declares a position in the theory"))))

(tu/deftest-kb the-kinds-are-stated-in-the-theory-with-one-comment-each
  (doseq [k kinds]
    (is (= 1 (count (v/sentexes-matching kb (list 'comment k '?c) CPT)))
        (str k " carries one comment in the theory"))
    (is (empty? (v/sentexes-matching kb (list 'comment k '?c) 'CxUniverse))
        (str k " carries no comment in CxUniverse"))
    (is (tu/holds-genl k 'thing CPT) (str k " reaches thing from the theory")))
  (testing "the placements"
    (is (tu/holds-genl 'software_tool 'computer_program CPT))
    (is (not (tu/holds-genl 'software_tool 'running_software CPT)))
    (is (tu/holds-genl 'running_software 'intangible CPT))
    (is (tu/holds-genl 'running_software 'causal CPT))
    (is (tu/holds-genl 'read_only_software_tool 'acausal CPT))
    (is (tu/holds-genl 'write_capable_software_tool 'acausal CPT))
    (is (tu/holds-genl 'tool_receipt 'information CPT))
    (is (tu/holds-genl 'tool_receipt 'acausal CPT))
    (is (not (tu/holds-genl 'tool_receipt 'event CPT)))
    (is (tu/holds-genl 'media_resource 'hosted_object CPT) "a hosted copy is a hosted object")
    (is (tu/holds-genl 'media_resource 'causal CPT) "a hosted copy is causal")
    (is (tu/holds-genl 'media_resource 'intangible CPT))
    (is (not (tu/holds-genl 'media_resource 'information CPT)) "a hosted copy is not information")
    (doseq [d '[situation running_software person organization]]
      (is (v/disjoint? kb 'media_resource d CPT) (str "a hosted copy is disjoint from " d)))
    (doseq [k '[image video]]
      (is (tu/holds-genl k 'digital_artifact CPT) (str k " is a digital artifact"))
      (is (tu/holds-genl k 'acausal CPT) (str k " is information, and so acausal"))
      (is (not (tu/holds-genl k 'media_resource CPT)) (str k " is not the hosted copy")))
    (is (tu/holds-genl 'tool_invocation 'event CPT))
    (is (tu/holds-genl 'ipv4_address 'ip_address CPT))
    (is (tu/holds-genl 'ipv6_address 'ip_address CPT))
    (is (tu/holds-genl 'ip_address 'string CPT)))
  (testing "the separations"
    (is (v/disjoint? kb 'running_software 'event CPT))
    (is (v/disjoint? kb 'running_software 'expression CPT))
    (is (v/disjoint? kb 'tool_receipt 'tool_invocation CPT))
    (is (v/disjoint? kb 'image 'video CPT))
    (is (v/disjoint? kb 'ipv4_address 'ipv6_address CPT))))

(tu/deftest-kb a-context-under-the-theory-derives-the-declared-argument-types
  (tu/with-terms [CxDesk Grep Remove CallOne CallTwo Slip Clip Pic]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (tu/with-entailing
      (v/assert kb (list 'read_only_software_tool Grep) CxDesk)
      (v/assert kb (list 'write_capable_software_tool Remove) CxDesk)
      (v/assert kb (list 'toolInvoked CallOne Grep) CxDesk)
      (v/assert kb (list 'toolInvoked CallTwo Remove) CxDesk)
      (v/assert kb (list 'receipt CallOne Slip) CxDesk)
      (v/assert kb (list 'resourceUrl Clip "https://example.org/clip") CxDesk)
      (v/assert kb (list 'image Pic) CxDesk)
      (v/assert kb (list 'carries Clip Pic) CxDesk))
    (testing "a read-only tool and a write-capable tool are both programs, and so acausal"
      (is (v/isa? kb Grep 'computer_program CxDesk))
      (is (v/isa? kb Grep 'acausal CxDesk))
      (is (v/isa? kb Remove 'acausal CxDesk))
      (is (v/isa? kb Grep 'intangible CxDesk)))
    (testing "the first argument of toolInvoked is derived a tool_invocation"
      (doseq [call [CallOne CallTwo]]
        (is (v/isa? kb call 'tool_invocation CxDesk))
        (is (v/isa? kb call 'event CxDesk))))
    (testing "the second argument of receipt is derived a tool_receipt"
      (is (v/isa? kb Slip 'tool_receipt CxDesk))
      (is (v/isa? kb Slip 'acausal CxDesk) "a tool receipt is information, and so acausal"))
    (testing "the first argument of resourceUrl is derived a media_resource, a causal hosted copy"
      (is (v/isa? kb Clip 'media_resource CxDesk))
      (is (v/isa? kb Clip 'causal CxDesk))
      (is (not (v/isa? kb Clip 'information CxDesk)) "the hosted copy is not the picture"))
    (testing "the image a hosted copy carries is information"
      (is (v/isa? kb Pic 'information CxDesk))
      (is (v/isa? kb Pic 'acausal CxDesk))
      (is (not (v/isa? kb Pic 'media_resource CxDesk))))
    ;; An invocation is an event, so causal whatever its tool.  Unbounded, the node
    ;; engine expands every CxWell rule concluding a spec of `causal`, about 30x per level.
    (testing "an invocation is causal as every event is, and never acausal"
      (doseq [call [CallOne CallTwo]]
        (is (true? (v/provable? kb (list 'causal call) CxDesk {:max-depth 2})) (str call " causal"))
        (is (false? (v/provable? kb (list 'acausal call) CxDesk {:max-depth 2})) (str call " acausal"))))
    (testing "no clash is reported"
      (is (empty? (filter #(some #{CallOne CallTwo Grep Remove Slip Clip Pic}
                                 (flatten (map :sentence (:sides %))))
                          (concat (v/contradictions kb) (v/conflicts kb))))))))

(tu/deftest-kb a-hosted-copy-stated-acausal-is-a-clash
  (tu/with-entailing
    (tu/with-terms [CxDesk Clip]
      (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
      (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
      (v/assert kb (list 'resourceUrl Clip "https://example.org/clip") CxDesk)
      (is (true? (tu/stored-in-clash? kb (list 'acausal Clip) CxDesk))
          "a media resource stated acausal meets the derived causal across the partition of thing"))))

(def ^:private hosted-kinds
  '[pull_request forge_repository discord_message media_resource discord_channel])

(tu/deftest-kb a-hosted-object-is-aspatial-causal-and-intangible
  (is (tu/holds-genl 'hosted_object 'aspatial CPT))
  (is (tu/holds-genl 'hosted_object 'causal CPT))
  (is (tu/holds-genl 'hosted_object 'intangible CPT))
  (is (not (tu/holds-genl 'hosted_object 'information CPT)))
  (doseq [d '[situation running_software organization person]]
    (is (boolean (v/disjoint? kb 'hosted_object d CPT))
        (str "a hosted object is disjoint from " d)))
  (testing "aspatial separates a hosted object from a person, who is spatial, unstated"
    (is (not-any? #(v/premise? kb (:id %))
                  (v/sentexes-matching kb '(disjoint hosted_object person) CPT))))
  (doseq [k hosted-kinds]
    (is (tu/holds-genl k 'hosted_object CPT) (str k " is a hosted object"))
    (is (tu/holds-genl k 'aspatial CPT) (str k " is aspatial"))))

(tu/deftest-kb hollow-is-disjoint-from-every-hosted-object-kind
  (doseq [k (cons 'hosted_object hosted-kinds)]
    (is (boolean (v/disjoint? kb 'hollow k CPT)) (str "hollow is disjoint from " k))))

(tu/deftest-kb hostedBy-derives-a-hosted-object-and-its-running-software
  (tu/with-terms [CxDesk Note Farm]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (is (tu/holds-ask '(arg hostedBy 1 hosted_object) CPT))
    (is (tu/holds-ask '(arg hostedBy 2 running_software) CPT))
    (tu/with-entailing
      (v/assert kb (list 'hostedBy Note Farm) CxDesk))
    (is (boolean (v/isa? kb Note 'hosted_object CxDesk)))
    (is (boolean (v/isa? kb Note 'causal CxDesk)))
    (is (boolean (v/isa? kb Farm 'running_software CxDesk)))))

(tu/deftest-kb a-hosted-object-stated-spatial-is-a-clash
  (tu/with-entailing
    (tu/with-terms [CxDesk Note Clip]
      (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
      (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
      (v/assert kb (list 'hosted_object Note) CxDesk)
      (v/assert kb (list 'resourceUrl Clip "https://example.org/clip") CxDesk)
      (is (true? (tu/stored-in-clash? kb (list 'spatial Note) CxDesk))
          "a hosted object stated spatial meets the aspatial it is placed under")
      (is (true? (tu/stored-in-clash? kb (list 'spatial Clip) CxDesk))
          "a media resource stated spatial is a clash"))))

(tu/deftest-kb a-context-that-does-not-see-the-theory-reads-only-its-decontextualized-marks
  (tu/with-terms [CxElsewhere Grep CallOne]
    (v/assert kb (list 'genlCx CxElsewhere 'CxWell) 'CxUniverse)
    (v/assert kb (list 'read_only_software_tool Grep) CxElsewhere)
    (v/assert kb (list 'toolInvoked CallOne Grep) CxElsewhere)
    (doseq [ctx [CxElsewhere 'CxWell 'CxUniverse]]
      (testing (str "no other declaration of a computing relation is read in " ctx)
        ;; The exact-arity classes and `functional` are decontextualized marks, so each
        ;; membership has a copy in CxUniverse, read there and in every context below it.
        (doseq [p binary-relations]
          (is (tu/holds-ask (list 'binary_predicate p) ctx) (str p " in " ctx)))
        (is (tu/holds-ask '(functional toolName) ctx) (str "the functional mark in " ctx))
        (doseq [p ternary-relations]
          (is (tu/holds-ask (list 'ternary_predicate p) ctx) (str p " in " ctx)))
        (doseq [p (concat binary-relations ternary-relations)]
          (is (zero? (declared-positions p ctx)) (str p " in " ctx))
          (is (empty? (v/sentexes-matching kb (list 'comment p '?c) ctx)) (str p " in " ctx)))))
    (testing "the stated fact holds and no argument type is derived from it"
      (is (tu/holds-ask (list 'toolInvoked CallOne Grep) CxElsewhere))
      (is (not (v/isa? kb CallOne 'tool_invocation CxElsewhere))))
    (testing "a wrongly typed argument is not convicted there"
      (is (empty? (problem-types (list 'toolInvoked CallOne 5) CxElsewhere)))
      (is (empty? (problem-types (list 'toolName Grep 5) CxElsewhere))))
    (testing "the kinds are the theory's, so no context that does not see it reads a placement"
      (doseq [ctx [CxElsewhere 'CxWell 'CxUniverse] k kinds]
        (is (not (tu/holds-genl k 'thing ctx)) (str k " in " ctx)))
      (is (not (v/isa? kb Grep 'acausal CxElsewhere))))
    (testing "the default audit, read from CxWell, sweeps none of the kinds"
      (let [swept (into #{} (mapcat (juxt :a :b)) (:pairs-data (v/disjointness-audit kb)))]
        (is (not-any? swept kinds))))))

(tu/deftest-kb check-convicts-a-wrongly-typed-argument-under-the-constraint-only-reading
  ;; the conviction is read under the constraint-only reading: under the default reading an
  ;; argument declaration derives the type it names and convicts no symbol.
  (tu/with-terms [CxDesk Grep CallOne CallTwo Pebble]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'read_only_software_tool Grep) CxDesk)
    (v/assert kb (list 'tool_invocation CallOne) CxDesk)
    (v/assert kb (list 'tool_invocation CallTwo) CxDesk)
    (v/assert kb (list 'stone Pebble) CxDesk)
    (testing "a well-typed sentence draws no problem"
      (is (empty? (problem-types (list 'toolInvoked CallOne Grep) CxDesk)))
      (is (empty? (problem-types (list 'toolName Grep "grep") CxDesk)))
      (is (empty? (problem-types (list 'dnsResolvesTo "example.org" "192.0.2.1") CxDesk)))
      (is (empty? (problem-types (list 'probesPredicate Grep 'parentOf) CxDesk)))
      (is (empty? (problem-types (list 'toolArgType Grep "pattern" 'string) CxDesk))))
    (testing "toolInvoked takes a software tool in position 2"
      (is (= [:arg-type] (problem-types (list 'toolInvoked CallOne Pebble) CxDesk))
          "a stone is tangible and a software tool is intangible")
      (is (= [:arg-type] (problem-types (list 'toolInvoked CallOne 5) CxDesk)))
      (is (= [:arg-type] (problem-types (list 'toolInvoked CallOne "grep") CxDesk))))
    (testing "receipt takes a tool receipt in position 2"
      (is (= [:arg-type] (problem-types (list 'receipt CallOne CallTwo) CxDesk))
          "a tool invocation is disjoint from a tool receipt"))
    (testing "a position declared with quotedArg takes a string"
      (is (= [:quoted-arg-type] (problem-types (list 'toolName Grep 5) CxDesk)))
      (is (= [:quoted-arg-type] (problem-types (list 'dnsResolvesTo "example.org" 5) CxDesk))))
    (testing "probesPredicate takes a predicate in position 2"
      (is (= [:arg-type] (problem-types (list 'probesPredicate Grep "parentOf") CxDesk))))))

(tu/deftest-kb a-tool-has-one-name
  (tu/with-terms [CxDesk Grep]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'read_only_software_tool Grep) CxDesk)
    (v/assert kb (list 'toolName Grep "grep") CxDesk)
    (is (tu/holds-ask (list 'toolName Grep "grep") CxDesk))
    (is (tu/stored-in-clash? kb (list 'toolName Grep "egrep") CxDesk)
        "a second, different name is stored as a member of a functional nogood")))

(tu/deftest-kb a-tool-confers-what-it-enables-on-an-agent-by-default
  (tu/with-entailing
    (tu/with-terms [CxDesk Viewer Rover Ghost]
      (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
      (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
      (v/assert kb (list 'read_only_software_tool Viewer) CxDesk)
      (v/assert kb (list 'toolEnablesAbility Viewer 'image_viewing) CxDesk)
      (v/assert kb (list 'dog Rover) CxDesk)
      (v/assert kb (list 'agentHasTool Rover Viewer) CxDesk)
      (v/assert kb (list 'agentHasTool Ghost Viewer) CxDesk)
      (testing "an agent that has the tool can be the doer of the kind"
        (is (tu/holds-ask (list 'able Rover 'image_viewing) CxDesk)))
      (testing "position 1 of agentHasTool concludes whatever has a tool an agent, so the guard holds of it"
        (is (v/isa? kb Ghost 'agent CxDesk))
        (is (tu/holds-ask (list 'able Ghost 'image_viewing) CxDesk)))
      (testing "the tool itself is not concluded able"
        (is (not (tu/holds-ask (list 'able Viewer 'image_viewing) CxDesk))))
      (testing "a context that does not see the theory concludes nothing"
        (v/assert kb (list 'agentHasTool Rover Viewer) 'CxWell)
        (v/assert kb (list 'toolEnablesAbility Viewer 'image_viewing) 'CxWell)
        (is (not (tu/holds-ask (list 'able Rover 'image_viewing) 'CxWell))))
      (testing "the conclusion is a default, so a monotonic denial defeats it"
        (v/assert kb (list 'not (list 'able Rover 'image_viewing)) CxDesk
                  {:strength :monotonic})
        (is (not (tu/holds-ask (list 'able Rover 'image_viewing) CxDesk)))))))

(tu/deftest-kb running-software-is-causal-so-a-tool-confers-what-it-enables-on-a-seat
  (tu/with-terms [CxDesk CxOdd Viewer Pod Slip Note]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'read_only_software_tool Viewer) CxDesk)
    (v/assert kb (list 'toolEnablesAbility Viewer 'image_viewing) CxDesk)
    (v/assert kb (list 'seat Pod) CxDesk)
    (v/assert kb (list 'agent Pod) CxDesk)
    (v/assert kb (list 'agentHasTool Pod Viewer) CxDesk)
    (testing "running software is causal, and so temporal without a stated edge"
      (is (tu/holds-genl 'running_software 'causal CPT))
      (is (tu/holds-genl 'running_software 'temporal CPT))
      (is (not-any? #(v/premise? kb (:id %))
                    (v/sentexes-matching kb '(genl running_software temporal) CPT))))
    (testing "a read-only software tool is a program, and so acausal; the seat that has it is causal"
      (is (tu/holds-genl 'read_only_software_tool 'acausal CPT))
      (is (not (tu/holds-genl 'read_only_software_tool 'causal CPT)))
      (is (tu/holds-ask (list 'acausal Viewer) CxDesk))
      (is (not (tu/holds-ask (list 'causal Viewer) CxDesk))))
    (testing "a seat holding a tool can be the doer of the kind the tool enables"
      (is (tu/holds-ask (list 'causal Pod) CxDesk))
      (is (tu/holds-ask (list 'able Pod 'image_viewing) CxDesk)))
    (testing "no clash is reported"
      (is (empty? (filter #(some #{Viewer Pod} (flatten (map :sentence (:sides %))))
                          (concat (v/contradictions kb) (v/conflicts kb))))))
    (testing "the tool position of both relations takes a temporal thing"
      (is (tu/holds-ask '(arg agentHasTool 2 temporal) CPT))
      (is (tu/holds-ask '(arg toolEnablesAbility 1 temporal) CPT)))
    (testing "an acausal program and a tangible tool are both well typed in a tool position"
      (v/assert kb (list 'genlCx CxOdd 'CxWell) 'CxUniverse)
      (v/assert kb (list 'genlCx CxOdd CPT) 'CxUniverse)
      (v/assert kb (list 'seat Pod) CxOdd)
      (v/assert kb (list 'agent Pod) CxOdd)
      (v/assert kb (list 'computer_program Slip) CxOdd)
      (v/assert kb (list 'machine Note) CxOdd)
      (is (empty? (problem-types (list 'agentHasTool Pod Slip) CxOdd)))
      (is (empty? (problem-types (list 'agentHasTool Pod Note) CxOdd)))
      (is (empty? (problem-types (list 'toolEnablesAbility Slip 'image_viewing) CxOdd))))))

(tu/deftest-kb an-integer-in-a-tool-position-is-convicted
  (tu/with-terms [CxDesk Pod]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'seat Pod) CxDesk)
    (testing "an integer is atemporal, so in either tool position it is convicted under the constraint-only reading"
      (is (= [:arg-type] (problem-types (list 'agentHasTool Pod 91) CxDesk)))
      (is (= [:arg-type] (problem-types (list 'toolEnablesAbility 91 'image_viewing) CxDesk))))))

(tu/deftest-kb running-software-is-spatiotemporal-and-causal
  (testing "running software has a location in physical space and in time, and no mass"
    (is (tu/holds-genl 'running_software 'spatiotemporal CPT))
    (is (tu/holds-genl 'running_software 'spatial CPT))
    (is (tu/holds-genl 'running_software 'intangible CPT)))
  (testing "running software can be a cause"
    (is (tu/holds-genl 'running_software 'causal CPT))))

(tu/deftest-kb a-computer-program-is-an-acausal-conceptual-work
  (is (= 1 (count (v/sentexes-matching kb '(comment computer_program ?c) CPT)))
      "computer_program carries one comment in the theory")
  (is (empty? (v/sentexes-matching kb '(comment computer_program ?c) 'CxUniverse)))
  (testing "a program is a conceptual work, and so information and acausal"
    (is (tu/holds-genl 'computer_program 'conceptual_work CPT))
    (is (tu/holds-genl 'computer_program 'information CPT))
    (is (tu/holds-genl 'computer_program 'acausal CPT)))
  (testing "a program is not a run of it, derived from causal and acausal"
    (is (v/disjoint? kb 'computer_program 'running_software CPT))
    (is (empty? (v/sentexes-matching kb '(disjoint computer_program running_software) CPT))))
  (testing "a program and a run of it are related once, not by seeAlso each way"
    (is (seq (v/sentexes-matching kb '(termsRelated running_software computer_program) CPT)))
    (is (empty? (v/sentexes-matching kb '(seeAlso running_software computer_program) CPT)))))

(tu/deftest-kb runs-program-is-a-typed-spec-of-performance-of-work
  (is (tu/holds-ask '(binary_predicate runsProgram) CPT))
  (is (= 1 (count (v/sentexes-matching kb '(comment runsProgram ?c) CPT)))
      "runsProgram carries one comment in the theory")
  (testing "runsProgram specializes performanceOfWork and states both positions"
    (is (tu/holds-genl 'runsProgram 'performanceOfWork CPT))
    (is (tu/holds-ask '(arg runsProgram 1 running_software) CPT))
    (is (tu/holds-ask '(arg runsProgram 2 computer_program) CPT)))
  (tu/with-terms [CxDesk IndexerRun Indexer]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (tu/with-entailing
      (v/assert kb (list 'running_software IndexerRun) CxDesk)
      (v/assert kb (list 'computer_program Indexer) CxDesk))
    (testing "a run of a program loads with no argument problem"
      (is (empty? (problem-types (list 'runsProgram IndexerRun Indexer) CxDesk))))
    (tu/with-entailing
      (v/assert kb (list 'runsProgram IndexerRun Indexer) CxDesk))
    (testing "a run of a program is a performance of the program"
      (is (tu/holds-ask (list 'runsProgram IndexerRun Indexer) CxDesk))
      (is (tu/holds-ask (list 'performanceOfWork IndexerRun Indexer) CxDesk)))
    (testing "no clash is reported"
      (is (empty? (filter #(some #{IndexerRun Indexer} (flatten (map :sentence (:sides %))))
                          (concat (v/contradictions kb) (v/conflicts kb))))))))

(tu/deftest-kb runs-program-convicts-a-wrongly-typed-argument-under-the-constraint-only-reading
  (tu/with-terms [CxDesk IndexerRun Indexer Pebble Recital]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'running_software IndexerRun) CxDesk)
    (v/assert kb (list 'computer_program Indexer) CxDesk)
    (v/assert kb (list 'stone Pebble) CxDesk)
    (v/assert kb (list 'event Recital) CxDesk)
    (testing "position 1 takes running software"
      (is (= [:arg-type] (problem-types (list 'runsProgram Indexer Indexer) CxDesk))
          "a program is acausal and running software is causal")
      (is (= [:arg-type] (problem-types (list 'runsProgram Recital Indexer) CxDesk))
          "an event is not running software"))
    (testing "position 2 takes a computer program"
      (is (= [:arg-type] (problem-types (list 'runsProgram IndexerRun Pebble) CxDesk))
          "a stone is tangible and a program is intangible")
      (is (= [:arg-type] (problem-types (list 'runsProgram IndexerRun IndexerRun) CxDesk))
          "a run is causal and a program is acausal"))))

(tu/deftest-kb running-software-that-is-an-agent-is-a-software-agent
  (tu/with-terms [CxDesk Fixer CronJob]
    (v/assert kb (list 'genlCx CxDesk 'CxWell) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDesk CPT) 'CxUniverse)
    (v/assert kb (list 'running_software Fixer) CxDesk)
    (v/assert kb (list 'agent Fixer) CxDesk)
    (v/assert kb (list 'running_software CronJob) CxDesk)
    (testing "the intersection concludes the membership from both halves"
      (is (tu/holds-ask (list 'software_agent Fixer) CxDesk)))
    (testing "running software not known an agent is not concluded one"
      (is (not (tu/holds-ask (list 'software_agent CronJob) CxDesk))))
    (testing "a software agent is an agent and running software"
      (is (tu/holds-genl 'software_agent 'agent CPT))
      (is (tu/holds-genl 'software_agent 'running_software CPT)))))
