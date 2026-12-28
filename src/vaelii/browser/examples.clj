;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.browser.examples
  "Worked examples of the reasoning the shipped ontology actually does — the data, and
  the one function that runs one.

  **Nothing here is a story about the engine.**  Each example names the sentexes it
  rests on, and those are looked up in the live KB before anything is claimed: an
  example whose `rests-on` sentences are not stored is reported *unavailable* rather
  than answered, so switching to another corpus greys the examples out instead of
  silently showing a verdict computed from vocabulary that is not there.  The verdict
  itself is an ordinary `ask` / `escalate` / `check`, and the proof is `why`.

  Two kinds, and the split is about what the KB ships rather than about presentation:

    **read-only** — no premises.  The shipped schema is types, taxonomy, metadata and
    rules, so everything asked *of kinds* is answerable with no write at all, and the
    page computes it on render.  This is where the taxonomy, `transitiveInArg`,
    disjointness and the predicate meta-ontology live.

    **sandboxed** — premises naming individuals.  The starter ships no cast (the
    fables and their casts live in the test-world), so an example about defaults,
    joins or refusals has to bring its own, and it writes them into the reader's own
    sandbox context.  Nothing shipped can see in, and the sandbox reset takes the
    whole thing away.

  `:expect` is what the ontology is supposed to answer, and `examples_test` asserts
  every one of them — so the page cannot drift away from the KB it describes."
  (:require [vaelii.browser.access :as v]))

;; ---- the table ----------------------------------------------------------

(def examples
  "Every worked example, in the order the page shows them.  `:rests-on` is
  `[sentence context]` pairs — real stored sentexes, linked on the page and looked up
  to decide availability.  `:premises` are sentences written into the sandbox, types
  first so the `arg` checks bind."
  [;; ---- taxonomy: what a closure answers that no sentex says ----------
   {:id "genl-chain" :group "Taxonomy"
    :title "A chain nobody stored"
    :shows "Two stored edges, one question they never state. Transitivity is a cached
            closure rather than a rule, so the answer costs a set lookup and no chaining
            at all — and no (genl penguin vertebrate) sentex is ever materialized."
    :rests-on [['(genl penguin bird) 'CxUniverse]
               ['(genl bird vertebrate) 'CxUniverse]]
    :goal '(genl penguin vertebrate) :context 'CxWell :expect :yes}

   {:id "disjoint-metatype" :group "Taxonomy"
    :title "Ten separations from one declaration"
    :shows "Nobody wrote that a penguin is not a dog. One disjoint_metatype separates the
            five vertebrate classes pairwise, and genl carries each separation down to
            every subtype. The pairs are consulted, never stored: retract the metatype
            and all ten go at once."
    :rests-on [['(disjoint_metatype vertebrate_class) 'CxUniverse]
               ['(vertebrate_class bird) 'CxUniverse]
               ['(vertebrate_class mammal) 'CxUniverse]]
    :goal '(disjoint penguin dog) :context 'CxWell :expect :yes}

   {:id "arg-preserving" :group "Taxonomy"
    :title "A claim about kinds, reaching kinds it never mentions"
    :shows "(typeLargerThan mammal insect) is a claim about two kinds. Because typeLargerThan is
            declared transitiveInArgInverse along genl on both positions, it answers about every
            pair of subkinds beneath it — here dogs and ants, about whose sizes the KB
            holds nothing whatever."
    :rests-on [['(typeLargerThan mammal insect) 'CxSize]
               ['(transitiveInArgInverse typeLargerThan 1 genl) 'CxUniverse]
               ['(transitiveInArgInverse typeLargerThan 2 genl) 'CxUniverse]]
    :goal '(typeLargerThan dog ant) :context 'CxWell :expect :yes}

   {:id "arg-preserving-stops" :group "Taxonomy"
    :title "…and does not reach the other way"
    :shows "The same declaration, the converse question. Preservation moves an argument
            down the hierarchy; it does not make the relation symmetric, and typeLargerThan
            is declared asymmetric besides. A KB that answered this would be inventing."
    :rests-on [['(typeLargerThan mammal insect) 'CxSize]
               ['(asymmetric typeLargerThan) 'CxUniverse]]
    :goal '(typeLargerThan ant dog) :context 'CxWell :expect :no}

   ;; ---- the vocabulary reasoning about itself -------------------------
   {:id "metadata-to-type" :group "Predicates about predicates"
    :title "Declaring a property concludes a type"
    :shows "(symmetric friendOf) is metadata the engine reads. Because `symmetric` is
            itself a kind of binary_predicate — (genl symmetric binary_predicate) in CxUniverse
            — the same assertion classifies friendOf as a binary_predicate, with no derived
            twin between the mark and the type."
    :rests-on [['(symmetric friendOf) 'CxUniverse]
               ['(genl symmetric binary_predicate) 'CxUniverse]]
    :goal '(binary_predicate friendOf) :context 'CxWell :expect :yes}

   {:id "arity-by-class" :group "Predicates about predicates"
    :title "The exact class is the arity"
    :shows "typeLargerThan is declared a binary_predicate, which is a binary through
            (genl binary_predicate binary), and every reader of an arity reads that
            class: the position query answers that a second argument exists. No rule
            concludes (arity typeLargerThan 2), since arity is forced-monotonic; an asserted (arity R 2) concludes (binary R) the other way."
    :rests-on [['(binary_predicate typeLargerThan) 'CxUniverse]
               ['(genl binary_predicate binary) 'CxUniverse]]
    :goal '(admitsArgnum typeLargerThan 2) :context 'CxWell :expect :yes}

   {:id "type-level" :group "Predicates about predicates"
    :title "A relation between kinds, marked as one"
    :shows "typeLargerThan relates kinds and parentOf relates individuals, and the KB says
            which is which. relation_kind is a disjoint_metatype over the two, so a
            predicate is at most one of them — asking whether typeLargerThan relates
            individuals is answered no, not merely left unanswered."
    :rests-on [['(type_relation_predicate typeLargerThan) 'CxUniverse]
               ['(disjoint_metatype relation_kind) 'CxUniverse]]
    :goal '(instance_relation_predicate typeLargerThan) :context 'CxWell :expect :no}

   {:id "part-type" :group "Predicates about predicates"
    :title "Preserved on one position and not the other"
    :shows "Nobody wrote that penguins have wings. partType is declared transitiveInArgInverse
            along genl on its first position only, and that asymmetry is the claim: a
            kind of bird has whatever parts birds have, while birds having wings says
            nothing about which kinds of wing. Compare typeLargerThan, which is declared on
            both — each position is a separate decision about the relation."
    :rests-on [['(partType bird wing) 'CxAnatomy]
               ['(transitiveInArgInverse partType 1 genl) 'CxUniverse]
               ['(genl penguin bird) 'CxUniverse]]
    :goal '(partType penguin wing) :context 'CxWell :expect :yes}

   ;; ---- defaults and their exceptions ---------------------------------
   {:id "default-alive" :group "Defaults and exceptions"
    :title "Alive until told otherwise"
    :shows "Nobody said Rex was alive. A default rule concludes it of every
            organism, and nothing about being a dog mentions organisms — the rule's
            antecedent is matched by fanning it out over the subtype closure. The
            conclusion is defeasible, which the next card is about."
    :rests-on [['(exceptWhen (busted ?x)
                             (set/defaultRule (implies (and (organism ?x)) (alive ?x))))
                'CxBiology]]
    :premises '[(dog RexEx)]
    :goal '(alive RexEx) :expect :yes}

   {:id "default-dead" :group "Defaults and exceptions"
    :title "…and the death is a claim, not an absence"
    :shows "Assert the death and the alive rule stops firing — its own exceptWhen
            blocks it, so there is no conclusion to defeat and nothing to arbitrate. A
            separate rule concludes the negation, so the KB ends up holding that Max is
            not alive rather than merely failing to conclude that he is. Those are
            different claims, and only the first supports an argument."
    :rests-on [['(implies (and (busted ?x)) (not (alive ?x))) 'CxBiology]]
    ;; a different dog from the card above, deliberately: the reader's sandbox holds
    ;; every example at once, so killing that one would turn the card above into a
    ;; verdict the example above does not expect
    :premises '[(dog MaxEx) (dead MaxEx)]
    :goal '(not (alive MaxEx)) :expect :yes}

   {:id "exception-by-class" :group "Defaults and exceptions"
    :title "An exception that names a whole class"
    :shows "Animals breathe air by default, except fish. The exception names a class
            rather than one awkward species, and matching fans an antecedent out over
            the subtype closure — so it reaches every kind of fish the ontology will
            ever hold, with no upkeep."
    :rests-on [['(exceptWhen (fish ?x)
                             (set/defaultRule (implies (and (animal ?x)) (breathes_air ?x))))
                'CxBiology]]
    :premises '[(fish NemoEx)]
    :goal '(breathes_air NemoEx) :expect :no}

   {:id "cold-blooded" :group "Defaults and exceptions"
    :title "A property read off the class"
    :shows "Nothing is stored about Shelly's blood. Warm-bloodedness follows from the
            vertebrate class, the five classes are pairwise disjoint, so exactly one of
            the five rules fires and the KB cannot hold both halves."
    :rests-on [['(implies (and (reptile ?x)) (not (warm_blooded ?x))) 'CxBiology]]
    :premises '[(tortoise ShellyEx)]
    :goal '(not (warm_blooded ShellyEx)) :expect :yes}

   ;; ---- joins ---------------------------------------------------------
   {:id "grandparent" :group "Rules that join"
    :title "Two facts meeting at a variable"
    :shows "Neither parentOf fact says anything about grandparents. The rule joins them
            on the shared middle variable, and the planner orders the antecedents by
            estimated fan-out before running them."
    :rests-on [['(implies (and (parentOf ?x ?y) (parentOf ?y ?z)) (grandparentOf ?x ?z))
                'CxKinship]]
    :premises '[(human AdaEx) (human BenEx) (human CalEx)
                (parentOf AdaEx BenEx) (parentOf BenEx CalEx)]
    :goal '(grandparentOf AdaEx CalEx) :expect :yes}

   {:id "part-location" :group "Rules that join"
    :title "A part is wherever its whole is"
    :shows "Location was stated of the car and parthood of the wheel; the conclusion is
            about neither on its own. Retract either premise and it goes — the
            justification names both, so the sweep is dependency-directed."
    :rests-on [['(implies (and (tangiblePartOf ?part ?whole) (locatedIn ?whole ?place))
                          (locatedIn ?part ?place))
                'CxMereology]]
    :premises '[(vehicle CarEx) (made WheelEx) (building GarageEx)
                (tangiblePartOf WheelEx CarEx) (locatedIn CarEx GarageEx)]
    :goal '(locatedIn WheelEx GarageEx) :expect :yes}

   {:id "owns-parts" :group "Rules that join"
    :title "Owning a whole is owning its parts"
    :shows "The same join shape on a social relation rather than a spatial one. One
            rule, and every part of everything anyone owns follows."
    :rests-on [['(implies (and (owns ?p ?whole) (tangiblePartOf ?part ?whole)) (owns ?p ?part))
                'CxMereology]]
    :premises '[(person AdaEx) (vehicle CarEx) (made WheelEx)
                (owns AdaEx CarEx) (tangiblePartOf WheelEx CarEx)]
    :goal '(owns AdaEx WheelEx) :expect :yes}

   {:id "symmetry-then-genl" :group "Rules that join"
    :title "A symmetric relation under an asymmetric one"
    :shows "friendOf is symmetric and a spec of knows, so one stored friendship answers
            acquaintance in both directions: the converse friendship holds by symmetry,
            and the genl carries it up to knows. knows is deliberately not symmetric:
            declaring it so would have the KB assert the converse of every acquaintance
            it ever learned."
    :rests-on [['(symmetric friendOf) 'CxUniverse]
               ['(genl friendOf knows) 'CxSocial]]
    :premises '[(person AdaEx) (person BenEx) (friendOf AdaEx BenEx)]
    :goal '(knows BenEx AdaEx) :expect :yes}

   {:id "evaluable-older" :group "Rules that join"
    :title "A rule that computes rather than looks up"
    :shows "olderThan is a backward rule whose third antecedent is evaluable: lessThan
            is computed from ground numbers, never stored and never forward-chained.
            The planner places it after the two antecedents that bind its arguments."
    :rests-on [['(set/backwardRule
                  (implies (and (birthYearOf ?x ?bx) (birthYearOf ?y ?by) (lessThan ?bx ?by))
                           (olderThan ?x ?y)))
                'CxKinship]]
    :premises '[(human AdaEx) (human BenEx)
                (birthYearOf AdaEx 1970) (birthYearOf BenEx 1980)]
    :goal '(olderThan AdaEx BenEx) :expect :yes}

   ;; ---- what the KB will not accept -----------------------------------
   {:id "cycle-refusal" :group "What it refuses"
    :title "A genl edge that would close a cycle"
    :shows "Every dog is a mammal, so an edge saying every mammal is a dog would make the
            two types one, which the type hierarchy does not hold. The edge is malformed
            as written, so it is refused. A membership that breaks a disjointness is
            stored instead, and the clash is decided and reported."
    :rests-on [['(genl dog mammal) 'CxUniverse]]
    :kind :refusal
    :refuse '(genl mammal dog)}

   {:id "argisa-inert" :group "What it refuses"
    :title "A value the predicate's argument constraint cannot type"
    :shows "eats wants food in its second position. A value is typed by its kind, which
            the value itself states: 42 is an integer, and an integer is not food. The
            sentence is stored and held inert: it is not believed, and violations reports
            it as :inert-argument. try-assert refuses it instead. A name in that position
            is not convicted: the constraint adds the type it names, so
            (eats RexEx GarageEx) is believed and derives (food GarageEx)."
    :rests-on [['(arg eats 2 food) 'CxUniverse]]
    :premises '[(dog RexEx) (eats RexEx 42)]
    :goal '(eats RexEx 42) :expect :no}

   {:id "not-ground-refusal" :group "What it refuses"
    :title "A universal written as a fact"
    :shows "(mortal ?x) looks like a claim that everything is mortal. Stored as a
            premise it would unify with any goal at all — a universal nobody licensed —
            so facts must be ground and universals are written as rules, where
            range-restriction governs the variables."
    :rests-on [['(set/defaultRule (implies (and (organism ?x)) (mortal ?x)))
                'CxBiology]]
    :kind :refusal
    :refuse '(mortal ?x)}])

(def groups
  "The example groups, in page order."
  (distinct (map :group examples)))

(defn by-id [id] (first (filter #(= id (:id %)) examples)))

;; ---- running one --------------------------------------------------------

(defn available?
  "Is every sentex this example rests on actually stored?  One `handle-of` per
  dependency — indexed, and find-*without*-create, so asking adds no work and writes
  nothing.  A KB that does not hold them cannot be asked the example's question."
  [kb {:keys [rests-on]}]
  (every? (fn [[sentence context]] (v/handle-of kb sentence context)) rests-on))

(defn established?
  "Are this example's premises already written into `context`?  One `handle-of` per
  premise, so a page asking of every example pays a handful of indexed lookups and
  writes nothing.  An example with no premises is never established — it needs nothing."
  [kb {:keys [premises]} context]
  (boolean (and context (seq premises)
                (every? #(v/handle-of kb % context) premises))))

(defn dependencies
  "The `[sentence context handle]` triples the example rests on, so a page can link
  each to the record it names and show which are missing."
  [kb {:keys [rests-on]}]
  (for [[sentence context] rests-on]
    [sentence context (v/handle-of kb sentence context)]))

(defn- goal-verdict
  "Ask the goal, and say by what machinery.  `escalate` climbs the lookup-to-query
  stack and stops at the first level that answers, so the level *is* the mechanism:
  level 3 means context inheritance reached it, 5 means a closure, 7 means the rule
  chainers had to run.  A goal nothing answers comes back with a nil level, which reports
  that no level answered and is not an error.  One `opts`' `:max-ms` stopped before
  anything answered is `:timeout? true` and no verdict on the example either way."
  [kb {:keys [goal expect]} context opts]
  (let [{:keys [level name results status]} (v/escalate kb goal context nil opts)
        answered? (some? level)
        ;; the handle off the level that answered, not a fresh `handle-of` in the asking
        ;; context: an answer inherited from a supercontext, or one the closures derived
        ;; and never materialized, has no record *there* — the first carries a handle
        ;; from where it is really stored and the second carries none
        handle    (when answered? (:handle (first results)))]
    {:answered? answered?
     :level level :level-name name
     :handle handle
     :why (when handle (v/why kb handle))
     :timeout? (= :timeout status)
     :as-intended? (when-not (= :timeout status) (= answered? (= :yes expect)))}))

(defn- refusal-verdict
  "What `check` says about the sentence this example expects to be refused.  A read —
  it answers what `assert` would do and stores nothing — so the example can show a
  refusal without the KB ever having held the thing refused."
  [kb {:keys [refuse]} context]
  (let [problems (v/check kb refuse context)]
    {:refused? (boolean (seq problems))
     :problems problems
     :as-intended? (boolean (seq problems))}))

(defn run
  "Run one example against `kb` and answer what it did.  `context` is where the
  question is asked: the reader's sandbox for an example with premises, and any context
  seeing the whole ontology for one without.

  Writes nothing.  Establishing an example's premises is `establish!`, which the page
  does on an explicit click — so rendering the gallery is a read however many examples
  it holds.

  `opts` takes `:max-ms`, the deadline on a goal's climb (`v/escalate`); a refusal is one
  `check` and runs to its end."
  ([kb example context] (run kb example context nil))
  ([kb {:keys [kind] :as example} context opts]
   (let [avail? (available? kb example)]
     (merge {:id (:id example) :available? avail?}
            (when avail?
              (if (= :refusal kind)
                (refusal-verdict kb example context)
                (goal-verdict kb example context opts)))))))

(defn establish!
  "Write an example's premises into `context` — one `edit`, so the whole batch settles
  once.  Idempotent: a premise already stored is found rather than duplicated, so
  re-running an example is not re-asserting it.

  Returns the handles the batch added."
  [kb {:keys [premises]} context]
  (when (seq premises)
    (:added (v/edit! kb {:add (mapv (fn [s] [s context]) premises)}))))
