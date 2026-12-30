# oe-review lens: Kinds

- **Covers:** the kinds lens: whether each new type, relation or individual is justified, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the metatypes and `genl` from [taxonomy.md](../taxonomy.md).

- **Scope:** whether each new type, relation or individual is justified, and whether its definition says what a member is.
- **Principles:** 15: P10, P11, P14, P20, P27, P28, P29, P31, P42, R8, D05, D08, D09, D12, D13.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P10: nesting values aren't individuals

Source: [`docs/oe-principles.md` § nesting values aren't individuals](../oe-principles.md#nesting-values-arent-individuals).

> *If values want a hierarchy, they aren't individuals*
>
> Individuals take no genl. When an enumeration of individuals (`ReadAccess`, `WriteAccess`, …) starts wanting "write implies read", it was the wrong representation: make the distinctions predicates (`hasWriteAccess` genl `hasReadAccess`) or collections.
>
> **Example:** with access kinds as individuals (`ShellAccess`, `WriteAccess`, `AdminAccess`), "admin implies write" has nowhere to live. As predicates, or as denotational functions with their corresponding predicates (see **don't skip the predicate**), it is a `genl` edge.

### P11: unions are a smell

Source: [`docs/oe-principles.md` § unions are a smell](../oe-principles.md#unions-are-a-smell); rule R4 ([README.md](README.md#rules)).

> *A union type or a disjunctive argument usually marks a needed refactor*
>
> A type defined as the union of two kinds, or an argument that accepts either of two kinds, often marks a concept split badly between terms. A union type usually separates into two coherent types. A predicate whose argument takes either of two kinds usually overloads two predicates, or wants the common parent of the two kinds.
>
> **Example:** a `claims` whose argument 1 takes an information-or-carrier union overloads two relations. `agentClaims` relates an author to a sentence, and `carries` relates a message to the quoted sentence the message bears.
>
> **Audit:** for every union type, every argument typed by a union and every `or` in a definition, name the split or the common parent that removes the union, or state why neither exists.

Rule R4:

> Unions and disjunctions are an OE smell. They often indicate that something needs to be refactored.

### P14: no natural-language reading

Source: [`docs/oe-principles.md` § no natural-language reading](../oe-principles.md#no-natural-language-reading).

> *A modelling choice never rests on how a natural language reads*
>
> A predicate's name, its argument order, its direction and the split between an attribute and a relation are chosen from what the KB states, never from how the sentence reads in English or any other language. A natural language's syntax and idioms evolved, and they are not a model of the domain. A reading that pulls toward one choice stands in for a distinction the KB does not state yet: an argument role, a correspondence position, a direction of functionality. State that distinction as a fact or a rule, and the choice follows from it.
>
> **Audit:** for each naming, argument-order or modelling choice in a vocab PR, the stated reason cites KB content, not how the result reads.
>
> **Example:** `(startOf ?interval ?instant)` puts the interval first because `(functionCorrespondingBinaryPredicate StartFn startOf)` reads the function's value from the last argument (time.txt), not because "start of" reads that way in English.

### P20: abilities factor out

Source: [`docs/oe-principles.md` § abilities factor out](../oe-principles.md#abilities-factor-out).

> *A predicate named for an ability splits into `able` and an activity*
>
> A proposed predicate whose name starts with "can" or "able" bundles an ability with an activity. State the activity as a term of its own, and state the ability with `able`, `may` or `can`. The activity's `genl` hierarchy then carries over to the ability, because `(transitiveInArg able 2 genl)` holds.
>
> **Example:** `(able ?x flying)` with `(genl flying travelling)` answers `(able ?x travelling)`. A predicate `canFly` supports no such conclusion.
>
> **Audit:** for every new predicate named `can…` or `able…`, rewrite the predicate as `able`, `may` or `can` with an activity term, or state why the split fails.

### P27: does it have rules?

Source: [`docs/oe-principles.md` § does it have rules?](../oe-principles.md#does-it-have-rules).

> *Include X in concept Y? Compare what's true of each side*
>
> **genlPrinciple:** no OE calligraphy
>
> For a boundary question ("are prosthetics body parts?"), list the facts and rules true of X-with-Y and of X-without-Y. A side with nothing of its own, or only exceptions, isn't worth representing. Both sides rich usually means two concepts, often a type plus a role relation. A word naming each side counts for nothing (**no natural-language reading**).

### P28: no teleology

Source: [`docs/oe-principles.md` § no teleology](../oe-principles.md#no-teleology).

> *No teleology in a type's definition*
>
> **specPrinciple:** kinds in arg constraints
>
> A type says what a thing *is*, not what it's for. A type defined by purpose, capacity for a role, or designer intent ("can serve as", "used for", "made to") sweeps in every idle instance. Most pacemakers are nobody's body part; most are old trash.
>
> **Audit:** if a type's comment defines membership by purpose or role, make it a relation (`bodyPartRoleOf ?thing ?body`), put the role's rules on the relation, and type its args by what the fillers are.
>
> **Verb test:** read the verb that defines membership. A process or agency verb (operates, is used, serves, does work) brings purpose in. A stative verb (contains, has as a part, is made of) defines by structure, and the type it defines is rigid.
>
> **Example:** a candidate `device` defined as "operates when powered" admits a brick warming in sunlight and a one-piece whistle. A `tool` defined as "used to perform work" admits a rock used as a hammer. `electronic_device`, "contains an electronic circuit", admits a dead phone and excludes the whistle. `machine`, "has parts that move relative to each other, driven by an energy source", admits a stopped clock.
>
> **Examples:** a type `necessarily_part_of_something` is purpose in disguise. A broad `body_part` meaning "anything that can do the work of a body part" takes in every prosthetic; the kind plus a role relation keeps the two apart.

### P29: beware entity

Source: [`docs/oe-principles.md` § beware entity](../oe-principles.md#beware-entity).

> *Beware "entity" (a discrete, countable object)*
>
> It looks like a natural kind and is far slipperier. Temporal and spatial slices of a thing ("Einstein while at the patent office", "Einstein minus his left pinky toe") behave almost exactly like the thing. Don't make discreteness a type's differentia; pick one that slices and parts inherit (made, grown, alive, has mass), or say explicitly how they're treated.
>
> **Example:** "discrete objects whose form came from being made" excludes a slice of a made thing. `made`'s differentia, being shaped by an agent's action (found with **differentia from near-misses**), holds of a slice as of the whole.

### P31: differentia from near-misses

Source: [`docs/oe-principles.md` § differentia from near-misses](../oe-principles.md#differentia-from-near-misses).

> *Find a type's differentia from its complement*
>
> **genlPrinciple:** no OE calligraphy
>
> List the members, then the near-misses: things under the same parent that aren't members. A property is the differentia only if every member has it and no near-miss does. If none survives, the type has no differentia and isn't worth reifying. The near-miss list is often a list of sibling types waiting to be named.
>
> **Refinement audit:** before accepting a proposed classifier:
> 1. State what membership means under its parent, not just a list of familiar members. Fix the intended reading and context where a word has episodic, habitual or modal uses.
> 2. Give positive controls and close non-members under that parent, with a reason each belongs or does not. Challenge the proposed differentia with cases sharing its arity, argument types or temporal variation; those features need not capture its meaning.
> 3. Separate essential meaning from accidental association. A relation may be asserted, learned or changed in a happening without that relation itself describing a happening. For a proposed happening classifier, contrast an occurrence with a held state, not merely a changing truth value with a fixed one.
> 4. Ask what each classification would let the KB conclude or rule out (**does it have rules?**). Examples test a proposed definition; a finite list does not establish its necessity or sufficiency. Revise the definition when a real counterexample defeats it.
> 5. State the defining facts or rules where possible (**represent the definition**). For two encodings, make their argument/role mapping and context or temporal correspondence explicit; do not substitute an unrelated existential witness or assume a unique occurrence from the same participants.
> 6. Distinguish the semantic criterion from what the current engine can check (**truth, not provability**). Record which expected conclusions are derivable, which exclusions have explicit support, and which cases remain open. Failure to derive membership is not a negative control's proof of non-membership.

### P42: no OE calligraphy

Source: [`docs/oe-principles.md` § no OE calligraphy](../oe-principles.md#no-oe-calligraphy).

> *True and useful, not OE calligraphy*
>
> **specPrinciple:** does it have rules?, differentia from near-misses
>
> The KB exists so an inference engine can conclude useful, true things about the world. When making a modelling choice, weigh what is useful as well as what is true: list what each option lets the engine conclude (new derivations, clash checks, persistence over time) and what it forbids. An option that is true but licenses nothing, or that defines a class almost nothing can belong to, loses to one that is true and does inference work.
>
> **Audit:** What would common sense let someone conclude or rule out about a particular case? Test that consequence, not just the classification that explains it. Hold the other facts fixed so the test turns on the distinction the edit makes.
>
> **Example:** Suppose fictional characters are acausal in CxRealWorld. A test that derives `acausal` for Claudius stops short: it can pass while the KB still lets Claudius poison someone. Can Claudius be the doer of a poisoning? Keep the poisoning and its victim fixed and valid in both contexts. Use the constraint-only reading (`tu/without-entailing`). The default reading derives the argument's type instead of convicting the argument. In CxRealWorld, look for a problem matching `{:type :arg-type :position 2 :expected causal}` in the result of `tu/check-or-conviction` for `(doneBy Poisoning1 Claudius)`. Check two positive controls. In CxRealWorld, replace only Claudius with a real person. In a story context CxHamlet that sees CxWell and not CxRealWorld, keep Claudius as the doer. Assert each control sentence and check with `v/ask?` that the KB believes the sentence.

### R8: A symbol whose name carries most of its meaning is a candidate for a string.

Source: [README.md](README.md#rules), rule R8.

> A symbol whose name carries most of its meaning is a candidate for a string.

### D05: defence: Abilities are event kinds, not an `ability` type

Source: [`docs/oe-defenses.md` § Abilities are event kinds, not an `ability` type](../oe-defenses.md#abilities-are-event-kinds-not-an-ability-type).

> **Alternative:** an `ability` type whose instances are abilities (flying, swimming), related to their holders by `able`.
>
> **Instead:** no `ability` type. The second argument of `able` and `abilityType` is an event kind: flying and travelling are kinds of event.
>
> **Why:** an ability is an ability to take part in a kind of event, and the event vocabulary already carries the structure abilities need. `(genl flying travelling)` makes "can fly implies can travel" fall out of the event hierarchy with no parallel ability hierarchy to keep in step. `(genl travelling event)` is stated once, for the events and the abilities together, and makes travelling `causal`.

### D08: defence: Biology properties have genls

Source: [`docs/oe-defenses.md` § Biology properties have genls](../oe-defenses.md#biology-properties-have-genls).

> **Alternative:** keep `alive`, `dead`, `mortal`, `asleep`, `awake`, `breathes_air` and `warm_blooded` free of genls, on the rule that a property is not a type.
>
> **Instead:** each property takes the genl it is true of: `alive` and `dead` under `biological`, and the other five under `organism` or `animal`.
>
> **Why:** only a living kind of thing can be alive, asleep or warm-blooded. Without a genl, nothing stops `(warm_blooded Rock1)`, and every pair of these properties with the kinds below `organism` reads `:unknown` in the audit. With the genl, a misapplied property is caught as a type clash. `alive` and `dead` go under `biological` rather than `organism`, so a dead leaf is not concluded to be an organism.

### D09: defence: A kind may sit below a property

Source: [`docs/oe-defenses.md` § A kind may sit below a property](../oe-defenses.md#a-kind-may-sit-below-a-property).

> **Alternative:** let a biology property have a genl but no spec, on the rule that a property is said of a kind and so nothing may be placed under it.
>
> **Instead:** a kind may be placed under a property it always has. CxBiology states `(genl bird warm_blooded)` and `(genl mammal warm_blooded)`. Whether a name is spelled as a noun or as an adjective is a style hint, not a rule of the hierarchy.
>
> **Why:** "every bird is warm-blooded" is a genl edge from `bird` to `warm_blooded`, and nothing in it makes `warm_blooded` a kind that birds are a sort of. OntoClean allows a non-sortal above a sortal. It forbids an anti-rigid type above a rigid one: a property a thing can stop having cannot subsume a kind a thing never stops being.

### D12: defence: No `rigid` term for users to learn

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> **Alternative:** a `rigid` type for predicates whose instances hold for as long as they exist, in the sense of the OntoClean literature.
>
> **Instead:** predicates are partitioned by how they behave over time: `time_invariant_relation`, `time_agnostic_relation` and `time_varying_relation`. The classes take the modal reading: a time-invariant predicate holds of its arguments at every time they exist, and a time-varying one fails for some arguments at some time they exist.
>
> **Why:** the partition says the property in terms a reader already has, so nobody has to learn a term of art to use it. The modal reading beats the actual-time one because it licenses inference. Under the actual-time reading, a predicate that has never yet changed for any instance would count as time-invariant, and a single new fact would reclassify it. Under the modal reading, the class is a commitment about the predicate, and inheritance along `genl` can rely on it.

### D13: defence: No `possibly_time_varying_relation`

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> **Alternative:** a class for predicates that may vary, mirroring `possibly_time_invariant_relation`.
>
> **Instead:** no such class.
>
> **Why:** a predicate class is useful only if some property inherits through it. `possibly_time_invariant_relation` carries time-invariance up `genl`, and `time_varying_relation` carries variation down. A "possibly time-varying" predicate carries nothing in either direction: its genls may be invariant and its specs may be invariant. It would be a class nothing reads.

## Questions for the diff

1. For each new type, list three members and three near-misses under the same parent. Name the property every member has and no near-miss has. Check that the diff asserts that property as a fact or a rule.
2. For each new type or relation, list what the engine can conclude or rule out with the term that it cannot conclude without it. A term that licenses no conclusion is a finding.
3. For each new symbol, check whether its name carries most of its meaning. A symbol that no rule, constraint or `genl` reads is a candidate for a string.
4. Read the verb that defines membership in each new type's comment. A process or agency verb (operates, is used, serves, does work) defines by purpose and is a finding.
5. Check whether any type's differentia is discreteness or countability. A temporal or spatial slice of a member fails such a differentia.
6. For each new group of individuals, check whether one member is meant to imply another ("write implies read"). An individual takes no `genl`, so such a group wants predicates or types.
7. For each union type, each argument that accepts either of two kinds and each `or` in a definition, name the split or the common parent that removes the union, or the stated reason neither exists.
8. For each new predicate or type named `can…` or `able…`, rewrite the term as `able`, `may` or `can` with an activity term.
9. For each naming, argument-order or modelling choice, check that the stated reason cites KB content. A reason that cites how the name reads in English is a finding.
10. For each boundary question the diff settles ("is X a Y?"), list the facts and rules true of each side. A side with nothing of its own is not worth representing.
11. For each new relation whose comment defines it by a condition, ask whether the condition is necessary, sufficient, or both. A relation defined only by a necessary condition cannot express alternatives: several conditions, any one of which would satisfy it. A relation defined only by a sufficient condition cannot express joint requirements: several conditions that must all hold together. Name the case the relation cannot express, and check that the comment states that limit and what it costs, or that the KB has a companion relation for the other case (vaelii [`docs/oe-principles.md` § differentia from near-misses](../oe-principles.md#differentia-from-near-misses), P31).

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is one of these:

- a near-miss that has the proposed differentia;
- a member that lacks it;
- the empty list of conclusions the term licenses;
- the purpose verb quoted from the comment;
- the split or common parent that removes a union.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### K1: an ability bundled into a type

Flag:

```clojure
(comment can_fly "(can_fly ?x) means that ?x is able to fly.")
(genl can_fly animal)
```

The type bundles an ability with an activity. `(able ?x flying)` with `(genl flying travelling)` answers `(able ?x travelling)`. `can_fly` supports no such conclusion.

Pass:

```clojure
(able Tweety flying)
```

### K2: individuals that want an implication

Flag:

```clojure
(access_kind ReadAccess)
(access_kind WriteAccess)
(access_kind AdminAccess)
(comment AdminAccess "AdminAccess includes WriteAccess.")
```

"Admin implies write" has nowhere to live among individuals.

Pass:

```clojure
(genl hasAdminAccess hasWriteAccess)
(genl hasWriteAccess hasReadAccess)
```

### K3: a type defined by purpose

Flag:

```clojure
(comment device "A thing that operates when powered.")
```

The definition admits a brick warming in sunlight.

Pass:

```clojure
(comment electronic_device "A thing that contains an electronic circuit.")
```

The definition admits a dead phone and excludes a one-piece whistle.

### K4: a union in an argument

Flag:

```clojure
(arg claims 1 information_or_carrier)
```

Argument 1 accepts a sentence's author or a message that bears the sentence, so `claims` overloads two relations.

Pass: `agentClaims` relates an author to a sentence, and `carries` relates a message to the quoted sentence the message bears. Each argument names one kind.

### K5: a relation defined only by a necessary condition

Flag:

```clojure
(comment prerequisiteOf "(prerequisiteOf ?a ?b) means that ?b cannot hold unless ?a holds.")
```

A certification can follow from a training course or from prior experience, and either one is enough. Under this comment, two `prerequisiteOf` facts make both routes necessary, so the relation cannot say that either route would do, and the comment does not say so.

Pass:

```clojure
(comment prerequisiteOf "(prerequisiteOf ?a ?b) means that ?b cannot hold unless ?a holds. It states a necessary condition only: two prerequisiteOf facts for one ?b make both conditions necessary, so a set of alternatives, any one of which would do, is stated with the companion relation its seeAlso names.")
(seeAlso prerequisiteOf satisfiedByAnyOf)
```

The comment states the limit and names the companion relation for the case `prerequisiteOf` cannot express.
