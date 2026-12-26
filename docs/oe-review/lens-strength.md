# oe-review lens: Strength

- **Covers:** the strength lens: whether each fact, edge, default and rule guard is in its strongest true form, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know `genl` edges and their strengths from [taxonomy.md](../taxonomy.md) and [inference.md](../inference.md).

- **Scope:** whether each fact, edge, default and rule guard is in its strongest true form, and whether a list of options leads with the strongest.
- **Principles:** 18: P02, P03, P07, P21, P22, P23, P40, P41, P50, R13, C1, D10, B12, I1, I2, Y1, Y3, Y4.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

Two directions meet in this lens. An argument constraint names the tightest type that every true filler belongs to. A broader type gives up a check, and a narrower type rejects a true fact. A rule guard names the most general class under which the rule's conclusion stays true. A narrower guard leaves out members the conclusion is true of, so the rule concludes less. Both cases apply strongest form: the constraint rejects every impossible filler and no true one, and the rule's antecedent is the weakest one that keeps the conclusion true.

## Principles

### P02: strongest form

Source: [`docs/oe-principles.md` § strongest form](../oe-principles.md#strongest-form); rule R7 ([README.md](README.md#rules)).

> *State knowledge in its strongest form*
>
> **specPrinciple:** tightest parent, partition over disjoint, classify before you constrain, room for theory revision
>
> If you're about to assert P, but Q is also true and Q implies P, assert Q instead. The weaker fact stays derivable, so nothing is lost, and the stronger one carries more.
>
> This applies to instance facts, argument types and disjointness alike:
> - **Instances:** if a more specific true type exists, use it. If it doesn't exist yet, mint it with its genl and a differentia (a fact its members have that the parent's members lack) rather than settling for the general one. A type whose only content is its name is not stronger, because the engine can conclude nothing more from it: see **no OE calligraphy** and **differentia from near-misses**.
> - **Argument types:** type each argument as tightly as the truth allows. If only one kind of thing can fill a position, the arg should name that kind.
> - **Disjointness:** state it at the highest level that is true. If `(disjoint A B)` holds and A′ ⊂ A, don't also state `(disjoint A′ B)`.
>
> **Audit:** for every line, ask whether a more specific true fact entails it.

Rule R7:

> Strongest form mints a new type only with a differentia asserted in the same change.

### P03: room for theory revision

Source: [`docs/oe-principles.md` § room for theory revision](../oe-principles.md#room-for-theory-revision).

> *Don't weaken a fact for a counterexample nobody has found*
>
> **genlPrinciple:** strongest form · **specPrinciple:** consistent at each commit
>
> There's always room for theory revision. Don't let a hypothetical future counterexample stop you from stating a fact in its strongest, most useful form today. If one turns up, revise the theory then. A fact weakened in advance gives up inference now for a refutation that may never come.
>
> **Example:** `hollow` is time-varying: a hollow box crushed flat is no longer hollow and is still a box. Nobody could name a thing that is essentially hollow, but that rests on a search, not a proof. State `(set/monotonic (time_varying_relation hollow))` anyway, not a default kept weak against an essentially hollow thing someone might name later.
>
> **Audit:** for every fact written weaker than its author believes it, ask whether a real counterexample is known. If none is, state it at full strength.

### P07: tightest parent

Source: [`docs/oe-principles.md` § tightest parent](../oe-principles.md#tightest-parent).

> *Parent types: the tightest true one*
>
> **genlPrinciple:** strongest form · **specPrinciple:** walk down, broad under thing
>
> Choose the closest existing parent, not a broad one that happens to be true. If you settle on a broad parent because nothing closer exists, say so in a comment and mark it provisional.

### P21: walk down

Source: [`docs/oe-principles.md` § walk down](../oe-principles.md#walk-down).

> *Tighten genls by walking down*
>
> **genlPrinciple:** tightest parent
>
> To find a type's most specific genl, start at its current genl and try each direct spec: is every member of the type really a member of that spec, in the real world? If so, tighten, and recurse. Query the direct specs from the KB rather than recalling them.
>
> A type that states no `genl` starts the walk at `thing`. Arity makes a predicate a type ([naming.md](../naming.md)), so a type with no `genl` path to `thing` is still a type.

### P22: broad under thing

Source: [`docs/oe-principles.md` § broad under thing](../oe-principles.md#broad-under-thing).

> *Few direct specs of thing, all broad*
>
> **genlPrinciple:** tightest parent
>
> Very few types should be direct specs of `thing`, and those should be very broad. A narrow type directly under `thing` usually means a missing intermediate genl, and that gap also hides disjointness (see **classify before you constrain**). Tighten it with **walk down**.

### P23: match the siblings

Source: [`docs/oe-principles.md` § match the siblings](../oe-principles.md#match-the-siblings).

> *Keep a type consistent with its siblings*
>
> When ontologizing a type, check its siblings: everything it is `disjoint` with, and its `seeAlso` and `termsRelated` partners. Siblings should be placed at the same level and described in the same terms. An asymmetry between siblings is either a finding or a comment, never an accident.

### P40: default or enumerate

Source: [`docs/oe-principles.md` § default or enumerate](../oe-principles.md#default-or-enumerate).

> *Default + exception vs. enumeration*
>
> When choosing between a default rule with exceptions and an explicit list of every known case, ask about a member that isn't listed:
> - If something new were discovered, would you expect the default rule to apply?
> - If you hypothesized something, would you want the default rule to apply?
> - In a fictional or counterfactual context, would you expect the default rule to apply?
>
> These are considerations, not a required check. The more you'd expect or want the default to reach new, hypothesized and fictional members, the better a default with stated exceptions fits. Where it shouldn't reach them, enumerate the known cases and conclude nothing about new ones.
>
> **Example:** `metal_stuff` is a `solid` by default, and the stated exception is a portion in a phase other than solid, as a portion of liquid mercury is. A newly found, hypothesized or fictional metal should come out solid.

### P41: catbus principle

Source: [`docs/oe-principles.md` § catbus principle](../oe-principles.md#catbus-principle).

> *Monotonic until a real fiction needs the overlap*
>
> **specPrinciple:** default or enumerate
>
> State a separation `:monotonic` in CxUniverse unless an existing fictional work shows a member of both types. One such example is enough: weaken the CxUniverse statement to default strength and restate it `:monotonic` in CxRealWorld, which fiction contexts do not inherit. A hypothetical example is not enough.
>
> **Example:** the Catbus in *My Neighbor Totoro* is both a cat and a bus, so `(disjoint animal vehicle)` is a default in CxUniverse and monotonic in CxRealWorld.
>
> A type `genl` edge follows the same rule: state it `:monotonic` unless an existing member of the subtype is not a member of the supertype. A fictional member weakens the edge in CxUniverse and leaves a `:monotonic` copy in CxRealWorld; a real member weakens it everywhere. A `:default` edge gives each member of the subtype a supertype membership that a denial undercuts ([inference.md](../inference.md#an-edges-reading)).
>
> **Example:** a watch taken apart and rebuilt is tangible and intermittent, so `(genl tangible uninterrupted)` is a default.
>
> **Audit:** for every default-strength separation that has a monotonic copy in CxRealWorld, name the fictional work and the member that justify it. For every default-strength type `genl` edge, name the member that justifies it.

### P50: kinds in arg constraints

Source: [`docs/oe-principles.md` § kinds in arg constraints](../oe-principles.md#kinds-in-arg-constraints).

> *An arg constraint names a kind; a capacity that comes and goes is a time-varying fact*
>
> **genlPrinciple:** no teleology
>
> An arg constraint concludes its type in each context that sees the fact and the constraint ([argtypes.md](../argtypes.md#where-a-mint-is-placed)). A fact of a `time_varying_relation` stated in a time slice holds in that slice and in the slices under it. The arg constraint of a time-varying relation therefore concludes its type only in the slices where the fact holds, and that type may be time-varying. A fact of a `time_invariant_relation` holds at every time its fillers exist. A `time_agnostic_relation` can have an eternal spec, as `parentOf` has genetic `parentOf`, and `genl` concludes the general relation wherever a fact of the spec holds. A fact of an `eternal_predicate` stated in a time slice is copied into the context the slice slices, so every slice of that context sees the fact ([contexts.md](../contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices)). The arg constraint of a relation that is not time-varying therefore names a rigid type, a `time_invariant_relation`. A capacity such as sight, or being able to act right now, can be lost by a thing that goes on existing. Such a capacity is anti-rigid, a `time_varying_relation`. On a relation that is not time-varying, state the capacity as a time-varying fact, with `able` and an activity term or with a sense fact, and type the argument by the kind. So `(arg parentOf 1 alive)` would conclude a dead genetic parent alive in every slice.
>
> **Audit:** for every arg constraint a vocab PR adds or changes, check that the type it names is time-invariant, unless the constrained relation is a `time_varying_relation`. Where a relation that is not time-varying has an argument typed by a time-varying type, name the kind its fillers belong to, type the argument by that kind, and state the capacity as a time-varying fact.
>
> **Examples:** a person in a coma is still an agent. Agency is the kind, and acting right now is a time-varying fact about the person, so an argument that takes an agent names the agent kind. A per-sense type such as `seer` would be anti-rigid, because someone who goes blind goes on existing. The only differentia `seer` has is "can see", and `(able ?x seeing)` already states that (see **abilities factor out** and **differentia from near-misses**).

### R13: A list of modelling options leads with the inferentially strongest option.

Source: [README.md](README.md#rules), rule R13.

> A list of modelling options leads with the inferentially strongest option.

### C1: Each rule guard, type constraint and argument constraint names the most general class under which the sentence stays true.

Source: [README.md](README.md#rules), catch C1.

> Each rule guard, type constraint and argument constraint names the most general class under which the sentence stays true.

### D10: defence: Metal is solid by default, and a portion in another phase is the stated exception

Source: [`docs/oe-defenses.md` § Metal is solid by default, and a portion in another phase is the stated exception](../oe-defenses.md#metal-is-solid-by-default-and-a-portion-in-another-phase-is-the-stated-exception).

> **Alternative:** state that every metal is solid, or leave `metal_stuff`'s state of matter unstated.
>
> **Instead:** in CxNormalPhysicalConditions, the states of matter at room temperature, `metal_stuff` is a `solid` by default, and a portion in a phase other than solid (liquid, gas or plasma) is the stated exception. A portion of mercury is liquid by its own default, so the exception keeps it from being concluded solid.
>
> **Why:** a monotonic "every metal is solid" is false, because mercury is liquid at room temperature. Leaving the state unstated gives up a conclusion that is right for almost every metal anyone will mention. A default states the common case, and the exception keeps every portion in another phase, mercury among them, from contradicting it. The choice between a default and a list of the known solid metals turns on new cases. A newly discovered metal, a hypothesized one, or one in a fictional or counterfactual context should come out solid unless something says otherwise. A list would conclude nothing about any of them, so the default is the right form (**default or enumerate** in the principles).

### B12: strongest form on genls

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Strongest form on genls too: vertebrate classes take vertebrate/invertebrate, not animal; drop disjoints the metatypes derive.

### I1: inference.md: Predicate subsumption in matching; an edge's reading

Source: [`docs/inference.md` § Predicate subsumption in matching](../inference.md#predicate-subsumption-in-matching).

> **Only a `:monotonic` edge contraposes.**

> A `genl` edge carries no `exceptWhen`, so a denial is
> the exception a `:default` edge takes for one term.

### I2: inference.md: A `monotonic` antecedent reads the routes held at `:monotonic`

Source: [`docs/inference.md` § A `monotonic` antecedent reads the routes held at `:monotonic`](../inference.md#a-monotonic-antecedent-reads-the-routes-held-at-monotonic).

> `(monotonic (genl x y))` holds for each pair the `genl` closure joins through edges a
> reader holds at `:monotonic`. A `:default` edge does not contrapose, so a rule that
> concludes from a denial of the upper type reads its edges this way

### Y1: taxonomy.md: genl: the type hierarchy; two uses of genl

Source: [`docs/taxonomy.md` § genl: the type hierarchy](../taxonomy.md#genl-the-type-hierarchy).

> A `genl` between two predicates
> spelled camelCase is forced-monotonic, never a loser and undeniable; a `genl` between
> types stays defeasible

### Y3: taxonomy.md: The closure is not materialized (cycles refused)

Source: [`docs/taxonomy.md` § The closure is not materialized — it is answered on demand](../taxonomy.md#the-closure-is-not-materialized--it-is-answered-on-demand).

> A type cycle claims its types are coextensive, and one
>   stray edge from a general type down to a specific one would make every type between
>   them coextensive.

### Y4: taxonomy.md: Strength of a subsumption path

Source: [`docs/taxonomy.md` § Strength of a subsumption path](../taxonomy.md#strength-of-a-subsumption-path).

> A `genl` edge asserted `{:strength :default}` is defeasible, so a reachability has a
> strength. When a fact reaches an antecedent of a *different* functor (`(fatherOf Tom Bob)`
> satisfying `(parentOf ?x ?y)`), the supporters of the edges the match climbed become
> antecedents of the conclusion's justification, and `strength` caps the conclusion at their
> weakest class. The path the walk names therefore decides how strongly the conclusion holds.

## Questions for the diff

1. For each new fact, look for a more specific true fact that entails it. If one exists, the diff asserts the weaker fact.
2. For each new `genl`, walk down: query the parent's direct specs, and ask whether every member of the new type is a member of each spec. A narrow type directly under `thing` is a finding.
3. For each type minted to state a fact more strongly, find its differentia asserted in the same change.
4. For each guard and each type literal in a rule antecedent, name the most general class under which the conclusion stays true. A guard narrower than that class is a finding.
5. For each argument constraint, name a true filler that the constraint rejects, or a tighter type that every true filler belongs to.
6. For each fact written `:default`, or weaker than its author believes it, name the known counterexample. A default type `genl` edge names the member outside the supertype. A default separation with a `:monotonic` copy in CxRealWorld names the fictional work and its member.
7. For each choice between a default with exceptions and an enumeration, ask the three questions of **default or enumerate** about a member that is not listed.
8. For each new type, compare it with its siblings. Siblings sit at the same level and are described in the same terms, or a comment says why they differ.
9. For each list of modelling options in the change description or comments, check that the first option is the one with the most entailments.
10. For each rule that reads a denial through `genl` edges, check the edges' strength. Only a `:monotonic` edge contraposes.
11. For each argument typed by a syntactic type (`sentence`, `expression`, `symbol`, a string type, or a quoted form), ask whether the relation holds of the expression itself or of what the expression means. `sentence` names a closed formula, a syntactic object; `proposition` names what a sentence expresses. A position that holds what someone states, wants, claims, intends or requires, or what must hold, wants `proposition` or a spec of it, not `sentence`. A relation about the wording itself — quoting it, parsing it, storing a formula — keeps `sentence`. When the relation is about meaning, a syntactic type makes two wordings of one content into two different values, and a fact proved about one wording does not reach the other. Name the content type the argument wants, or raise a `question` to mint one.
12. For each type constraint or `genl` the diff marks provisional or "tightest found", walk down from the named type and name the tighter type that every true filler belongs to, or the type to mint with its differentia. The mark is allowed; the finding is the looser type it marks, not the mark itself.
13. For each argument constraint on a relation that is not a `time_varying_relation`, check that the type it names is time-invariant. A capacity type, such as a type of things that can see or that act right now, is time-varying: a member loses the capacity and goes on existing. Name the kind the fillers belong to, and state the capacity as a time-varying fact (P50). An argument constraint on a `time_varying_relation` may name a time-varying type, because the constraint concludes its type only in the slices where the fact holds (P50).

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the stronger form and what it entails that the diff's form does not. The stronger form is the more specific fact, the tighter parent, the broader guard with a member it newly covers, the missing counterexample, or the option that entails more.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### S1: a rule guard narrower than its conclusion needs

A reverse-bridge rule from `timeOf` to `happens`. `time.txt` concludes `(timeOf T T)` for every time T, so the guard exists to keep times out of the conclusion.

Flag:

```clojure
(set/forwardRule
 (implies (and (timeOf ?e ?t) (time_point ?t) (event ?e))
          (happens ?e ?t)))
```

`event` is the intersection of `uninterrupted` and `happening` (`core.txt`). The conclusion needs only `happening`. Counterexample: with `(happening H1)`, `(timeOf H1 T1)` and `(time_point T1)` stated, and no `uninterrupted` membership for `H1`, the rule concludes nothing about `H1`, although `H1` happens at `T1`.

Pass:

```clojure
(set/forwardRule
 (implies (and (timeOf ?e ?t) (time_point ?t) (happening ?e))
          (happens ?e ?t)))
```

### S2: a parent broader than the tightest true one

Flag:

```clojure
(genl sparrow animal)
```

Every sparrow is a bird, and `bird` exists (`organism.txt`).

Pass:

```clojure
(set/monotonic (genl sparrow bird))
```

### S3: a default with no counterexample

Flag:

```clojure
(genl bird warm_blooded)
```

The edge is unmarked, so it is a default, and nobody names a bird that is not warm-blooded.

Pass:

```clojure
(set/monotonic (genl bird warm_blooded))
```

A default edge passes when its comment names the member that justifies it, as `(genl tangible uninterrupted)` names a watch taken apart and rebuilt.

### S4: an argument typed by a syntactic type where the relation is about meaning

`requires` relates a task to the condition it needs met.

Flag:

```clojure
(arg requires 2 sentence)
```

Two conditions worded differently, `"stock is at least 10"` and `"stock >= 10"`, are two different `sentence` values under this constraint. A fact proved about one wording does not reach the other, although both state the same condition.

Pass:

```clojure
(arg requires 2 proposition)
```

`proposition` names what a sentence expresses, not the sentence itself; both wordings above express one proposition.

### S5: an argument typed by a capacity that comes and goes

`watched` and `looksAt` are made-up relations, and `seer` is a made-up type. `watched` is an `eternal_predicate`, so the type its argument constraint names must be rigid (P50).

Flag:

```clojure
(genl seer person)
(comment seer "A person who can see.")
(set/monotonic (eternal_predicate watched))
(arg watched 1 seer)
```

`seer` is time-varying: a person who goes blind goes on existing. `(arg watched 1 seer)` concludes `seer` of every first argument of `watched`, including a person who watched a film last year and has since gone blind. The only differentia of `seer` is "can see".

Pass:

```clojure
(arg watched 1 person)
(able Ann seeing)
```

The argument takes the kind, and the capacity is a time-varying `able` fact.

Pass, a time-varying type on a time-varying relation:

```clojure
(set/monotonic (time_varying_relation looksAt))
(arg looksAt 1 awake)
```

`looksAt` is a `time_varying_relation`, so a `looksAt` fact stated in a time slice holds in that slice and in the slices under it. `(arg looksAt 1 awake)` concludes `awake` of the looker only in those slices. `awake` is time-varying (`life.txt`), and a thing that looks at something is awake while it looks.
