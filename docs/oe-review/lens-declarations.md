# oe-review lens: Declarations

- **Covers:** the declarations lens: each new term's definitional block, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know argument constraints from [argtypes.md](../argtypes.md) and the naming rules from [naming.md](../naming.md).

- **Scope:** each new term's definitional block: metatype, arity, spelling, argument constraints, corresponding predicates, and the data the KB expects.
- **Principles:** 28: P12, P18, P19, P32, P47, P51, D04, D06, B01, B02, B07, B08, B13, B14, A1, A2, A3, A4, A5, A6, N1, N3, N5, Y2, Y7, Y8, Y10, Y11.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P12: different-type genl

Source: [`docs/oe-principles.md` § different-type genl](../oe-principles.md#different-type-genl).

> *Beware predicate genls between differently typed args*
>
> `(genl P Q)` where P's args are typed more broadly than Q's can silently widen types: every P fact mints memberships Q's arg types require. Prefer a guarded rule:
> ```
> (implies (and (P ?x ?y) (T1 ?x) (T2 ?y)) (Q ?x ?y))
> ```
> T1 and T2 are named separately because Q's two arguments can have different types.
>
> **Example:** `(genl parentOf Q)`, where `parentOf` takes any animal and Q takes persons, makes every dog's parent a `person`. The guarded rule concludes Q only where both arguments are persons.

### P18: no silent side effects

Source: [`docs/oe-principles.md` § no silent side effects](../oe-principles.md#no-silent-side-effects); rule R6 ([README.md](README.md#rules)).

> *Make an edit's consequences explicit*
>
> **overridesPrinciple:** DRY, state it once, classify before you constrain
>
> When a constraint should hold however another part of the KB is later edited, state it directly on the term it constrains, even if the KB derives it today. A derived constraint changes whenever a fact it follows from changes, and the edit that changes it does not mention it. A stated constraint changes only through an edit that names it.
>
> **Scope:** this principle covers `arg` and the declarations like it, which state what a predicate's positions accept. It does not cover `genl` and the declarations like `genl`, `disjoint` among them: a `genl` or `disjoint` the KB derives follows **classify before you constrain** and is dropped.
>
> **Example:** state arg constraints on every predicate of arity 2 and up. A predicate inherits arg constraints through its `genl` edges, so an edit to those edges would change which arguments the predicate accepts. Stated on the predicate, its arg constraints stay the same when its `genl` edges change.
>
> **Limit:** a unary predicate carries no arg constraint, because its `genl` edges conclude its argument's types and an `arg` declaration would duplicate that hierarchy with a second justification for each conclusion: unary predicates give types, other predicates require types ([argtypes.md](../argtypes.md#a-unary-predicate-carries-no-arg-declaration)). A stated arg constraint strictly weaker than one the predicate inherits is redundant either way. While the inherited constraint holds, it entails the weaker one. After an edit removes the inherited constraint, the weaker one does not keep the constraint the predicate had.
>
> **Audit:** for every constraint a vocab PR leaves to derivation, ask whether it should hold after an edit to the facts it follows from. If so, state it. For every edit to a `genl` edge, list the arg constraints it changes on the terms below it.

Rule R6:

> Unary predicates give types. Other predicates require types. Every predicate of arity 2 or more states its argument constraints, even where a genl parent implies them.

### P19: don't skip the predicate

Source: [`docs/oe-principles.md` § don't skip the predicate](../oe-principles.md#dont-skip-the-predicate); [README.md](README.md#principles-with-no-upstream-chapter), P19 builder rule.

> *Don't skip the predicate*
>
> Whenever you define a function, also define the predicates that relate each of its arguments to its result, and write rules in terms of those predicates. Skipping them forces a syntactic commitment (terms must be represented as non-atomic terms), and the representation should be semantic and syntax-agnostic. A waiver is a named decision, not a default.

P19 builder rule:

> **Never skip the predicate:** any function you declare (reifiable or not) ships with its `functionCorrespondingPredicate` and the predicate's own declarations, in the same commit. If the predicate's name or argument order is not given, write CONFLICT rather than invent it.

### P32: no naked terms

Source: [`docs/oe-principles.md` § no naked terms](../oe-principles.md#no-naked-terms).

> *Hypothesized vocabulary comes with its definitional assertions*
>
> Every proposed term, even in a thought experiment, ships as a block: its metatype(s), `genl`, its arg constraints (arity 2 and up), its `disjoint`/`separating`/`orthogonal` relations to siblings, and its `comment`. Where they apply, also relation properties (`transitive`, `functional`, …) and `termsRelated`/`seeAlso`. A term without its definitional block can't be evaluated yet.

### P47: state the expected data first

Source: [`docs/oe-principles.md` § state the expected data first](../oe-principles.md#state-the-expected-data-first).

> *Before adding instance data, state which data the KB expects*
>
> **genlPrinciple:** OE over code over text
>
> After the vocabulary exists, and before instance data goes in, state the metaknowledge of which data the KB wants. The `…Specified` predicates are the place to start. A statement such as `(predAllSpecified runsOn seat)` records that every seat's host is wanted. With that statement in the KB, a one-off sweep becomes a knowledge-acquisition requirement that the `predAllSpecified` audit checks.
>
> **Audit:** for a PR that adds a batch of instance facts, the PR also states which facts of that shape the KB expects, or says why no `…Specified` statement fits.

### P51: one relation, one kind of fact

Source: [`docs/oe-principles.md` § one relation, one kind of fact](../oe-principles.md#one-relation-one-kind-of-fact).

> *A relation's comment and its uses state the same kind of fact*
>
> A relation's comment defines one kind of fact, and every use of the relation states that kind. A relation whose uses need a second kind conflates two relations. A rule or query written for one kind then reads facts of the other kind, and concludes what nobody stated. Split the relation into one relation per kind, each with its own comment and arg constraints, and move each use to the relation whose kind the use states.
>
> **Audit:** for every relation a PR adds or uses, read the relation's comment, then name the kind of fact each use states. A use whose kind differs from the comment's kind is a finding: split the relation, or correct the use.
>
> **Example:** a "subgoal" relation's comment defined a world fact, a condition necessary for a goal to hold. The relation's uses stated a plan fact, a step an agent adopted toward the goal. A necessary condition holds whether or not any agent adopts it, and an adopted step can be unnecessary. The fix splits the relation into a necessary-condition relation and a plan-step relation.

### D04: defence: `transitiveInArg` points the way Cyc's does

Source: [`docs/oe-defenses.md` § `transitiveInArg` points the way Cyc's does](../oe-defenses.md#transitiveinarg-points-the-way-cycs-does).

> **Alternative:** give `transitiveInArg` and `transitiveInArgInverse` the directions opposite to Cyc's `transitiveViaArg` and `transitiveViaArgInverse`.
>
> **Instead:** each name carries the direction of the Cyc predicate it matches, and a test asserts the direction each carries along `genl`.
>
> **Why:** readers arrive from Cyc's documentation. A predicate whose name matches Cyc's and whose direction is opposite gets used backwards, and the result is a KB that derives the wrong memberships with no error. Apart from Cyc, this direction is also the one most readers expect the name to mean.

### D06: defence: An event's doer is causal, and an intentional doer is an agent

Source: [`docs/oe-defenses.md` § An event's doer is causal, and an intentional doer is an agent](../oe-defenses.md#an-events-doer-is-causal-and-an-intentional-doer-is-an-agent).

> **Alternative:** type `doneBy`'s second argument as `agent`, `animal` or `organism`, so that only something that can act brings an event about.
>
> **Instead:** `abstract.txt` declares `causal` on the second argument of `doneBy` and `agent` on the second argument of its spec `performedBy`.
>
> **Why:** a machine, a process or a storm brings events about as well as a person or an animal does. `agent` takes only a doer that acts for ends of its own, which a machine, a process and a storm do not. `agent` on `doneBy` would conclude every machine that does an event an agent under the assertive reading. Bringing a happening about is causing it, so every doer can be a cause, and `causal` covers them all. An acausal thing, such as a number or a time, does nothing. `performedBy` is intentional initiation, which is acting for an end, so its doer is an agent.

### B01: query before asserting; vaelii's own metatypes

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Query the KB before asserting any vocabulary; grep the source only for authoring and provenance. vaelii is not Cyc: `genl` not genls, `arg` not argIsa, no `isa`. Read neighbouring declarations and copy their shape.

Query the KB first. A grep of the source does not stand in for the query.

### B02: a new upper term gets an entry in `predicates.clj`

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> If you ADD a new upper-ontology term, it needs an entry in `src/vaelii/impl/predicates.clj`, or vocabulary-audit fails (check the current shape of that file's entries on develop first).

### B07: an arg-family declaration names thing almost never

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Typing a position `thing` is *almost never* right. It is right where the relation genuinely holds of anything: `sameAs`, `nameString`, `different`, `natFormula`. Otherwise the position names the tightest type, or stays untyped with a row, and its reason, in ontology_test's list of untyped positions. Positions such as the second argument of `runsOn` or `doneBy`, and `onNetwork`, `hostnameOf`, `custodianOf`, `input`, `output` and `shellAccessOf`, are expected to need a tighter type.

### B08: a conviction test asserts the constraint-only reading

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> A test of an `:arg-type` or `:arg-genl` conviction must use the constraint-only reading. For example, call `tu/check-or-conviction` inside `tu/without-entailing`. The default reading derives types. `v/check` alone can miss a conviction that holds a stored fact inert.

### B13: one test fixture per filler kind

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> When a relation's argument admits fillers of more than one kind, write one test fixture per kind. A kind is one the relation's comment names, where the kinds the comment names cover the argument's type. Otherwise a kind is a part of a partition of `thing` that the argument's type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. A kind is not each disjoint pair of types the argument admits. Assert each fixture's own kind, and assert that the KB does not derive the fixture into any other kind the argument admits. A test with fixtures of one kind passes whatever the argument constraint derives of the other kinds, so a constraint that derives the wrong kind goes unseen.

### B14: a widened arg type states what the relation means for each filler kind

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> An arg-constraint change that widens a position's type lists each kind of filler the new type admits, and says in one sentence what the relation means for each kind. A kind is one the relation's comment names, where the kinds the comment names cover the new type. Otherwise a kind is a part of a partition of `thing` that the new type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. A sentence that names nothing specific to its kind, or that would be true of any filler, does not count as a per-kind statement. If the sentences state different kinds of fact (P51), the fix is a role relation or two relations, not a wider type. The rule applies to every widening, because a widening's motive, such as clearing a clash or passing a test, often goes unstated. A derived-type clash on a fixture is a finding about meaning, not a typing nuisance. A wider type that clears the clash can leave one relation stating two kinds of fact.

### A1: argtypes.md: Relation-wide declarations; a unary predicate carries no `arg` declaration

Source: [`docs/argtypes.md` § Relation-wide declarations and the runtime boundary](../argtypes.md#relation-wide-declarations-and-the-runtime-boundary).

> A unary predicate's `genl` edges conclude its argument's types, so a unary predicate
> declares no argument position, and its argument's type is `thing`.
> `(genl instance_relation_predicate binary_predicate)` concludes `(binary_predicate P)` from
> `(instance_relation_predicate P)`. An `(arg instance_relation_predicate 1 binary_predicate)`
> beside that edge would duplicate the `genl` hierarchy and add a second justification for
> each `(binary_predicate P)` the edge concludes. Unary predicates give types; other
> predicates require types. The stable-constraints rule of
> [no silent side effects](../oe-principles.md#no-silent-side-effects) applies to predicates of
> arity 2 and up.

### A2: argtypes.md: The covering constraints: typing an unbounded-arity tail

Source: [`docs/argtypes.md` § The covering constraints: typing an unbounded-arity tail](../argtypes.md#the-covering-constraints-typing-an-unbounded-arity-tail).

> An unbounded-arity relation whose tail
> repeats one role has no largest position to name, and `(args R T)` types the whole
> admitted tail instead: every accepted position of `R` is an instance of `T`.

### A3: argtypes.md: Constraint and entailment readings; typing a position `thing`

Source: [`docs/argtypes.md` § Constraint and entailment readings](../argtypes.md#constraint-and-entailment-readings); [`docs/argtypes.md` § What this is not](../argtypes.md#what-this-is-not).

> **An `arg`-family declaration may type an argument `thing`.** `(arg P n thing)` says that
> position `n` holds a term of any kind and that no narrower type is right for it. It
> rejects nothing under the constraint-only reading, and the entailing one derives nothing
> from it: a membership in `thing`, or a `genl` edge to it, says nothing about the term
> (`arity/mintable-type?`). `kb-quality` lists each such declaration under
> `:typed-thing` with its predicate's stored extent, the facts a narrower type would type
> ([quality.md](../quality.md)). The second slots of the happening-participant predicates `actor`,
> `thingPerceived`, `doneBy`, `input`, `destroyedInput`, `preservedInput` and `output` are
> such positions. Their bounds stay explicit on each predicate even where inherited, so a
> parent's revision cannot silently change a child's declared constraint. A
> `(genlArg P n thing)` declaration says position `n` holds a type, and the constraint-only
> reading convicts an individual there. A position that holds a term taken as written
> declares an expression type with `quotedArg`, as `(quotedArg comment 1 closed_expression)`
> does.

### A4: argtypes.md: An argument constraint derives; inert arguments and rules

Source: [`docs/argtypes.md` § An argument constraint derives; `try-assert` refuses a separated argument](../argtypes.md#an-argument-constraint-derives-try-assert-refuses-a-separated-argument).

> A
> climb over a `:default` edge is an edge reading the declared membership undercuts
> ([inference.md](../inference.md#an-edges-reading)), so neither reading holds a fact whose
> symbol is separated only over one

### A5: argtypes.md: The rules that govern what is drawn

Source: [`docs/argtypes.md` § The rules that govern what is drawn](../argtypes.md#the-rules-that-govern-what-is-drawn).

> Each argument position
> of arity 2 and up in the shipped ontology is declared, except the ones `ontology_test`'s
> `undeclared-positions` names: the two `genl` positions and the example predicates' quoted
> sentence. `core.txt` says why beside `genl`: `thing`
> cannot be a proper subtype of itself, so the constraint the root would fail is the wrong
> constraint rather than a missing one.

### A6: argtypes.md: The conditional form; `argArg`; `interArgEqual`; `interArgs`

Source: [`docs/argtypes.md` § The conditional form](../argtypes.md#the-conditional-form); [`docs/argtypes.md` § A type another argument names: `argArg`](../argtypes.md#a-type-another-argument-names-argarg); [`docs/argtypes.md` § A type conditioned on an argument value: `interArgEqual`](../argtypes.md#a-type-conditioned-on-an-argument-value-interargequal); [`docs/argtypes.md` § Suffix homogeneity: `interArgs` and `interArgAndRest`](../argtypes.md#suffix-homogeneity-interargs-and-interargandrest).

> `(interArg P n T m U)` says that when argument `n` is a `T`, argument `m` must be a
> `U` — the claim `arg` cannot make, since `(arg eats 2 meat)` demands meat of every
> eater where `(interArg eats 1 carnivore 2 meat)` demands it only of carnivores.

### N1: naming.md: Naming invariants: the role table and notes

Source: [`docs/naming.md` § Naming invariants](../naming.md#naming-invariants); [`docs/naming.md` § Notes](../naming.md#notes).

> **Types are unary predicates.** Write `(dog Muffet)`, not `(isa Muffet Dog)`.
>   `thing` is the root of the `genl` hierarchy.

### N3: naming.md: Advice: the sentence that breaks no invariant and still means nothing

Source: [`docs/naming.md` § Advice: the sentence that breaks no invariant and still means nothing](../naming.md#advice-the-sentence-that-breaks-no-invariant-and-still-means-nothing).

> `(isa Muffet Dog)` breaks nothing (`isa` is a well-formed predicate and
> both arguments well-formed individuals), so it stores a two-place relation nothing reads

### N5: naming.md: Temporaries in tests

Source: [`docs/naming.md` § Temporaries in tests](../naming.md#temporaries-in-tests).

> Writing the base with an underscore is how a test says "a type, and only a type".

### Y2: taxonomy.md: Relations and arity policy

Source: [`docs/taxonomy.md` § Relations and arity policy](../taxonomy.md#relations-and-arity-policy).

> `arityMin` states the lower bound of an
> `unbounded_arity` relation, and its argument 1 takes an `unbounded_arity` relation. A
> bounded range of lengths is deliberately unsupported. A relation whose length may be any of
> several bounded values takes optional arguments, and a rule over it is written once per
> length. A relation with optional arguments is split into fixed-arity relations instead,
> one per argument it may take.

### Y7: taxonomy.md: Predicate metadata

Source: [`docs/taxonomy.md` § Predicate metadata](../taxonomy.md#predicate-metadata).

> **`D` and `R` are not arguments of the mark.** `(arg P 1 D)` and `(arg P 2 R)` already
>   state the domain and the range, so the rules read them from there. A predicate declaring
>   no `arg` pair gets the enforced half and no audit.

### Y8: taxonomy.md: The predicate meta-ontology

Source: [`docs/taxonomy.md` § The predicate meta-ontology](../taxonomy.md#the-predicate-meta-ontology).

> **The five arity classes separate each other**, as one
> `(separating fixed_arity unary binary ternary quaternary quinary)` declaration in
> `core.txt`. A second classification of one predicate is stored.

### Y10: taxonomy.md: Two argument constraints; arity; checks against each other and against a rule's variables

Source: [`docs/taxonomy.md` § Two argument constraints](../taxonomy.md#two-argument-constraints).

> `(arg P n T)` asks argument *n* to be an **instance** of T; `(genlArg P n T)` asks
> it to be a **subtype** — `arg` one level up. An `instance_relation_predicate` takes
> the first, a `type_relation_predicate` the second

> **A position the predicate does not have** — `(arg parentOf 5 animal)` where
>   `parentOf` is declared binary. The constraint would never fire, so it reads as
>   enforced while enforcing nothing.

### Y11: taxonomy.md: What is cached; what each constraint does in each arrival order

Source: [`docs/taxonomy.md` § What is cached, what is not, and why](../taxonomy.md#what-is-cached-what-is-not-and-why).

> **A declaration the arity strands is a sweep finding, not a ledger one.** `assert`
> stores `(arg parentOf 3 person)` whatever binds `parentOf`'s length. Once a length is
> bound — declared of the predicate, or inherited through a `genl` edge — the declaration
> constrains a position the predicate does not have, whichever of the two arrived first.

## Questions for the diff

1. For each new term, check the block: metatypes, `genl`, argument constraints for arity 2 and up, separations from its siblings, `comment`, and relation properties where they apply.
2. For each predicate of arity 2 and up, check that every position states its constraint on the predicate itself, even where a `genl` parent implies it. A unary predicate states no `arg`; its `genl` edges give its argument's types.
3. For each new function, check for its corresponding predicate (`functionCorrespondingPredicate` or the binary form) and that predicate's own declarations, in the same commit.
4. Then read every rule in the diff. A rule that builds or matches a function's applications, where the corresponding predicate could carry the rule, is a finding even when the corresponding predicate is declared.
5. For each `(genl P Q)` between predicates, compare argument types. P typed more broadly than Q widens types, and a guarded rule replaces the edge.
6. For each `unbounded_arity_predicate`, check that every position takes one type and that no position is optional. Unbounded arity suits a list of same-type arguments, as `different` and `commutativeInArgs` are; an optional argument gets a fixed-arity predicate of its own (vaelii [`docs/oe-principles.md` § unbounded arity for same-type lists](../oe-principles.md#unbounded-arity-for-same-type-lists), P39).
7. For each batch of instance facts, check for a `…Specified` statement naming the facts the KB expects, or a stated reason why none fits.
8. Check each spelling against its role and arity: snake_case for a type (arity 1), camelCase for a relation (arity 2 and up), `Fn` for a function, `Cx` for a context. vaelii has no `isa`, `genls` or `argIsa`.
9. For each `(arg P n thing)`, flag it and ask for the reason the position holds of anything. It passes when the relation genuinely applies to every kind of thing (as `sameAs`, `nameString`, `different` and `natFormula` do); otherwise name the tightest type the KB's uses support. See B07.
10. Check `arg` against `genlArg` for the predicate's relation kind, and every declared position against the predicate's arity.
11. For each new upper-ontology term in an upstream draft, check its entry in `src/vaelii/impl/predicates.clj`.
12. Before flagging a block for lacking a metatype, check whether that metatype's own `genl` chain admits the term's arity. A metatype under `binary_predicate`, such as `instance_relation_predicate`, applies only to a predicate of arity 2 (P32). The block's omission of that metatype is correct for a predicate of another arity, and is not a finding.
13. For each new relation, read what its comment, and the comments and code that use it, say follows when it holds: what counts as done, blocked, owed, permitted or achieved. Check whether that consequence depends on a participant who is neither an argument of the relation nor fixed by the context the relation is stated in, such as whose plan, whose obligation or whose view it is. Two such participants would then share one fact, and a fact one of them adopted would bind the other (vaelii [`docs/oe-principles.md` § differentia from near-misses](../oe-principles.md#differentia-from-near-misses), P31). The fix names the missing participant as an argument, with its arg constraint (P32), or states the relation in a context per participant.
14. For each relation the diff adds or uses, name the kind of fact the relation's comment defines, then the kind each use states. A use of a second kind is a finding. The fix splits the relation into one relation per kind, each with its own comment and arg constraints (P51).
15. For each arg-constraint change that widens a position's type, whatever its stated reason, list each kind of filler the new type admits. A kind is one the relation's comment names, where the kinds the comment names cover the new type. Otherwise a kind is a part of a partition of `thing` that the new type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. Find the diff's sentence saying what the relation means for each kind. A missing sentence is a finding. A sentence that names nothing specific to its kind, or that would be true of any filler, counts as missing. Sentences that state different kinds of fact are a finding, and the fix is a role relation or one relation per kind, not a wider type (B14, P51). A widening whose stated reason is a clash on a test fixture is a finding about the relation's meaning until each kind has its sentence.
16. For each argument position the diff adds or widens, list the kinds of filler its type admits. A kind is one the relation's comment names, where the kinds the comment names cover the position's type. Otherwise a kind is a part of a partition of `thing` that the position's type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. Where the position admits more than one kind, read the tests that exercise the relation, including tests outside the diff. Check that the tests have one fixture per kind. Each fixture asserts its own kind, and its test checks that the KB does not derive the fixture into any other kind the position admits (B13).

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the missing or wrong declaration, and the declaration that fixes it.

## Regression cases

The lens flags each Flag form and passes each Pass form.
Each Flag and Pass form shows only the sentences under test, and the rest of each term's block is taken as complete.

### DC1: a function with no corresponding predicate

The invariant `(predAllSpecified functionCorrespondingPredicate function)` catches this case, and so must the lens.

Flag:

```clojure
(unary_function GeneticKinFn)
(reifiable_function GeneticKinFn)
(arg GeneticKinFn 1 unqualified_kinship_predicate)
(result GeneticKinFn genetic_kinship_predicate)
```

with no corresponding predicate declared.

Pass: the same block, plus

```clojure
(functionCorrespondingBinaryPredicate GeneticKinFn geneticKinPredicateOf)
```

and `geneticKinPredicateOf`'s own block.

### DC2: a corresponding predicate declared, and rules still built on the function

vaelii#293 at dd18e96b (`resources/kb/upper/kinship.txt`). The invariant above passes this case, so only the lens catches it.

Flag:

```clojure
(functionCorrespondingBinaryPredicate GeneticKinFn geneticKinPredicateOf)

(set/forwardRule
 (implies (unqualified_kinship_predicate ?predicate)
          (genl (GeneticKinFn ?predicate) ?predicate)))
```

The rule concludes about the term `(GeneticKinFn ?predicate)`, so the rule commits to the non-atomic spelling.

Pass:

```clojure
(set/forwardRule
 (implies (geneticKinPredicateOf ?predicate ?genetic)
          (genl ?genetic ?predicate)))

(predAllSpecified geneticKinPredicateOf unqualified_kinship_predicate)
```

The `predAllSpecified` sentence states that the KB expects a genetic reading of every unqualified kinship predicate.

### DC3: an argument declaration on a unary predicate

Flag:

```clojure
(arg warm_blooded 1 animal)
```

Pass:

```clojure
(genl warm_blooded animal)
```

### DC4: a metatype whose genl chain forbids the term's arity

`core.txt` derives `(genl instance_relation_predicate binary_predicate)` from `(separatedByType binary_predicate relation_kind)`, so only an arity-2 predicate can be an `instance_relation_predicate`.

Flag:

```clojure
(ternary_predicate pricedAt)
(instance_relation_predicate pricedAt)
(arg pricedAt 1 item)
(arg pricedAt 2 shop)
(arg pricedAt 3 currency_amount)
```

`pricedAt` is ternary, so `(instance_relation_predicate pricedAt)` contradicts its declared arity.

Pass:

```clojure
(ternary_predicate pricedAt)
(arg pricedAt 1 item)
(arg pricedAt 2 shop)
(arg pricedAt 3 currency_amount)
```

The block carries no `instance_relation_predicate` mark. A ternary predicate cannot carry a metatype that `genl`s to `binary_predicate`, so the block is complete without it.

### DC5: a relation whose consequence rests on a participant it does not name

`stepOf`'s comment says a step not yet done holds up the task "for whoever is doing it," but neither argument names a worker.

Flag:

```clojure
(arg stepOf 1 step)
(arg stepOf 2 task)
(comment stepOf "(stepOf ?step ?task) means that ?step is a step of ?task. A step not yet done holds up the task for whoever is doing it.")
```

Casey and Robin both do `Task1`. `(stepOf Step1 Task1)` is one fact, so Step1 held up for Casey holds Robin up too, even where Robin finished Step1 already.

Pass:

```clojure
(arg stepOf 1 step)
(arg stepOf 2 task)
(arg stepOf 3 person)
(comment stepOf "(stepOf ?step ?task ?worker) means that ?step is a step of ?task that holds up ?task for ?worker until ?worker finishes ?step.")
```

`?worker` names the participant the held-up consequence depends on, so Casey's and Robin's facts about `Task1` no longer collapse into one shared fact.

### DC6: one relation holding a world fact and a plan fact

Flag:

```clojure
(comment subgoalOf "(subgoalOf ?sub ?goal) means that ?sub must hold for ?goal to hold.")
(subgoalOf DraftAccepted PaperPublished)
(subgoalOf PosterPrinted PaperPublished)
```

The comment defines a necessary condition, a world fact. `(subgoalOf PosterPrinted PaperPublished)` states a step one author adopted toward the goal, a plan fact. A paper is published without a poster, so a rule that reads `subgoalOf` as a necessary condition concludes a false requirement.

Pass:

```clojure
(comment necessaryConditionFor "(necessaryConditionFor ?condition ?goal) means that ?goal holds only if ?condition holds.")
(comment planStepFor "(planStepFor ?step ?goal ?agent) means that ?agent adopted ?step as a step toward ?goal.")
(necessaryConditionFor DraftAccepted PaperPublished)
(planStepFor PosterPrinted PaperPublished Ann)
```

Each relation states one kind of fact, and each use states the kind its relation's comment defines.

### DC7: an argument type widened to clear a clash on one fixture

DC7 is a hypothetical diff against a KB that states `(arg agentHasTool 2 software_tool)`. In that KB, `agentHasTool`'s comment names software as the only kind of tool. The kinds that comment names do not cover `causal`, so the kinds of filler `causal` admits are counted by the partition into `tangible` and `intangible`. `machine` is `tangible` and `software_tool` is `intangible` (`abstract.txt`, `CxTra.txt`), and `(partition thing tangible intangible)` holds (`core.txt`). Under `(arg agentHasTool 2 software_tool)`, the fact `(agentHasTool PenguinT Jetpack)` derives `(software_tool Jetpack)`, which clashes with `(machine Jetpack)`.

Flag: the diff replaces `(arg agentHasTool 2 software_tool)` with

```clojure
;; Position 2 takes causal, so the machine fixture in the jetpack test no longer clashes with software_tool.
(arg agentHasTool 2 causal)
```

and the diff's tests assert `(machine Jetpack)` and `(agentHasTool PenguinT Jetpack)`, with no software-tool fixture.

The comment gives the clash as the reason for the wider type. The comment does not say what having a tool means for a tangible filler or for an intangible one. With a machine fixture alone, no test shows whether a software tool and a machine fill position 2 in the same sense.

Pass: the diff replaces `(arg agentHasTool 2 software_tool)` with

```clojure
;; Position 2 admits fillers on both sides of the partition of thing into tangible and intangible.
;; For an intangible filler, such as software, (agentHasTool ?agent ?tool) means that ?agent can invoke ?tool.
;; For a tangible filler, such as a machine, a hammer or a ridden animal, (agentHasTool ?agent ?tool) means that ?agent can wield, wear or ride ?tool.
(arg agentHasTool 2 causal)
```

and the diff's tests have one fixture per kind. The machine fixture asserts `(machine Jetpack)` and `(agentHasTool PenguinT Jetpack)`, and checks that the KB does not conclude `(intangible Jetpack)`. The software-tool fixture asserts `(software_tool FetchTool)` and `(agentHasTool AgentA FetchTool)`, and checks that the KB does not conclude `(tangible FetchTool)`.

Each sentence names a mode of use specific to its kind, so each counts as a per-kind statement. Both sentences state one kind of fact, that ?tool is available to ?agent, so one relation stands (P51).
