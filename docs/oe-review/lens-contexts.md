# oe-review lens: Contexts

- **Covers:** the contexts lens: which context each fact, rule and term lives in, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the context topology from [contexts.md](../contexts.md).

- **Scope:** which context each fact, rule and term lives in, and whether a new context is needed.
- **Principles:** 12: P05, R9, R11, B03, X1, X3, X4, X5, X6, X7, X8, X9.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P05: check where both sides are visible

Source: [`docs/oe-principles.md` § check where both sides are visible](../oe-principles.md#check-where-both-sides-are-visible).

> *Check a `…Specified` invariant in the most general contexts that see both assertions*
>
> An invariant such as `predAllSpecified` is checked in each maximal context that can see both the invariant assertion and the assertion being assessed. A narrower context can miss an assertion that the invariant governs.

### R9: Minimize contexts: new vocabulary goes in an existing context unless a stated reason requires a new one.

Source: [README.md](README.md#rules), rule R9.

> Minimize contexts: new vocabulary goes in an existing context unless a stated reason requires a new one.

### R11: A fact meant for upstream goes in CxWell. A fact internal to one deployment goes in that deployment's own context.

Source: [README.md](README.md#rules), rule R11.

> A fact meant for upstream goes in CxWell. A fact internal to one deployment goes in that deployment's own context, such as `CxExampleDeployment`.

### B03: each upper fact in the file of its subject

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> every file under `resources/kb/upper/` loads into CxUniverse, so put each fact in the upper file whose subject it belongs to, beside its neighbours.

### X1: contexts.md: The context topology (CxUniverse, the middle theories, opt-in theories)

Source: [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology).

> CxWell stays free of any
>   temperature, so a context below CxWell serves a story set on Mars as well as one set in a
>   kitchen. A context opts in by placing itself under CxNormalPhysicalConditions, and a
>   context under both CxWell and CxNormalPhysicalConditions reads the everyday theories at
>   room temperature.

> A context
>   opts in by placing itself under CxTra, and a context that does not see CxTra reads
>   none of its relations or kinds.

### X3: contexts.md: The context topology (CxWell, sync, middle contexts); the shipped KB is schema only; adding a context

Source: [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology); [`docs/contexts.md` § The shipped KB is schema only](../contexts.md#the-shipped-kb-is-schema-only); [`docs/contexts.md` § Adding a context](../contexts.md#adding-a-context).

> A premise an author writes into CxUniverse naming only shipped terms is
> retracted at the next sync, and a shipped premise held at another strength is restated at
> the shipped one. The cost of the vocabulary rule is a premise the engine stopped shipping
> together with the last mention of a term in it: the term is no longer the engine's, and
> the premise stays. `assert` does not refuse a premise written into
> CxUniverse. An author's own vocabulary goes in a context of the author's own
> ([Adding a context](../contexts.md#adding-a-context)), which sync does not read.

> **A middle context sees no other middle context, so a term two of them extend belongs
> in CxUniverse.**

> The starter ships **no individuals and no facts** — only types, relation definitions,
> and the theory rules. Contingent data (a cast, worked examples, the Aesop fables)
> belongs **below CxWell** and lives in the tests that need it

> Universal vocabulary goes into CxUniverse itself, which every context sees. Sync locks
> CxUniverse's premises about the engine's own terms to the upper files and leaves a
> sentence about the user's own terms in place. `wff` refuses `(genlCx CxUniverse CxMy)`
> with `:not-well-formed`: CxUniverse is the top of the topology. A theory is seen by CxWell
> (`(genlCx CxWell CxMy)`), so every data context below CxWell reads it, and it sees
> CxUniverse with no edge. An edge does not touch a shipped file, so sync leaves it in
> place.

### X4: contexts.md: Context placement of justifications

Source: [`docs/contexts.md` § Context placement of justifications](../contexts.md#context-placement-of-justifications).

> A universal rule
> firing on specific facts lands its conclusion in the specific context. A rule names no
> target of its own: an `(ist Ctx S)` consequent is refused

### X5: contexts.md: ist: find or create in a context

Source: [`docs/contexts.md` § ist: find or create in a context](../contexts.md#ist-find-or-create-in-a-context).

> **A rule is refused `ist` in every position.** `(ist Ctx S)` as an antecedent, an
> `exceptWhen` query, a NAF body or a consequent is `:not-well-formed`

> The reading a rule wants is that `S` be **visible** in some context, and the two
> mechanisms below state it: `(decontextualized_predicate P)` takes every `(P ...)` into
> CxUniverse, and a `genlCx` edge puts `Ctx` in another context's ancestor set. Under
> either the literal is written plainly. An `ist` into a context that already sees the rule
> and the facts adds nothing, because that context inherits the conclusion from the maximal
> placement above it.

### X6: contexts.md: decontextualized_predicate

Source: [`docs/contexts.md` § decontextualized_predicate: a fact that belongs to the KB, not to one theory](../contexts.md#decontextualized_predicate-a-fact-that-belongs-to-the-kb-not-to-one-theory).

> A declaration in one theory
> therefore publishes a sibling theory's `(P ...)` extent KB-wide, so the mark belongs in a
> schema context, not a contingent one.

> **No domain relation carries either**, and two things hold that line:
>
> - **A domain fact is what a theory is for.** A marriage, an ownership, a location holds
>   in the context that states it, and a story, a jurisdiction or a hypothesis is entitled
>   to state one the rest of the KB does not share. A mark on `marriedTo` makes every
>   fiction's marriage a claim of the whole KB.

> An agent context therefore sees the definitional layer, and
> contingent facts it should not inherit belong in CxWell or below
> ([belief.md](../belief.md#independence-and-inheriting-base)). An explicit
> `(genlCx CxMy CxUniverse)` adds nothing to what `CxMy` sees, and `context-move` reads
> such an edge as showing and hiding nothing.

### X7: contexts.md: eternal_predicate

Source: [`docs/contexts.md` § eternal_predicate: a fact stated in a time slice holds in what it slices](../contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices).

> The context receiving the copy decides whether `P` is eternal.

> A membership or a denial in a context the slice sees and `C`
> does not decides nothing about the copy.

### X8: contexts.md: Context-scoped constraint checks

Source: [`docs/contexts.md` § Context-scoped constraint checks](../contexts.md#context-scoped-constraint-checks).

> `arg` arg checks and disjointness checks are **not global**: when asserting in
> context K they consider only constraints and type memberships *visible from* K
> (its `context-up` closure). So shared vocabulary must live in a context K sees.

### X9: contexts.md: The consumers, and what each of them may reach

Source: [`docs/contexts.md` § The consumers, and what each of them may reach](../contexts.md#the-consumers-and-what-each-of-them-may-reach).

> The arity rules in
>   `kb/upper/core.txt` name no context. An `(arity myRel 2)` stated in any context is
>   stored in CxUniverse (`forced_decontextualized_predicate`), so the rule concludes
>   `(binary_predicate myRel)` there. **Do not name a context in them.**

## Questions for the diff

1. For each new context, name the existing context that could hold its content, and the stated reason it cannot. New vocabulary defaults to an existing context.
2. For each fact, decide whether it is meant for upstream or is internal to one deployment. A fact meant for upstream goes in CxWell. A fact internal to one deployment goes in that deployment's own context.
3. For each term the diff extends (with a `genl`, an `arg` or a separation), check that the extending context sees the term's definition. A term that two sibling theories extend belongs in a context both of them see.
4. For each rule, check that it names no context (no `ist` in any position), and that the facts it joins share a context that sees them both.
5. For each `decontextualized_predicate`, `eternal_predicate` or `forced_decontextualized_predicate` mark, check that the predicate's truth does not depend on the context, that it is no domain relation, and that the mark sits in a schema context.
6. For each `…Specified` invariant, check it in each maximal context that sees both the invariant and the assertion it governs.
7. Check for an explicit `(genlCx CxMy CxUniverse)` edge, which adds nothing, and for author vocabulary written into CxUniverse under shipped terms only, which sync retracts.
8. For an upstream draft, check that each upper fact sits in the upper file of its subject, beside its neighbours.

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the context the sentence is in, the context it belongs in, and a reader context that sees it wrongly or misses it.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### CX1: a deployment-internal fact placed for upstream

Flag:

```clojure
(ist CxWell (runsOn ExampleService ExampleHost))
```

where `ExampleService` and `ExampleHost` are systems of one deployment.

Pass:

```clojure
(ist CxExampleDeployment (runsOn ExampleService ExampleHost))
```

### CX2: a new context with no stated need

Flag: a new context `CxExamplePractice` that holds three predicates of one deployment's own practice, with no stated reason the content cannot live in `CxExampleDeployment`.

Pass: the three predicates in a file that loads into `CxExampleDeployment`.

### CX3: a rule that names a context

Flag:

```clojure
(implies (and (ist CxTra (agentHasTool ?agent ?tool)) (causal ?agent))
         (toolUser ?agent))
```

Pass: the same rule with `(agentHasTool ?agent ?tool)` written plainly, asserted in a context that sees CxTra.
