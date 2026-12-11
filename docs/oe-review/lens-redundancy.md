# oe-review lens: Redundancy

- **Covers:** the redundancy lens: one representation per thing, each fact stated once, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the metatypes and `genl` from [taxonomy.md](../taxonomy.md).

- **Scope:** one representation per thing, each fact stated once, and a search before every new term.
- **Principles:** 6: P06, P08, P09, P16, P17, B06.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P06: look before you mint

Source: vaelii v0.36.0 `docs/oe-principles.md` L49–52.

> *Search everywhere before minting a term*
>
> **genlPrinciple:** DRY
>
> Before declaring a term new, search every place a definition can live. Those places are the starter KB, every overlay and knowledge directory, setup and migration code, test fixtures (they show intent), all branches, the live KB, and the discussion history where vocabulary gets proposed. A term "not found" in one place is often defined in another.

### P08: factor out commonalities

Source: vaelii v0.36.0 `docs/oe-principles.md` L59–64.

> *Name recurring meta-type combinations once*
>
> **genlPrinciple:** DRY · **specPrinciple:** reify a repeated join
>
> Facts can keep stating `(A P)` plus `(B P)` for the same P, where neither A nor B is a genl of the other. Then mint the intersection of A and B and use the intersection. Stating a combination once beats repeating two facts everywhere.
>
> **Check first:** if one type is a genl of the other, stating both is a case of **strongest form**: drop the weaker fact. Example: `core.txt` has `(genl instance_relation_predicate binary_predicate)`, so `(binary_predicate P)` next to `(instance_relation_predicate P)` is redundant, not a reason to mint an intersection.

### P09: reify a repeated join

Source: vaelii v0.36.0 `docs/oe-principles.md` L66–69.

> *Reify a query of several literals that gets asked often*
>
> **genlPrinciple:** factor out commonalities
>
> A query of several literals that gets asked repeatedly is a candidate for reification as a predicate of its own, with a defining rule. Whether the defining rule runs forward or backward is a separate decision.

### P16: DRY

Source: vaelii v0.36.0 `docs/oe-principles.md` L121–130.

> *One thing, one representation*
>
> **specPrinciple:** factor out commonalities, look before you mint, state it once
>
> If the same thing is represented two ways at the vocabulary level, merge them when feasible: two encodings drift apart, get queried inconsistently, and contradict silently.
>
> Merging is infeasible when the encodings put some dimension (time, modality, provenance) in structurally different places. Example: a Davidsonian event encoding gets time from an assertion about the event, while an n-ary predicate gets it from the context it's asserted in. Then keep both, bridge them with explicit rules, and say why in a comment.
>
> This is about vocabulary. Instance-level duplication can be fine for a good reason, e.g. two sources asserting the same fact, kept separately for provenance.
>
> DRY loses to **no silent side effects** when the two conflict: a constraint that should hold after an edit to the facts it follows from is stated directly, though the KB derives it.

### P17: state it once

Source: vaelii v0.36.0 `docs/oe-principles.md` L132–145.

> *Don't state what the KB already derives*
>
> **genlPrinciple:** DRY
>
> If a fact follows from facts already stated (a genl implied by an intersection or a chain of genls, a disjoint implied by a partition or by two types' placements), don't state it. A stated redundancy is a second source for the same knowledge: when the facts it follows from change, it stays behind and asserts something nobody chose.
>
> Two exceptions, each marked with a comment saying which one applies:
> - **Implementation:** the engine needs the fact stated, for example because it reads the fact directly and doesn't derive it, or because it must hold in a context that can't see the facts it follows from.
> - **Documentation:** stating it makes the KB easier to read or browse, for example the parent edges an intersection implies.
>
> The same holds for comments. A comment doesn't restate a definitional assertion the KB already makes: no "the complement of X", "with Y it partitions Z" or bare member list when a `partition`, `intersection` or `genl` says it. The comment says what membership means, with examples, and leaves the structure to the assertions.
>
> State it once loses to **no silent side effects** when the two conflict. Arg constraints are stated on every predicate of arity 2 and up, even where the predicate's `genl` edges derive them.
>
> **Audit:** for every new `genl`, `disjoint` or arg constraint, ask whether the rest of the KB already entails it. If so, drop it, mark which exception applies, or keep it under **no silent side effects**. For every comment, delete any clause that a definitional assertion already states.

### B06: hand-listed GAF runs get a verdict

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Hand-listed gafs get a verdict on every KB change (a mandatory OE review step; builders run the check before pushing a KB change). A reviewer looks for hand-listed groups of facts the change adds and asks whether one classifier would derive them. A reviewer gives every such group a verdict: derive it (name the genl, metatype, type-level form or rule), drop it (already derived), or keep it listed with the reason stated in a KB comment. Before proposing `(genl C P)`, list the members of C that the edge would newly make members of P. Ask of each such member, and of any future member of C, whether it is P. If one is not, reject C, because deriving from it trades repetition for an overbroad inference. Finding no classifier is not a pass: consider a rule over a relation such as `relationTypeByArity`. The reviewer decides (principles: factor out commonalities, state it once).

## Questions for the diff

1. For each new term, name the places searched: upstream at the tag in use, CxTra, the deployment's own overlay, test fixtures, open branches. A term already defined elsewhere is a finding.
2. For each new encoding, check whether the KB already represents the same thing another way. Two encodings that put time, modality or provenance in structurally different places both stay, with explicit bridge rules and a comment that says why.
3. For each new `genl`, `disjoint` or comment clause, ask whether the rest of the KB already entails it. A redundant line is dropped, or marked with the exception that applies (implementation or documentation).
4. Argument constraints on predicates of arity 2 and up stay under **no silent side effects** (the declarations lens). This lens does not flag them as redundant.
5. For repeated `(A P)` plus `(B P)` pairs, look for the intersection of A and B. If A or B is a `genl` of the other, drop the weaker fact instead.
6. For a query of several literals that the diff asks repeatedly, consider a predicate of its own with a defining rule.
7. Look for hand-listed groups of facts the diff adds, ask whether one classifier would derive each group, and give every group a verdict.
8. For each metatype membership the diff states for a term, whether bare or wrapped in a strength marker such as `set/monotonic` or `set/default`, list every other metatype membership the diff states for that same term. Check whether a `genl` edge runs between the two stated metatypes. A `genl` edge from the narrower metatype to the broader one entails the membership in the broader metatype, so that membership is dropped. A strength marker changes how strongly a membership is held. A strength marker does not change which membership is stated, so wrapping one side of the pair does not excuse it from this check.

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the other representation or the entailing facts, each with file and line, and the line to drop or the exception to mark.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### RD1: a membership a genl edge already concludes

Flag:

```clojure
(binary_predicate worksFor)
(instance_relation_predicate worksFor)
```

`core.txt` states `(genl instance_relation_predicate binary_predicate)`, so the first line is entailed by the second.

Pass:

```clojure
(instance_relation_predicate worksFor)
```

RD1 also flags the wrapped form:

Flag:

```clojure
(set/monotonic (binary_predicate worksFor))
(instance_relation_predicate worksFor)
```

The wrapper states strength, not a different membership, so `core.txt`'s `(genl instance_relation_predicate binary_predicate)` still entails the first line.

Pass:

```clojure
(instance_relation_predicate worksFor)
```

### RD2: a comment that restates a definitional assertion

Flag:

```clojure
(comment empty "The complement of nonempty.")
```

beside `(partition unary_predicate empty nonempty)`.

Pass: a comment that says what membership in `empty` means, with an example, and leaves the partition to the assertion.
