# oe-review lens: Inference boundary

- **Covers:** the engine-boundary lens: whether the KB states what is true independent of the engine and still works at scale, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know how rules fire from [inference.md](../inference.md).

- **Scope:** whether the KB states what is true independent of the engine, keeps engine limits out of the ontology, and still works at scale.
- **Principles:** 9: P04, P33, P34, P35, P36, P37, R1, B11, A7.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P04: consistent at each commit

Source: vaelii v0.36.0 `docs/oe-principles.md` L38–43.

> *Assume the KB is consistent; revise a theory in one atomic commit*
>
> **genlPrinciple:** room for theory revision
>
> Write as if the KB is consistent. A theory revision is a single atomic, transactional commit: every fact, rule and test it changes lands together. Consistency and soundness must hold at each commit, and need not hold partway through one. vaelii does not enforce this. A KB's authors and the tools they use hold to it.
>
> **Audit:** for a PR that revises a theory, check that the KB is consistent at every commit, and that no commit leaves half a revision behind.

### P33: ontology over quirk

Source: vaelii v0.36.0 `docs/oe-principles.md` L247–249; rule R12 ([README.md](README.md#rules)).

> *Ship the right ontology over an engine quirk*
>
> When the right form (an intersection, a partition, a definitional rule, removing a redundant edge) collides with an engine quirk, test fragility or extra work, ship the right form and fix the engine or the tests. Workarounds that weaken the ontology need an explicit decision. A real engine bug that would corrupt answers is surfaced, not quietly worked around.

Rule R12:

> The optimal ontology wins over an engine quirk. A workaround that weakens the ontology needs the owner's explicit approval.

### P34: truth, not provability

Source: vaelii v0.36.0 `docs/oe-principles.md` L251–254.

> *Whether a sentence is true doesn't depend on how the engine proves it*
>
> **specPrinciple:** no pragmatic literals
>
> A KB author states true facts in their natural form, without knowing anything about the inference engine. The truth of a sentence doesn't depend on the order its conjuncts are written in, or on the path the engine takes to prove it ([from-prolog.md](../from-prolog.md#what-your-habits-will-do-here) covers clause order). Where the natural form costs too much or proves less, the gap is an engine limitation to surface and fix, not a reason to change what the KB says (see **ontology over quirk**). Example: a definition stated as two genl edges instead of an intersection proves that each member of the defined type is a member of both parents. It doesn't prove the converse, that a member of both parents is a member of the defined type. The missing converse is lost entailment, and the fix belongs in the engine. Failure to prove a sentence is not evidence of its negation.

### P35: no pragmatic literals

Source: vaelii v0.36.0 `docs/oe-principles.md` L256–261; rule R2 ([README.md](README.md#rules)).

> *Never add a literal to a rule only to steer the engine*
>
> **genlPrinciple:** truth, not provability
>
> A rule's antecedent states the conditions under which the rule's conclusion is true. A literal added only to suppress a false positive, prune a search or order a proof makes the rule state a condition its author does not believe. vaelii is not Prolog. When a rule fires where the rule should not, find the missing fact, declaration or check, and state that fact, declaration or check instead.
>
> **Audit:** for every literal in a new rule, ask whether the conclusion is false when the literal fails. A literal whose only job is steering the engine comes out, and the fact the literal stood in for goes in.

Rule R2:

> Never sully a rule with a purely pragmatically-motivated literal. This is not Prolog.

### P36: ignorance-based solutions

Source: vaelii v0.36.0 `docs/oe-principles.md` L263–269; rule R5 ([README.md](README.md#rules)).

> *Relevance comes from the query, not from what the KB happens to reify*
>
> An ignorance-based solution works only because the KB reifies exactly the terms one case needs. Test an inference path against hundreds of analogous facts, rules, predicates or contexts. For a quantity, including time, test the path against infinitely many values. A path that then fails, or stops answering in useful time, conflates "is this relevant?" with "is this reified?". Relevance is relative to the query, and a design keeps the two questions apart.
>
> **Example:** a proposed temporal network for a context took only the intervals that the context's own facts mention. One context with a hundred unrelated intervals breaks such a network, so the network has to choose intervals by the query.
>
> **Audit:** for every rule, test or algorithm that reads the facts present, ask whether the result stays correct, and arrives in useful time, after a hundred unrelated facts of the same shape are added.

Rule R5:

> Beware ignorance-based solutions: if there were hundreds of analogous facts/rules/predicates/contexts, or, when dealing with quantities (including time), an infinite number, would this still work?

### P37: quoted terms are opaque

Source: vaelii v0.36.0 `docs/oe-principles.md` L271–277; rule R3 ([README.md](README.md#rules)).

> *Inference and canonicalization stay outside a `Quote`*
>
> A quoted term is opaque: no relation property, such as commutativity, applies inside a quotation, and no rule canonicalizes a quoted term's parts. A representation that needs inference or canonicalization over some parts keeps those parts outside the `Quote`, and quotes only what must stay a mention.
>
> **Example:** `(RulePairFn (Quote R1) (Quote R2))` quotes each rule and keeps the pair outside both quotations. `(commutative RulePairFn)` then makes the two orders of the pair one term (core.txt).
>
> **Audit:** for every `Quote` in new vocabulary, list what the KB must conclude about the quoted term's parts. Each part on that list moves outside the quotation.

Rule R3:

> Quoted terms are opaque, so if you want any kind of inference or canonicalization (e.g. commutativity), it needs to be outside of the Quote.

### R1: When feasible, minimize the KB/engine interface surface.

Source: [README.md](README.md#rules), rule R1.

> When feasible, minimize the KB/engine interface surface.

### B11: genl edges over intersections for placement

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Prefer genl edges to intersections for placement: an intersection's membership rule fires on every term below it (#103 minted 459 nowhere_never memberships).

### A7: argtypes.md: The quoted twin; what a quoted form is

Source: vaelii v0.36.0 `docs/argtypes.md` L1347–1543.

L1429–1433:

> `symbol` is the exception, and is **mention-only**. A symbol does not denote itself, so
> the set of names and the set of things named are not one set — `parentOf` written in a
> sentence denotes a predicate, and `(Quote parentOf)` denotes the symbol.

## Questions for the diff

1. For each literal in a new rule, ask whether the conclusion is false when the literal fails. A literal whose failure leaves the conclusion true steers the engine and is a finding.
2. For each change made to suit the engine (an edge in place of an intersection, a dropped definitional rule, a weakening to make a test pass), find the owner's explicit approval. Without the approval, the right form ships and the engine gap is surfaced as an issue.
3. For each rule, test or algorithm that reads the facts present, ask whether the result stays correct, and arrives in useful time, after a hundred unrelated facts, rules, predicates or contexts of the same shape are added. For a quantity, time included, ask the same of infinitely many values.
4. For each `Quote`, list what the KB must conclude about the quoted parts. Each part on that list moves outside the quotation.
5. For each new point of contact between KB and engine (code keyed on a symbol, a new special predicate, a new hook), check whether existing vocabulary can state it. A new point of contact is a finding unless the PR states why the KB cannot carry it.
6. For each theory revision, check that every commit leaves the KB consistent and that no commit leaves half a revision behind.
7. Check for Prolog habits: clause order used as control, a literal used as a cut, `;` used as if-then-else, an open `unknown`.
8. Find each notion the diff defines only in comment prose, or computes only in code outside the KB. Such code is a helper, bridge, script or test helper that answers a question the KB's own vocabulary names, such as whether something holds, is reached, or is done. For each one, ask whether the KB could state the notion as a rule or a reified predicate, using `set/inertRule` where the engine refuses to run it. A stated engine limitation does not decide where the ontology lives: the KB still states the definition in its natural form, and the limitation is an engine gap to surface and fix.

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is a counterexample (a fact set under which the rule concludes something false, misses something true, or stops answering in useful time), or the principle's own words where no counterexample applies.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### EB1: a literal added to steer the engine

Flag:

```clojure
(implies (and (parentOf ?parent ?child) (person ?child))
         (childOf ?child ?parent))
```

The literal `(person ?child)` keeps a dog fixture away from `childOf`. The conclusion is true of every animal, so the conclusion stays true when the literal fails.

Pass:

```clojure
(inverse parentOf childOf)
```

with `childOf`'s arguments typed `animal`.

### EB2: inference wanted inside a quotation

Flag:

```clojure
(Quote (RulePairFn R1 R2))
```

where the two orders of the pair are meant to be one term.

Pass:

```clojure
(RulePairFn (Quote R1) (Quote R2))
(commutative RulePairFn)
```

### EB3: relevance read off what the KB reifies

Flag: a temporal network for a context built from the intervals that the context's own facts mention. One context with a hundred unrelated intervals breaks the network.

Pass: a network whose intervals are chosen by the query.

### EB4: a notion defined only in code outside the KB

Flag:

```clojure
;; reachable? walks the leadsTo relation; a rule cannot express this because the engine has no recursive join.
(defn reachable? [kb from to]
  (walk-leads-to kb from to))
```

The comment states a reason a rule cannot express `reachable?`, but no rule or reified predicate states what `reachable?` means inside the KB.

Pass:

```clojure
(genl leadsTo reachable)
(transitive reachable)
```

The KB states what `reachable` means, and a query can answer it.
Where the engine cannot run a definition, the definition is still stated, as an inert rule (`set/inertRule`), and the engine gap is filed as an issue.
