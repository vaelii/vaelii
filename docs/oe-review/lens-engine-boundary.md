# oe-review lens: Inference boundary

- **Covers:** the engine-boundary lens: whether the KB states what is true independent of the engine and still works at scale, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know how rules fire from [inference.md](../inference.md).

- **Scope:** whether the KB states what is true independent of the engine, keeps engine limits out of the ontology, and still works at scale.
- **Principles:** 12: P04, P33, P34, P35, P36, P37, P52, P53, P54, R1, B11, A7.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P04: consistent at each commit

Source: [`docs/oe-principles.md` § consistent at each commit](../oe-principles.md#consistent-at-each-commit).

> *Assume the KB is consistent; revise a theory in one atomic commit*
>
> **genlPrinciple:** room for theory revision
>
> Write as if the KB is consistent. A theory revision is a single atomic, transactional commit: every fact, rule and test it changes lands together. Consistency and soundness must hold at each commit, and need not hold partway through one. vaelii does not enforce this. A KB's authors and the tools they use hold to it.
>
> **Audit:** for a PR that revises a theory, check that the KB is consistent at every commit, and that no commit leaves half a revision behind.

### P33: ontology over quirk

Source: [`docs/oe-principles.md` § ontology over quirk](../oe-principles.md#ontology-over-quirk); rule R12 ([README.md](README.md#rules)).

> *Ship the right ontology over an engine quirk*
>
> When the right form (an intersection, a partition, a definitional rule, removing a redundant edge) collides with an engine quirk, test fragility or extra work, ship the right form and fix the engine or the tests. Workarounds that weaken the ontology need an explicit decision. A real engine bug that would corrupt answers is surfaced, not quietly worked around.

Rule R12:

> The optimal ontology wins over an engine quirk. A workaround that weakens the ontology needs the owner's explicit approval.

### P34: truth, not provability

Source: [`docs/oe-principles.md` § truth, not provability](../oe-principles.md#truth-not-provability).

> *Whether a sentence is true doesn't depend on how the engine proves it*
>
> **specPrinciple:** no pragmatic literals, avoid unknown
>
> A KB author states true facts in their natural form, without knowing anything about the inference engine. The truth of a sentence doesn't depend on the order its conjuncts are written in, or on the path the engine takes to prove it ([from-prolog.md](../from-prolog.md#what-your-habits-will-do-here) covers clause order). Where the natural form costs too much or proves less, the gap is an engine limitation to surface and fix, not a reason to change what the KB says (see **ontology over quirk**). Example: a definition stated as two genl edges instead of an intersection proves that each member of the defined type is a member of both parents. It doesn't prove the converse, that a member of both parents is a member of the defined type. The missing converse is lost entailment, and the fix belongs in the engine. Failure to prove a sentence is not evidence of its negation. Example: a rule that concludes "nothing of kind K holds" from an `(unknown …)` over a registry is sound only where the registry is the complete record of K. Such a rule states where its closed world comes from, for example a `closed_extent_predicate` or `closedExtentForArg` grant on the registry's predicate.

### P35: no pragmatic literals

Source: [`docs/oe-principles.md` § no pragmatic literals](../oe-principles.md#no-pragmatic-literals); rule R2 ([README.md](README.md#rules)).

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

Source: [`docs/oe-principles.md` § ignorance-based solutions](../oe-principles.md#ignorance-based-solutions); rule R5 ([README.md](README.md#rules)).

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

Source: [`docs/oe-principles.md` § quoted terms are opaque](../oe-principles.md#quoted-terms-are-opaque); rule R3 ([README.md](README.md#rules)).

> *Inference and canonicalization stay outside a `Quote`*
>
> A quoted term is opaque: no relation property, such as commutativity, applies inside a quotation, and no rule canonicalizes a quoted term's parts. A representation that needs inference or canonicalization over some parts keeps those parts outside the `Quote`, and quotes only what must stay a mention.
>
> **Example:** `(RulePairFn (Quote R1) (Quote R2))` quotes each rule and keeps the pair outside both quotations. `(commutative RulePairFn)` then makes the two orders of the pair one term (core.txt).
>
> **Audit:** for every `Quote` in new vocabulary, list what the KB must conclude about the quoted term's parts. Each part on that list moves outside the quotation.

Rule R3:

> Quoted terms are opaque, so if you want any kind of inference or canonicalization (e.g. commutativity), it needs to be outside of the Quote.

### P52: steps don't prove the goal

Source: [`docs/oe-principles.md` § steps don't prove the goal](../oe-principles.md#steps-dont-prove-the-goal).

> *Don't promote a plan decomposition to a truth condition without warrant*
>
> A rule `(implies (and A B) G)` that states a justified truth about the world may prove G, and an argument for G that uses the rule still argues G. An agent's adopted steps toward G carry no such warrant. Calling the steps subgoals does not make them jointly sufficient for G, so no rule concludes G from the steps being done. A separate status for G, such as "every subgoal done", kept beside the sentence G can disagree with G, and nothing reconciles the two. Where the implication is wanted, state it as a check that flags every step done while G does not hold. The check reports an incomplete decomposition and asserts nothing about G.
>
> **Audit:** for every rule that concludes a goal sentence, name the world fact that makes the rule's antecedent sufficient for the goal. A rule whose only warrant is that its antecedents are an agent's adopted steps becomes a check. For every status kept beside a sentence, ask whether the status can disagree with the sentence, and read the sentence instead where it can.
>
> **Example:** a plan listed the steps an agent adopted toward a goal, and a proposed rule concluded the goal once every listed step was done. Nobody had shown the steps complete, so the rule could assert a goal that does not hold. A check that flags every step done while the goal does not hold reports the incomplete decomposition, and the goal sentence stays the one record of whether the goal holds.

### P53: falsify the antecedent

Source: [`docs/oe-principles.md` § falsify the antecedent](../oe-principles.md#falsify-the-antecedent).

> *Fix a cause by making its condition false, not by retracting a true rule*
>
> A causal rule `(implies C E)` that was true before a fix stays true after it. A fix that removes the cause makes C stop holding: retract the fact C rests on, or bound that fact's time so C holds only until the fix. The KB then keeps the rule, and the rule records why the fix matters. If C recurs, the rule fires again and concludes E. Retracting the rule instead asserts the false claim that C never led to E.
>
> One exception applies. A fix that changes the mechanism makes C no longer lead to E, even if C recurs. The rule is then true until the fix and false from the fix on. Bound the rule's time to the period that ends at the fix rather than deleting the rule, so the KB keeps the rule's history.
>
> **Audit:** for every rule a fix retracts, ask whether the rule was true until the fix. If the rule was true, the fix makes the antecedent false instead, or bounds the rule's time where the mechanism changed. A retracted rule comes with the reason the rule was never true.
>
> **Example:** a rule states that a service with an expired certificate refuses connections. Renewing the certificate makes the expiry fact stop holding, and the rule stays. When the certificate lapses again, the rule concludes the refusals again. A fix that removes the service's certificate check changes the mechanism, so that fix bounds the rule's time to the period that ends at the fix.

### P54: avoid unknown

Source: [`docs/oe-principles.md` § avoid unknown](../oe-principles.md#avoid-unknown); rules R14 and R18 ([README.md](README.md#rules)).

> *State the positive fact where the data is complete, rather than conclude from an `unknown`*
>
> **genlPrinciple:** truth, not provability
>
> A conclusion drawn from `(unknown S)` rests on the absence of S. A justification has no out-list ([naf.md](../naf.md#nothing-is-stored)), so the conclusion's justification names no handle for that absence. When S arrives, the TMS has no support to withdraw, and the conclusion goes only when a re-check re-decides the firing. Every consequence of the conclusion waits on that re-check too. Where the inference path can reach its conclusion without the `unknown`, re-architect the path.
>
> Prefer the positive fact, stated where the data is complete. The observer that read the complete record asserts the positive fact. The fact has a handle, so when new evidence leads the observer to retract the fact, the TMS takes every conclusion resting on the fact OUT. The fact's warrant is bounded by a watermark: the observation covers the record up to the last point the observer read completely. Past the watermark, a missing entry means "not observed yet", not "observed none". So the positive fact claims only what the observation covered.
>
> **Example:** an `unknown` inside an `unknown` fails in opposite directions on missing data. The rule below concludes that every reviewer of a change approved the change.
>
> ```
> (implies (and (change ?c)
>               (unknown (thereExists ?r (and (reviewerOf ?r ?c)
>                                             (unknown (approved ?r ?c))))))
>          (fullyApproved ?c))
> ```
>
> A reviewer assignment not yet recorded makes the inner `thereExists` fail, so the rule concludes `fullyApproved` too early. An approval not yet recorded makes the inner `unknown` hold, so the rule withholds `fullyApproved` from a change every reviewer approved. A `forall` antecedent desugars to the same nested form ([from-prolog.md](../from-prolog.md#negation)). The first fix derives the positive concept the double negation hides, an outstanding review, and negates once: the review record asserts `(reviewPending ?r ?c)` for each requested review not yet approved, and the rule reads `(unknown (thereExists ?r (reviewPending ?r ?c)))`. The better fix states the positive fact where the data is complete. The importer that read the change's complete review record up to its watermark asserts `(fullyApproved ChangeA)`. When the importer reads a reviewer assigned after the watermark, the importer retracts the fact, and the TMS takes every conclusion resting on the fact OUT.
>
> **Audit:** for every rule with an `unknown` antecedent, derive a conclusion from an incomplete registry, then add the missing evidence. The conclusion and every consequence of it must lose support. Where they keep it, restate the inference path with a positive fact. An `unknown` nested inside another `unknown` is a finding unless the PR states why no positive concept replaces the inner one.

Rule R14:

> `unknown` inside an `unknown` is almost always wrong.

Rule R18:

> `unknown` is anathema to TMS. Consider re-architecting the inference path to avoid it.

### R1: When feasible, minimize the KB/engine interface surface.

Source: [README.md](README.md#rules), rule R1.

> When feasible, minimize the KB/engine interface surface.

### B11: genl edges over intersections for placement

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Prefer genl edges to intersections for placement: an intersection's membership rule fires on every term below it (#103 minted 459 nowhere_never memberships).

### A7: argtypes.md: The quoted twin; what a quoted form is; scope

Source: [`docs/argtypes.md` § The quoted twin](../argtypes.md#the-quoted-twin); [`docs/argtypes.md` § What a quoted form is](../argtypes.md#what-a-quoted-form-is); [`docs/argtypes.md` § Scope](../argtypes.md#scope).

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
9. For each rule that concludes a goal sentence, name the world fact that makes the rule's antecedent sufficient for the goal. A rule whose only warrant is that its antecedents are an agent's adopted steps is a finding, and so is a status kept beside a sentence that can disagree with the sentence. The fix is a check that flags an incomplete decomposition (P52).
10. For each rule a fix retracts, ask whether the rule was true until the fix. A true causal rule stays, and the fix makes its antecedent false. Where the fix changed the mechanism, the rule's time is bounded to the period that ends at the fix (P53).
11. For each rule that concludes a negative from an `(unknown …)` over a registry, name the fact that makes the registry the complete record, such as a `closed_extent_predicate` or `closedExtentForArg` grant (P34).
12. For each rule with an `unknown` antecedent, run the test of P54: derive a conclusion from an incomplete registry, then add the missing evidence, and check that the conclusion and its consequences lose support. Ask which observer reads the complete record, and whether that observer could assert the positive fact up to its watermark instead. An `unknown` inside another `unknown`, a `forall` antecedent included, is a finding unless the PR names why no positive concept replaces the inner `unknown` (P54).
13. For each function outside the KB that reads a predicate's facts, ask whether the function is the way to ask what the predicate states, or a survey of the statements that use it. "Is this term in this specification?" and "are these two people married?" are the first kind. A sweep that checks an invariant over every `marriedTo` statement, or a list of the contexts that state a marriage, is the second kind, and passes. For the first kind, trace each lookup and name the contexts whose facts it treats as relevant. Which contexts are relevant is a claim about the predicate, so the claim belongs in the KB and not in the function (P34). Where the function treats every context as relevant, write the claim in the finding as a candidate sentence, `(decontextualized_predicate P)`. Test the candidate with two contexts, one that states a fact of `P` and one that denies it. Where both contexts can be right, the candidate is false, as for `marriedTo`, and the function takes the context to ask from. Where they cannot, the KB states the sentence and the function asks the KB. Where the function treats only some contexts as relevant, check for a test with a fact in an irrelevant context.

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

### EB5: adopted steps read as sufficient for the goal

Flag:

```clojure
(implies (and (planStepFor DraftWritten PaperPublished Ann) (done DraftWritten)
              (planStepFor DraftSubmitted PaperPublished Ann) (done DraftSubmitted))
         (achieved PaperPublished))
```

The two steps are Ann's plan. No world fact makes a written and submitted draft sufficient for publication, so the rule asserts a goal that does not hold when a reviewer rejects the draft.

Pass: no rule concludes `(achieved PaperPublished)` from the steps. A check lists each goal whose adopted steps are all done while the goal sentence does not hold, and reports each such goal as an incomplete decomposition. A rule whose antecedent a world fact makes sufficient also passes, as `(implies (and (paid ?order) (shipped ?order)) (fulfilled ?order))` does where an order's terms state that payment and shipment fulfil the order.

### EB6: a true causal rule retracted to fix its cause

Flag: a fix renews a service's expired certificate and retracts

```clojure
(implies (expiredCertificate ?service) (refusesConnections ?service))
```

The retraction asserts that an expired certificate never made the service refuse connections.

Pass: the fix keeps the rule and retracts `(expiredCertificate ServiceA)`, or states the expiry in a time slice that ends at the renewal. When the certificate lapses again, the rule concludes the refusals again. A fix that removes the service's certificate check changes the mechanism, and that fix states the rule in a time slice that ends at the fix.

### EB7: an `unknown` inside an `unknown`

Flag:

```clojure
(implies (and (change ?c)
              (unknown (thereExists ?r (and (reviewerOf ?r ?c)
                                            (unknown (approved ?r ?c))))))
         (fullyApproved ?c))
```

A reviewer assignment not yet recorded makes the rule conclude `(fullyApproved ChangeA)` too early. An approval not yet recorded makes the rule withhold the conclusion from a change every reviewer approved. When the missing reviewer arrives, the conclusion's justification names no handle for the TMS to withdraw.

Pass: the importer that read the change's complete review record up to its watermark asserts

```clojure
(fullyApproved ChangeA)
```

and retracts the fact when it reads a reviewer assigned after the watermark, so every conclusion resting on the fact goes OUT. A rule that negates once over a derived positive concept also passes:

```clojure
(implies (and (change ?c) (unknown (thereExists ?r (reviewPending ?r ?c))))
         (fullyApproved ?c))
```

where the review record asserts `(reviewPending ?r ?c)` for each requested review not yet approved.

### EB8: a function that decides which contexts count

`kbContext` is made up. `(kbContext ?spec ?cx)` states that the specification `?spec` of a knowledge base has the root context `?cx`. Which root contexts a specification has does not depend on the context that states it, or on the time.

Flag:

```clojure
(defn root-contexts [kb spec]
  (set (for [sx (v/sentexes-with-functor kb 'kbContext {:believed? true})
             :let [[_ s cx] (v/sentence-of sx)]
             :when (= s spec)]
         cx)))
```

The function collects `kbContext` facts from every context. The KB does not say that a `kbContext` fact stated in one context holds in the others, so a query from a context that does not see the fact disagrees with the function.

Pass:

```clojure
(set/monotonic (decontextualized_predicate kbContext))
```

stated in the schema context that declares `kbContext`, with a function that asks the KB:

```clojure
(defn root-contexts [kb spec]
  (set (map #(get % '?cx) (v/query kb (list 'kbContext spec '?cx) 'CxUniverse))))
```

Also flag: a function that answers whether two people are married, and answers yes when any context states the marriage. It is the way to ask about a marriage, so it claims `(decontextualized_predicate marriedTo)`. The claim is false: two people can be married in one story and not in another, and both stories are right ([contexts.md](../contexts.md#what-the-shipped-ontology-declares-it-of)).

Pass: the same function with an argument for the context it asks from.

Pass: a sweep that reads `marriedTo` statements in every context to check an invariant, and a function that returns each marriage with the context that states it. Neither answers whether two people are married.

Also flag: a function that judges whether a term belongs to a specification by its root contexts, where every test states its facts in those contexts.

Pass: the same function with a test that states a fact about the term in a context no root context sees, and asserts that the verdict does not change.
