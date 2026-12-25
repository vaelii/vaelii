# oe-review lens: Redundancy

- **Covers:** the redundancy lens: one representation per thing, each fact stated once, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the metatypes and `genl` from [taxonomy.md](../taxonomy.md).

- **Scope:** one representation per thing, each fact stated once, and a search before every new term.
- **Principles:** 7: P06, P08, P09, P16, P17, P55, B06.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P06: look before you mint

Source: [`docs/oe-principles.md` § look before you mint](../oe-principles.md#look-before-you-mint).

> *Search everywhere before minting a term*
>
> **genlPrinciple:** DRY
>
> Before declaring a term new, search every place a definition can live. Those places are the starter KB, every overlay and knowledge directory, setup and migration code, test fixtures (they show intent), all branches, the live KB, and the discussion history where vocabulary gets proposed. A term "not found" in one place is often defined in another.

### P08: factor out commonalities

Source: [`docs/oe-principles.md` § factor out commonalities](../oe-principles.md#factor-out-commonalities).

> *Name recurring meta-type combinations once*
>
> **genlPrinciple:** DRY · **specPrinciple:** reify a repeated join
>
> Facts can keep stating `(A P)` plus `(B P)` for the same P, where neither A nor B is a genl of the other. Then mint the intersection of A and B and use the intersection. Stating a combination once beats repeating two facts everywhere.
>
> **Check first:** if one type is a genl of the other, stating both is a case of **strongest form**: drop the weaker fact. Example: `core.txt` derives `(genl instance_relation_predicate binary_predicate)` from `(separatedByType binary_predicate relation_kind)`, so `(binary_predicate P)` next to `(instance_relation_predicate P)` is redundant, not a reason to mint an intersection.

### P09: reify a repeated join

Source: [`docs/oe-principles.md` § reify a repeated join](../oe-principles.md#reify-a-repeated-join); rule R17 ([README.md](README.md#rules)).

> *Reify a query of several literals that gets asked often*
>
> **genlPrinciple:** factor out commonalities
>
> A query of several literals that gets asked repeatedly is a candidate for reification as a predicate of its own, with a defining rule. Whether the defining rule runs forward or backward is a separate decision.
>
> Repeated antecedent predicates are a review trigger, not a reason to reject a rule. A rule whose antecedent uses one predicate three times, or uses several predicates twice each, often joins a positive concept the KB has not named. Derive that concept with a defining rule of its own, and use the concept once in the rule. One predicate used twice is common, as in a transitivity rule, and is no trigger on its own.
>
> **Audit:** for every new or changed rule, count each predicate's uses in the antecedent, counted as **large rules are a smell** counts literals. For a predicate used three times, or for two or more predicates used twice each, name the positive concept the uses join and derive it, or state why the rule needs each use.
>
> A join repeated across rules is the same smell as one repeated inside a rule. A rule whose antecedent restates another rule's antecedent, or the body of a definition, copies a decision the KB already makes in one place. When the decision changes, every copy has to change with it. A copy nobody finds still gives an answer the KB no longer gives anywhere else. The fix names the concept the copied literals join and derives it once, or reads the existing rule that owns the decision. Where the engine cannot read that rule from the copy's position, the gap is an engine limitation to file as an issue. A forward join over a predicate concluded only backward is one such position. Keeping the copy is a workaround that weakens the ontology, so it needs an explicit decision (see **ontology over quirk**). A kept copy carries a comment naming the rule it restates and the issue that tracks the gap.
>
> **Audit (across rules):** for every new or changed rule whose antecedent restates another rule's antecedent or a definition's body, name the existing rule that owns the decision, or a case where the two should answer differently. Ask: "If we changed how this decision takes effect, how many rules would we have to edit?" More than one means the decision was copied. For every new domain-specific term, ask: "If I created a sibling of this term for another domain, how much would I have to duplicate?" Anything more than the sibling's own kind term and its own defining facts and rules needs a stated reason.
>
> **Example:** a rule concluded that a noticed defect had a cause on record at the time it was noticed. Its antecedent restated, literal for literal, the inertia test that concludes `holdsAt`: an initiating event before the noticing, and no terminating event that the KB does not place at or before that event or at or after the noticing. A change to how a terminating event takes effect would then need edits to both rules. The decision belongs to the inertia rules alone.

Rule R17:

> rules with repeated antecedent literal predicates are an OE smell, especially if there is a triple or multiple pairs.

### P16: DRY

Source: [`docs/oe-principles.md` § DRY](../oe-principles.md#dry).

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
> DRY loses to **no silent side effects** for `arg` and the declarations like `arg`: a constraint that should hold after an edit to the facts it follows from is stated directly, though the KB derives it.

### P17: state it once

Source: [`docs/oe-principles.md` § state it once](../oe-principles.md#state-it-once).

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
> The same holds for comments. A comment doesn't restate a definitional assertion the KB already makes: no "the complement of X", "with Y it partitions Z" or bare member list when a `partition`, `intersection` or `genl` says it. The comment says what membership means, and leaves the examples to the term's example lines (`positiveExample`, `negativeExample`, `borderlineExample` or their `…ExampleComment` siblings) and the structure to the assertions.
>
> State it once loses to **no silent side effects** when the two conflict. Arg constraints are stated on every predicate of arity 2 and up, even where the predicate's `genl` edges derive them.
>
> **Audit:** for every new `genl`, `disjoint` or arg constraint, ask whether the rest of the KB already entails it. If so, drop it, mark which exception applies, or, for an arg constraint, keep it under **no silent side effects**. For every comment, delete any clause that a definitional assertion already states.

### P55: large rules are a smell

Source: [`docs/oe-principles.md` § large rules are a smell](../oe-principles.md#large-rules-are-a-smell); rules R15 and R16 ([README.md](README.md#rules)).

> *A rule with many antecedent literals or many terms is a review trigger*
>
> A rule whose antecedent has many literals, or whose text has many terms, often states several concepts at once that the KB has not named. The KB joins each unnamed concept again in every rule that needs it, and no query or fact can name the concept. A large rule is a review trigger, not a reason to reject the rule. Some true conditions need many literals, and a rule whose reviewer finds every literal needed stays as written.
>
> A count of a rule's antecedent literals includes the literals inside `and`, `thereExists` and `unknown`. A count of a rule's terms covers the whole rule, consequent included, and includes the terms inside `and`, `thereExists` and `unknown` too. The oe-review lens that holds this principle sets the threshold for each count.
>
> The fix names the concepts the literals join, and derives each concept with a defining rule of its own (see **reify a repeated join**). The large rule then uses each derived concept as one literal.
>
> **Audit:** for every new or changed rule, count its antecedent literals and its terms. For a rule over either threshold, name the concepts its literals join and derive each one, or state why the rule needs every literal.

Rule R15:

> rules with more than N antecedent literals are an OE smell.

Rule R16:

> rules containing more than M terms are an OE smell.

Thresholds: this lens holds N, the antecedent-literal threshold, and M, the term threshold. N is 5 and M is 20.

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
9. For each new or changed rule, count each predicate's uses in the antecedent, with the literals inside `and`, `thereExists` and `unknown` counted. A predicate used three times, or two or more predicates used twice each, is a review trigger. Name the positive concept the uses join and the defining rule that derives it, or record the reason the rule needs each use (P09).
10. For each new or changed rule, count its antecedent literals and its terms, with the literals and terms inside `and`, `thereExists` and `unknown` counted. A rule over N antecedent literals or M terms is a review trigger. Name the concepts its literals join and the defining rules that derive them, or record the reason the rule needs every literal. A rule with more than 5 antecedent literals or more than 20 terms is over the threshold (P55).
11. For each new or changed rule, search the KB and the diff for another rule or definition whose antecedent the rule restates. A restatement has the same literals up to variable names, literals that decide the same thing in other words, or a known rule's body inlined. Name the rule that owns the decision, or a case where the two should answer differently. Ask how many rules would need editing if that decision changed. More than one is a finding (P09, across rules). A copy kept by an explicit decision passes when it carries a comment naming the rule it restates and the issue that tracks the engine gap.
12. For each new domain-specific term whose rules or facts the diff adds, ask what a sibling term for another domain would have to duplicate. A sibling that would need more than its own kind term and its own defining facts and rules is a finding unless the diff states the reason for the duplication (P09, across rules).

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

`core.txt` derives `(genl instance_relation_predicate binary_predicate)`, so the first line is entailed by the second.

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

The wrapper states strength, not a different membership, so the `(genl instance_relation_predicate binary_predicate)` that `core.txt` derives still entails the first line.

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

Pass: a comment that says what membership in `empty` means, and leaves the example to an example line and the partition to the assertion.


### RD3: repeated antecedent predicates

Flag:

```clojure
(implies (and (memberOf ?a ?team) (memberOf ?b ?team)
              (locatedIn ?a ?city) (locatedIn ?b ?city)
              (different ?a ?b))
         (colocatedTeammate ?a ?b))
```

`memberOf` and `locatedIn` each appear twice, so the antecedent holds two pairs. Each pair joins a positive concept the KB has not named: two members of one team, and two things in one city.

Pass:

```clojure
(implies (and (memberOf ?a ?team) (memberOf ?b ?team) (different ?a ?b))
         (teammateOf ?a ?b))
(implies (and (locatedIn ?a ?city) (locatedIn ?b ?city))
         (sameCityAs ?a ?b))
(implies (and (teammateOf ?a ?b) (sameCityAs ?a ?b))
         (colocatedTeammate ?a ?b))
```

Each defining rule holds one pair, and the last rule uses each derived concept once.

### RD4: a large rule

Flag:

```clojure
(implies (and (service ?s) (hostedOn ?s ?h) (server ?h) (locatedIn ?h ?dc)
              (dataCenter ?dc) (locatedIn ?dc ?region)
              (thereExists ?z (and (floodZone ?z) (spatiallyWithin ?region ?z))))
         (atFloodRisk ?s))
```

The antecedent counts 8 literals, two of them inside `thereExists`. With N at 5, the rule is a review trigger. Its literals join two concepts the KB has not named: the data center a service runs in, and a region inside a flood zone.

Pass:

```clojure
(implies (and (hostedOn ?s ?h) (locatedIn ?h ?dc)) (hostedIn ?s ?dc))
(implies (and (floodZone ?z) (spatiallyWithin ?region ?z)) (inFloodZone ?region))
(implies (and (hostedIn ?s ?dc) (locatedIn ?dc ?region) (inFloodZone ?region))
         (atFloodRisk ?s))
```

Each rule states one concept. The type literals come out where the arguments' constraints already conclude the types.

### RD5: a rule that restates another rule's antecedent

Flag:

```clojure
(implies (and (spottedIn ?sighting ?pond)
              (happens ?sighting ?seen)
              (stockingOf ?pond ?stocked)
              (happens ?release ?releasedAt)
              (initiates ?release ?stocked ?releasedAt)
              (instantBefore ?releasedAt ?seen)
              (unknown (thereExists (?drain ?drainedAt)
                         (and (happens ?drain ?drainedAt)
                              (terminates ?drain ?stocked ?drainedAt)
                              (unknown (equals ?drainedAt ?releasedAt))
                              (unknown (instantBefore ?drainedAt ?releasedAt))
                              (unknown (instantNotAfter ?drainedAt ?releasedAt))
                              (unknown (equals ?drainedAt ?seen))
                              (unknown (instantBefore ?seen ?drainedAt))
                              (unknown (instantNotBefore ?drainedAt ?seen))))))
         (sighting_in_stocked_pond ?sighting))
```

The antecedent from `(happens ?release …)` on restates the inertia test that concludes `holdsAt` (`CxChange.txt`). That test needs an initiating event before the instant. It also needs no terminating event that the KB does not place at or before the initiating event or at or after the instant. A change to how a terminating event takes effect would need edits to this rule and to the inertia rules.

Pass:

```clojure
(implies (and (spottedIn ?sighting ?pond)
              (happens ?sighting ?seen)
              (stockingOf ?pond ?stocked)
              (holdsAt ?stocked ?seen))
         (sighting_in_stocked_pond ?sighting))
```

The rule reads `holdsAt`, so the inertia rules alone decide when a stocking holds. Where the rule must run forward and the engine concludes `holdsAt` only backward, the copy stays only on an explicit decision to keep it. The kept copy carries a comment naming the inertia rules it restates and the issue that tracks the engine limitation.
