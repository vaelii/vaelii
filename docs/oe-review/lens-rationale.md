# oe-review lens: Rationale and text

- **Covers:** the rationale lens: reasons, comments, represented definitions and banked decisions, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know `comment`, `implementationNote`, `seeAlso` and `termsRelated` from [oe-principles.md](../oe-principles.md).

- **Scope:** whether each decision states its reason, each comment states meaning, each definition and each comment's claim is represented, and each declined option is banked.
- **Principles:** 13: P01, P13, P43, P44, P45, P48, P49, P58, P46, P57, B04, B05, N4.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P01: give the rationale

Source: [`docs/oe-principles.md` § give the rationale](../oe-principles.md#give-the-rationale).

> *State the context and reason with every principle and design decision*
>
> Every principle and every design decision states its context and its reason: the problem it solves, the case that prompted it, and what it costs. Someone who later weighs whether to keep, override or remove it needs to know why it is there before taking it down. A rule stated without its reason can be followed but not judged: nobody can tell whether the case it guards against still applies.
>
> **Example:** **room for theory revision** says what weakening a fact in advance costs: "A fact weakened in advance gives up inference now for a refutation that may never come." A reader who finds a real counterexample can weigh that cost against the counterexample.
>
> **Audit:** for every new principle or design decision, check that its text says what problem it solves and why. A bare imperative fails.

### P13: meaning, not name

Source: [`docs/oe-principles.md` § meaning, not name](../oe-principles.md#meaning-not-name).

> *Comments state the meaning, not the term again*
>
> **specPrinciple:** references in seeAlso
>
> A comment that restates the term's name adds nothing. Say what membership or the relation *means*, and give examples, including the hard ones, as the term's example lines (`positiveExample`, `negativeExample`, `borderlineExample` or their `…ExampleComment` siblings).

### P43: references in seeAlso

Source: [`docs/oe-principles.md` § references in seeAlso](../oe-principles.md#references-in-seealso).

> *References go in seeAlso/termsRelated, not comment prose*
>
> **genlPrinciple:** meaning, not name
>
> A pointer to another term belongs in `seeAlso` (one-way) or `termsRelated` (a symmetric cluster), not in a comment. The comment says what the term means.

### P44: OE over code over text

Source: [`docs/oe-principles.md` § OE over code over text](../oe-principles.md#oe-over-code-over-text).

> *Prefer representation over code over prose*
>
> **specPrinciple:** represent the definition, state the comment, references in seeAlso, state the expected data first, implementation details out of comment
>
> Knowledge stated in the KB beats knowledge enforced only in code. Knowledge enforced only in code beats knowledge written only in prose. A representation is the most precise form, and the engine can check it. Code is checked, but the KB cannot read it. Prose is neither checked nor readable by the KB. In general, the more logical a form is, the better, and the more freeform its text, the worse.
>
> **Example:** a term's examples climb the same ladder. An example in a `comment` ("such as a process") is the worst form: nothing marks it as an example. A `positiveExampleComment` is better, because it states that the string is an example, of which term, and of which kind. A `positiveExample` is better still, because `curation_test` proves its quoted sentence in the example's own context. A rule that concludes the membership is best.
>
> **Audit:** for each constraint a PR adds in code or in prose, ask whether the KB could state it. For each example a PR adds to a comment ("such as", "for example", "e.g."), state it as a general fact or rule where the KB can (a `genl` edge, a rule). Otherwise move it to `positiveExample`, `negativeExample` or `borderlineExample` where the KB can state it as a sentence, and otherwise to their `…ExampleComment` string siblings.

### P45: represent the definition

Source: [`docs/oe-principles.md` § represent the definition](../oe-principles.md#represent-the-definition).

> *State a new term's definition as rules, not only in its comment*
>
> **genlPrinciple:** OE over code over text
>
> An inferentially inert defining rule is still better than text, because it is more precise. For new vocabulary:
> - Consider its `seeAlso` and `termsRelated` partners.
> - For every sentence of its comment, state the sentence as a fact or a rule where vaelii can. Use `set/inertRule` for a rule that must not fire. The comment keeps only what cannot be represented.
> - Run `kb-integrity` over the new terms.
>
> **Audit:** apply those three steps to every new term.

### P48: state the comment

Source: [`docs/oe-principles.md` § state the comment](../oe-principles.md#state-the-comment).

> *Each declarative sentence in a comment is a candidate fact*
>
> **genlPrinciple:** OE over code over text · **specPrinciple:** possessives are relations
>
> Ask whether vaelii can state each declarative sentence of a comment as a fact or a rule. The comment can be on a term, a context, a rule or a test. If vaelii can, state it, and keep the sentence only as a gloss of the stated fact. A claim made only in a comment is neither checked nor readable by the KB, so the claim can go false without any query noticing. **represent the definition** asks this question of a new term's comment, and state the comment asks it of every comment.
>
> **Audit:** list each declarative sentence a PR's comments add or change, with the fact that states it or the reason none can.

### P49: possessives are relations

Source: [`docs/oe-principles.md` § possessives are relations](../oe-principles.md#possessives-are-relations).

> *"X's Y" asserts a relation between X and Y*
>
> **genlPrinciple:** state the comment
>
> Name the relation the possessive claims (made by, owned by, part of, about), and query the KB for the fact that states it. If the query comes back empty, state the fact, or rewrite the comment so it claims only what the KB states. A possessive leaves its relation unnamed, so the claim goes unexamined until a reviewer names the relation.
>
> **Example:** a context `CxFeedImport` holds the facts an importer reads from a feed. Its comment says "the feed's cutoff", which claims that the feed produces the cutoff. The importer takes the cutoff as a parameter, and the KB states the cutoff in `CxFeedImport`. The comment says "`CxFeedImport`'s cutoff" instead, a possessive the KB states.

### P58: implementation details out of comment

Source: [`docs/oe-principles.md` § implementation details out of comment](../oe-principles.md#implementation-details-out-of-comment).

> *Keep implementation details out of `comment`*
>
> **genlPrinciple:** OE over code over text
>
> A `comment` states what a term means (see **meaning, not name**). An implementation detail states how the engine or the KB text carries that meaning out: which prover answers a goal, whether a conclusion is stored, whether a rule runs forward, backward or inert, which code realizes a move. A comment that restates the term's own declaration ("declared transitive") is covered by **state it once**: the declaration already says it. A rewrite of the implementation can keep every promise the term makes and still make the detail false. Nothing in the KB checks a comment against the code, so the false detail stays in the comment.
>
> An implementation detail in a comment also breaks factoring. The comment is the one place that states the term's meaning, and the detail ties that meaning to one implementation. A change to the implementation then edits the meaning's text, though the meaning has not changed. A sibling term that reuses the comment for another domain copies a detail its own implementation may not share.
>
> Err on the side of removing an implementation detail: an implementation note goes stale just as the detail would, and nothing checks the note against the code either. A detail goes in `(implementationNote <term> "…")` where a reader of the term needs it and the code does not show it, such as a limit of the implementation. `implementationNote` is a sibling of `comment`, and no inference path reads it. The cost is a second place to look: a reader who wants the mechanism reads the term's implementation note or the code.
>
> **Example:** `tangiblePartOf`'s comment says "A part of a part is a part." That sentence stays true however the engine answers a chain of parthood. The term's implementation note says that the transitive prover answers a chain of parthood at query time and stores no conclusion of it (abstract.txt). A forward rule that stored each conclusion would make the note's sentence false and keep the comment's sentence true.
>
> **Audit:** for each sentence a PR adds to or changes in a `comment`, ask: "If the implementation were rewritten tomorrow and kept the term's promises, would this sentence still be true?" A sentence that stays true may stay in the `comment`. A sentence that goes false is deleted, or moved to an `implementationNote` if a reader of the term needs it.

### P46: bank the decision

Source: [`docs/oe-principles.md` § bank the decision](../oe-principles.md#bank-the-decision).

> *If you think about something and decide not to do it, bank that decision*
>
> When a modelling question is weighed and answered no, state the no in the KB as an explicit negation. A relation decided not transitive gets `(not (transitive R))`. The decision is then visible to the engine and to the next reviewer, and a later PR that would reverse it meets the stated decision instead of a silence. The negation belongs in the KB rather than in a code comment or a review thread, as **OE over code over text** has it. Absence is not negation: a missing `(transitive R)` says only that nobody stated it. So a `(not …)` is asserted only for a decision actually made, never to fill a gap.
>
> **Audit:** for each property, edge or declaration a vocab PR weighed and declined, the KB states its negation. Behind each `(not …)` mark stands a decision someone made.
>
> **Example:** `partOf` is not antisymmetric, since two coextensive regions stay two regions, so abstract.txt states `(not (anti_symmetric partOf))`. `anti_symmetric` is forced-monotonic, so that denial is believed while no `(anti_symmetric partOf)` is, and loses to one that is. core.txt's `(not (transitiveInArg orthogonal 1 genl))` is another.

### P57: name the settling principle

Source: [`docs/oe-principles.md` § name the settling principle](../oe-principles.md#name-the-settling-principle).

> *A modelling decision names the principle that settles it, or what that principle leaves open*
>
> Every modelling decision a PR makes or asks for names the principle that settles it. Most modelling questions are already settled by a principle stated in `docs/oe-principles.md`. A decision that names its principle can be checked against the principle. A decision that names none can be checked only against whoever made it. The principle that settles it then stays unapplied. Naming the principle costs one sentence per decision. A principle named wrongly is visible to the next reviewer.
>
> An ask for a decision names the principle that applies and completes one sentence: "The principle says ___; what it leaves open is ___." When the principle leaves nothing open, the principle decides. No ask is sent. When no principle covers the case, the ask names the closest principle and why it does not fit. The owner's time then goes to what the principles leave open or do not cover. That open or uncovered part is where a principle gets minted or refined.
>
> **Audit:** for every modelling decision a PR makes or puts to the owner, ask which principle settled it, or what that principle left open. A decision that names no principle is a finding, and so is a case no principle covers that does not name the closest principle and why it does not fit.
>
> **Example:** whether to separate a new type from `sempiternal` went to the owner as a choice between two options, with no principle named. A member of the type ends when it is deleted, so the separation is true. **classify before you constrain** settles where the separation is stated. No true parent of the type would derive the separation, so the separation is stated on the type itself. No ask is needed.

### B04: durable prose

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> Durable prose (PR body, comments, KB comments, docs): name the subject, and don't use "this/it" for a whole clause. No archaeology (a sentence telling what a term was, or what it was called, before) in KB comments or docs. One claim per sentence.

### B05: an unstated modelling decision is a CONFLICT, not an invention

Source: [README.md](README.md#principles-with-no-upstream-chapter).

> If anything is ambiguous or needs a modelling decision your instructions don't state, do NOT invent it. Skip that item, write `CONFLICT: <what and why>` in your final report, and finish the rest.

### N4: naming.md: Reserved words

Source: [`docs/naming.md` § Reserved words](../naming.md#reserved-words).

> …These are about a **word**: the prose
> vocabulary the docs, the docstrings and the KB comments are held to.
>
> Every noun in the tree names something at exactly one of four strata. A word carrying two
> senses at the same stratum is a defect.

## Questions for the diff

1. For each new principle, design decision or KB comment that records a choice, check that the text states the problem the choice solves and its cost. A bare imperative is a finding.
2. For each comment, check that it says what membership or the relation means, and that the term's example lines (`positiveExample`, `negativeExample`, `borderlineExample` or their `…ExampleComment` siblings) include a hard case. A comment that restates the term's name, or a clause that a definitional assertion already states, is a finding.
3. For each pointer to another term inside a comment, move the pointer to `seeAlso` or `termsRelated`.
4. For each sentence of a new term's comment, ask whether vaelii can state the sentence as a fact or a rule (`set/inertRule` for a rule that must not fire). The comment keeps only what cannot be represented.
5. For each constraint the PR adds in code or in prose, ask whether the KB could state it.
6. For each property, edge or declaration the PR weighed and declined, check for its negation in the KB. A `(not …)` stands only for a decision actually made.
7. Check durable prose in comments and docs: a named subject, one claim per sentence, no history (a sentence telling what a term was, or what it was called, before).
8. For each modelling decision the instructions did not state, check that the builder reported a CONFLICT rather than choosing.
9. For each word that docs or comments use in two senses at one stratum, flag the second sense.
10. For each test the diff adds or changes, check what the test claims about the KB. The test's setup and code go to the code review. Each new term has a test of an inference it should draw and a test of one it should not. For each modelling change, even when the diff touches no test, ask what common-sense consequence the tests together cover ([P42](lens-kinds.md#p42-no-oe-calligraphy)). Flag a change with no such test, including one whose tests stop at the classification. For a clash, check that the test isolates the cause: would another participant already cause the clash? A red test records a real gap and names its issue.
11. For each declarative sentence that the diff adds to or changes in any comment (on a term, a context, a rule or a test), name the fact or rule that states it, or the reason vaelii cannot state it. A sentence that vaelii can state and the KB does not is a finding.
12. For each possessive ("X's Y") in a comment the diff adds or changes, name the relation it claims (made by, owned by, part of, about) and query the KB for the fact that states it. An empty query is a finding, fixed by stating the fact or by rewriting the comment to claim only what the KB states.
13. For each pair of `seeAlso` assertions the diff states in both directions between two terms, replace the pair with one `termsRelated` assertion between the two terms. `seeAlso` is one-way, so stating it both ways restates one link twice; `termsRelated` states that same link once.
14. For each `seeAlso` assertion the diff adds whose second argument names a term the diff does not define, ask whether a reader who starts at that existing term should reach the first argument's term. If so, the reference is symmetric: add a `termsRelated` assertion between the two terms, or a `seeAlso` back from the existing term to the new one. A `seeAlso` is read only from its first argument, so the existing term's own partners never surface the new term on their own.
15. For each example the diff adds to a comment ("such as", "for example", "e.g."), state it as a general fact or rule where the KB can (a `genl` edge, a rule). Otherwise move it to `positiveExample`, `negativeExample` or `borderlineExample` where the KB can state it as a sentence, and otherwise to their `…ExampleComment` string siblings (P44). An example left in a comment is a finding.
16. For each modelling option the PR text puts to the owner, and each owner's decision the PR cites, check that the text names the principle that applies and what the principle leaves open. Where no principle applies, the text names the closest principle and why it does not fit, as the principle's Audit asks. An ask that names no principle is a finding, fixed by naming the principle and deciding where the principle leaves nothing open.
17. For each sentence the diff adds to or changes in a `comment`, ask whether the sentence would stay true if the implementation were rewritten and kept the term's promises. A sentence that would go false is an implementation detail and a finding. The fix deletes the sentence, or moves it to an `implementationNote` on the term where a reader needs it.
18. When analyzing test coverage, consider the case where one or some of the test assertions are placed in different contexts. Suggest adding additional tests for those cases if and only if they would be interestingly different. Write the suggested assertion out, and leave its expected answer for the author to decide. A case is interestingly different where neither the KB nor the predicate's meaning says whether the fact holds outside the context that states it. A case is also interestingly different where the fact would meet a constraint or a denial that its stating context does not see. A case is not where the predicate's facts plainly belong to the context that states them, as for `marriedTo`. Report the suggestion as a `question` (P44).

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the missing reason, the sentence that can be represented together with its representation, the possessive together with its empty query, or the declined decision with the negation to state.
For an implementation detail, the evidence is the comment sentence that a rewrite of the implementation would make false.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### RA1: a comment that restates the name

vaelii#293 at dd18e96b (`resources/kb/upper/kinship.txt`).

Flag:

```clojure
(comment geneticKinPredicateOf "(geneticKinPredicateOf ?unqualified ?genetic) means ?genetic is the genetic reading of ?unqualified.")
```

Pass: a comment that says what makes two things stand in the genetic reading of a kinship predicate, with one example pair and one hard case as the term's example lines.

### RA2: a declined decision left unstated

Flag: PR text that says "`partOf` is not antisymmetric, since two coextensive regions stay two regions", with no matching sentence in the KB.

Pass:

```clojure
(not (anti_symmetric partOf))
```

with that reason in its comment.

### RA3: a comment sentence the KB does not state

Flag:

```clojure
(comment sled_dog "A dog bred and kept to pull sleds. Every sled dog is a working animal.")
```

with no `(genl sled_dog working_animal)` in the KB.

Pass:

```clojure
(genl sled_dog working_animal)
```

with the comment's second sentence kept as a gloss of that edge.

### RA4: a possessive the KB does not state

Flag:

```clojure
(comment CxFeedImport "The facts an importer reads from a feed, from the feed's cutoff onward.")
```

with the cutoff a parameter the importer takes, and no fact relating the feed to the cutoff.

Pass:

```clojure
(comment CxFeedImport "The facts an importer reads from a feed, from CxFeedImport's cutoff onward.")
```

with the cutoff stated in `CxFeedImport`.

### RA5: a seeAlso pair that wants termsRelated

Flag:

```clojure
(seeAlso employs worksFor)
(seeAlso worksFor employs)
```

Pass:

```clojure
(termsRelated employs worksFor)
```

### RA6: a one-way seeAlso the existing term's reader never reaches

Flag:

```clojure
(seeAlso hires employs)
```

with `employs` an existing term whose block states no link back, so a reader browsing from `employs` never finds `hires`.

Pass:

```clojure
(termsRelated hires employs)
```

when the link is symmetric, or the one-way `seeAlso` kept with a sentence in `hires`'s comment saying why a reader at `employs` need not reach `hires`.

### RA7: an example left in a comment

Flag:

```clojure
(comment work_unit "A computation that a scheduler runs to completion, such as a process.")
```

with the example "a process" in the comment.

Pass:

```clojure
(comment work_unit "A computation that a scheduler runs to completion.")
(positiveExampleComment work_unit "a process")
(negativeExampleComment work_unit "a daemon process, which runs until its host stops and never completes")
```

No general fact places processes below `work_unit`, and the KB has no individual process for a `positiveExample` to quote, so the string sibling is the strongest form the example has.

### RA8: an ask for a decision that names no principle

Flag: PR text that asks the owner "should `hosted_thing` be disjoint from `sempiternal`, 🅰️ yes or 🅱️ no?" and names no principle.

Pass: PR text that says "a member of `hosted_thing` ends when it is deleted, so the separation from `sempiternal` is true. **classify before you constrain**: no true parent of `hosted_thing` would derive it, so the separation is stated on `hosted_thing`; the principle leaves nothing open", with the separation stated in the KB.

### RA9: an implementation detail in a comment

Flag:

```clojure
(comment firstMatch "(firstMatch ?list ?pattern ?item) means that ?item is the first item of ?list that matches ?pattern. The structure prover walks the list from the front and stops at the first match.")
```

with the second sentence about how the structure prover answers the goal, which a rewrite of the prover that kept the meaning could make false.

Pass:

```clojure
(comment firstMatch "(firstMatch ?list ?pattern ?item) means that ?item is the first item of ?list that matches ?pattern.")
```

with the second sentence deleted, or moved to `(implementationNote firstMatch "…")` where a reader of the term needs it.

### RA10: test assertions that all sit in one context

`kbContext`, `kb_specification` and `StarterKB` are made up. `CxExampleDeployment` sees `CxWell`, and `CxWell` does not see it.

Flag:

```clojure
(comment kbContext "(kbContext ?KB-DEF ?CX) states that the kb_specification ?KB-DEF has the context ?CX in its root set.")
(kbContext StarterKB CxWell)
```

with every test of `kbContext` stating and asking its facts in `CxWell`. The finding suggests one more test, with the fact stated in a context that `CxWell` does not see, and asks the author what `CxWell` should answer:

```clojure
(ist CxExampleDeployment (kbContext StarterKB CxWell))
```

The case is interestingly different because the comment is about a whole knowledge base, and nothing in the block says whether the fact holds outside the context that states it. The tests in `CxWell` pass either way.

Pass: the same block with the author's answer stated and tested. Where the author answers yes, the KB gains

```clojure
(set/monotonic (decontextualized_predicate kbContext))
```

and a test states the fact in `CxExampleDeployment` alone and expects `CxWell` to answer it. Where the author answers no, the comment says that the fact holds where it is stated, and the test expects `CxWell` not to answer it.
