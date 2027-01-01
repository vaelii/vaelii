# oe-review

- **Covers:** how to review an ontology-engineering change through nine lenses: the run, the finding format, the rules this document states, and the coverage table that maps each principle to one lens.
- **Not here:** each lens's principles, questions and regression cases → the lens files listed under [Lenses](#lenses). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the KB's metatypes (`genl`, `disjoint`, `partition`, `arg`) from [taxonomy.md](../taxonomy.md).

oe-review reviews an ontology-engineering (OE) change through nine lenses.
Each lens is one reviewer holding one group of principles and asking that group's questions of the whole diff.
The design follows a code review split into lenses, one reviewer per concern.
The sources below hold 139 principle rows.
Each row belongs to exactly one lens or to the not-a-lens list (see the coverage table).

## Why lenses

One reviewer given every principle at once holds each rule as one line in a list of 139.
A single rule, such as the rule against a time argument, is easy to skim past in a list that long.
A lens holds between 7 and 28 principles that ask one kind of question, so each principle gets a reviewer whose only job is that question.

## When it runs

oe-review runs on a diff that touches KB knowledge files (`resources/kb/`, or a deployment's own knowledge directory) or OE docs.
It runs before such a PR merges, and before a deployment sends such a change upstream.
A diff of code alone needs no oe-review.

## How to run it

1. Fix the diff: the base commit, the head commit, and the KB files and OE docs between them.
2. Start one reviewer per lens, 9 in all. Each reviewer receives its lens file and the diff, and no other principle text.
3. A reviewer may read any KB file, and query the KB at the base and at the head, to test a finding.
4. Each reviewer asks its lens's questions of every sentence the diff adds, removes or changes, and of PR text that offers modelling options.
5. Each reviewer returns findings in the format below, or the line `no findings`.
6. The coordinator merges the findings (below) and posts the merged list on the PR.

## Finding format

- **lens:** the lens slug.
- **principle:** the row ID and name from the coverage table.
- **term:** the symbol the finding is about.
- **sentence:** the violating sentence, copied from the diff, with file and line.
- **evidence:** a counterexample (a member, fact or query result that shows the violation), or the principle's own words where no counterexample applies.
- **fix:** the sentence or sentences that replace the violating one, where the principle names a form.
- **kind:** `violation`, or `question` where the principles leave the case to the owner.

A finding without a term, a sentence and evidence goes back to its lens.

## Merging

- Two findings with the same term and sentence merge into one finding, which keeps every principle row and every piece of evidence.
- A merged finding counts once, whichever lenses raised it.
- The merged list is ordered by file and line.

## Calibration

- A no-op OE diff yields zero findings from every lens. A no-op diff changes no sentence's meaning, for example a comment reflowed onto new lines.
- Each lens flags the Flag form of each of its regression cases and passes the Pass form.
- A change to a lens file re-runs that lens's regression cases.

## Lenses

| Lens | Scope | Principles |
|---|---|---|
| [kinds](lens-kinds.md) | whether each new type, relation or individual is justified, and whether its definition says what a member is | 15 |
| [strength](lens-strength.md) | whether each fact, edge, default and rule guard is in its strongest true form, and whether a list of options leads with the strongest | 18 |
| [separations](lens-separations.md) | disjoint, partition, covering, separating and orthogonal declarations, and what a change to them does to the pairs the KB rules out | 10 |
| [redundancy](lens-redundancy.md) | one representation per thing, each fact stated once, and a search before every new term | 7 |
| [declarations](lens-declarations.md) | each new term's definitional block: metatype, arity, spelling, argument constraints, corresponding predicates, and the data the KB expects | 28 |
| [time-events](lens-time-events.md) | where each fact's time comes from, how events are reified and dated, and how the time vocabulary is used | 12 |
| [contexts](lens-contexts.md) | which context each fact, rule and term lives in, and whether a new context is needed | 12 |
| [engine-boundary](lens-engine-boundary.md) | whether the KB states what is true independent of the engine, keeps engine limits out of the ontology, and still works at scale | 12 |
| [rationale](lens-rationale.md) | whether each decision states its reason, each comment states meaning, each definition and each comment's claim is represented, and each declined option is banked | 13 |

## Rules

These rules come from the KB owner's decisions and from review catches.
A rule that repeats an upstream principle shares that principle's row in the coverage table.

- **R1.** When feasible, minimize the KB/engine interface surface.
- **R2.** Never sully a rule with a purely pragmatically-motivated literal. This is not Prolog.
- **R3.** Quoted terms are opaque, so if you want any kind of inference or canonicalization (e.g. commutativity), it needs to be outside of the Quote.
- **R4.** Unions and disjunctions are an OE smell. They often indicate that something needs to be refactored.
- **R5.** Beware ignorance-based solutions: if there were hundreds of analogous facts/rules/predicates/contexts, or, when dealing with quantities (including time), an infinite number, would this still work?
- **R6.** Unary predicates give types. Other predicates require types. Every predicate of arity 2 or more states its argument constraints, even where a genl parent implies them.
- **R7.** Strongest form mints a new type only with a differentia asserted in the same change.
- **R8.** A symbol whose name carries most of its meaning is a candidate for a string.
- **R9.** Minimize contexts: new vocabulary goes in an existing context unless a stated reason requires a new one.
- **R10.** A time-dependent predicate takes its time from the context, unless the predicate declares a `temporalIndexArg`.
- **R11.** A fact meant for upstream goes in CxWell. A fact internal to one deployment goes in that deployment's own context, such as `CxExampleDeployment`.
- **R12.** The optimal ontology wins over an engine quirk. A workaround that weakens the ontology needs the owner's explicit approval.
- **R13.** A list of modelling options leads with the inferentially strongest option.
- **R14.** `unknown` inside an `unknown` is almost always wrong.
- **R15.** rules with more than N antecedent literals are an OE smell.
- **R16.** rules containing more than M terms are an OE smell.
- **R17.** rules with repeated antecedent literal predicates are an OE smell, especially if there is a triple or multiple pairs.
- **R18.** `unknown` is anathema to TMS. Consider re-architecting the inference path to avoid it.
- **C1.** Each rule guard, type constraint and argument constraint names the most general class under which the sentence stays true. Case: a reverse-bridge rule guarded by `(event ?e)` needed only `(happening ?e)`. `event` is a `happening` that is also `uninterrupted`, and the rule needed only that `?e` is not a time.

## Principles with no upstream chapter

These principles come from builder rules and design defences that no upstream chapter states yet.
The lens that holds each one quotes the text below.

- **B01.** Query the KB before asserting any vocabulary; grep the source only for authoring and provenance. vaelii is not Cyc: `genl` not genls, `arg` not argIsa, no `isa`. Read neighbouring declarations and copy their shape. Query the KB first. A grep of the source does not stand in for the query.
- **B02.** If you ADD a new upper-ontology term, it needs an entry in `src/vaelii/impl/predicates.clj`, or vocabulary-audit fails (check the current shape of that file's entries on develop first).
- **B03.** Every file under `resources/kb/upper/` loads into CxUniverse, so put each fact in the upper file whose subject it belongs to, beside its neighbours.
- **B04.** Durable prose (PR body, comments, KB comments, docs): name the subject, and don't use "this/it" for a whole clause. No archaeology (a sentence telling what a term was, or what it was called, before) in KB comments or docs. One claim per sentence.
- **B05.** If anything is ambiguous or needs a modelling decision your instructions don't state, do NOT invent it. Skip that item, write `CONFLICT: <what and why>` in your final report, and finish the rest.
- **B06.** Hand-listed gafs get a verdict on every KB change (a mandatory OE review step; builders run the check before pushing a KB change). A reviewer looks for hand-listed groups of facts the change adds and asks whether one classifier would derive them. A reviewer gives every such group a verdict: derive it (name the genl, metatype, type-level form or rule), drop it (already derived), or keep it listed with the reason stated in a KB comment. Before proposing `(genl C P)`, list the members of C that the edge would newly make members of P. Ask of each such member, and of any future member of C, whether it is P. If one is not, reject C, because deriving from it trades repetition for an overbroad inference. Finding no classifier is not a pass: consider a rule over a relation such as `relationTypeByArity`. The reviewer decides (principles: factor out commonalities, state it once).
- **B07.** Typing a position `thing` is *almost never* right. It is right where the relation genuinely holds of anything: `sameAs`, `nameString`, `different`, `natFormula`. Otherwise the position names the tightest type, or stays untyped with a row, and its reason, in ontology_test's list of untyped positions. Positions such as the second argument of `runsOn` or `doneBy`, and `onNetwork`, `hostnameOf`, `custodianOf`, `input`, `output` and `shellAccessOf`, are expected to need a tighter type.
- **B08.** A test of an `:arg-type` or `:arg-genl` conviction must use the constraint-only reading. For example, call `tu/check-or-conviction` inside `tu/without-entailing`. The default reading derives types. `v/check` alone can miss a conviction that holds a stored fact inert.
- **B09.** A band type that a second band context types an argument over keeps its genl edge in CxCore (animal, context, food, language, organization, person, time_point, time).
- **B10.** Each member context states only what it alone sees; CxUniverse keeps only cross-member claims. Put property genls beside their args (e.g. CxLife).
- **B11.** Prefer genl edges to intersections for placement: an intersection's membership rule fires on every term below it (#103 minted 459 nowhere_never memberships).
- **B12.** Strongest form on genls too: vertebrate classes take vertebrate/invertebrate, not animal; drop disjoints the metatypes derive.
- **B13.** When a relation's argument admits fillers of more than one kind, write one test fixture per kind. A kind is one the relation's comment names, where the kinds the comment names cover the argument's type. Otherwise a kind is a part of a partition of `thing` that the argument's type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. A kind is not each disjoint pair of types the argument admits. Assert each fixture's own kind, and assert that the KB does not derive the fixture into any other kind the argument admits. A test with fixtures of one kind passes whatever the argument constraint derives of the other kinds, so a constraint that derives the wrong kind goes unseen.
- **B14.** An arg-constraint change that widens a position's type lists each kind of filler the new type admits, and says in one sentence what the relation means for each kind. A kind is one the relation's comment names, where the kinds the comment names cover the new type. Otherwise a kind is a part of a partition of `thing` that the new type spans. Where the type spans more than one such partition, the diff names the partition it counts by, and the partition into `tangible` and `intangible` is the default. A sentence that names nothing specific to its kind, or that would be true of any filler, does not count as a per-kind statement. If the sentences state different kinds of fact (P51), the fix is a role relation or two relations, not a wider type. The rule applies to every widening, because a widening's motive, such as clearing a clash or passing a test, often goes unstated. A derived-type clash on a fixture is a finding about meaning, not a typing nuisance. A wider type that clears the clash can leave one relation stating two kinds of fact.
- **P19 builder rule.** **Never skip the predicate:** any function you declare (reifiable or not) ships with its `functionCorrespondingPredicate` and the predicate's own declarations, in the same commit. If the predicate's name or argument order is not given, write CONFLICT rather than invent it.
- **D12. No `rigid` term for users to learn.**
  - **Alternative:** a `rigid` type for predicates whose instances hold for as long as they exist, in the sense of the OntoClean literature.
  - **Instead:** predicates are partitioned by how they behave over time: `time_invariant_relation`, `time_agnostic_relation` and `time_varying_relation`. The classes take the modal reading: a time-invariant predicate holds of its arguments at every time they exist, and a time-varying one fails for some arguments at some time they exist.
  - **Why:** the partition says the property in terms a reader already has, so nobody has to learn a term of art to use it. The modal reading beats the actual-time one because it licenses inference. Under the actual-time reading, a predicate that has never yet changed for any instance would count as time-invariant, and a single new fact would reclassify it. Under the modal reading, the class is a commitment about the predicate, and inheritance along `genl` can rely on it.
- **D13. No `possibly_time_varying_relation`.**
  - **Alternative:** a class for predicates that may vary, mirroring `possibly_time_invariant_relation`.
  - **Instead:** no such class.
  - **Why:** a predicate class is useful only if some property inherits through it. `possibly_time_invariant_relation` carries time-invariance up `genl`, and `time_varying_relation` carries variation down. A "possibly time-varying" predicate carries nothing in either direction: its genls may be invariant and its specs may be invariant. It would be a class nothing reads.

## Sources

- Each coverage row and each lens item links the sections it draws on in the vaelii docs: `docs/oe-principles.md`, `docs/oe-defenses.md`, and the chapters those docs and the rules point to: `time.md`, `contexts.md`, `argtypes.md`, `naming.md`, `from-prolog.md`, `inference.md` and `taxonomy.md`.
- A link names a section of the doc in the same tree as this document, so a lens quotes the text that section holds.
- A link to a section covers its own text and its subsections, except a subsection that another row links.
- A link to a document's title covers only the text before its first section.
- Some principles are stated in this document, under [Rules](#rules) and [Principles with no upstream chapter](#principles-with-no-upstream-chapter), because they have no upstream chapter yet.

Where two sources word one principle differently, the lens quotes the upstream text, and the coverage row lists every source.
A lens splits a quoted upstream sentence of 40 words or more into shorter sentences, to meet the prose check of `CONTRIBUTING.md` §3.10.
Apart from those splits, each quote keeps the upstream wording.
A chapter row covers every rule for KB authors inside its linked sections.
Engine behaviour described under a linked heading states no rule for KB authors.
A chapter section outside every row describes engine behaviour and states no rule for KB authors.

## Coverage table

139 principles: 127 map to exactly one lens; 12 are listed under "Not a review lens" with the reason.

| ID | Principle | Sources | Lens |
|---|---|---|---|
| P01 | State the context and reason with every principle and design decision | [`docs/oe-principles.md` § give the rationale](../oe-principles.md#give-the-rationale) | [rationale](lens-rationale.md) |
| P02 | State knowledge in its strongest form | [`docs/oe-principles.md` § strongest form](../oe-principles.md#strongest-form); rule R7 (this document) | [strength](lens-strength.md) |
| P03 | Don't weaken a fact for a counterexample nobody has found | [`docs/oe-principles.md` § room for theory revision](../oe-principles.md#room-for-theory-revision) | [strength](lens-strength.md) |
| P04 | Assume the KB is consistent; revise a theory in one atomic commit | [`docs/oe-principles.md` § consistent at each commit](../oe-principles.md#consistent-at-each-commit) | [engine-boundary](lens-engine-boundary.md) |
| P05 | Check a `…Specified` invariant in the most general contexts that see both assertions | [`docs/oe-principles.md` § check where both sides are visible](../oe-principles.md#check-where-both-sides-are-visible) | [contexts](lens-contexts.md) |
| P06 | Search everywhere before minting a term | [`docs/oe-principles.md` § look before you mint](../oe-principles.md#look-before-you-mint) | [redundancy](lens-redundancy.md) |
| P07 | Parent types: the tightest true one | [`docs/oe-principles.md` § tightest parent](../oe-principles.md#tightest-parent) | [strength](lens-strength.md) |
| P08 | Name recurring meta-type combinations once | [`docs/oe-principles.md` § factor out commonalities](../oe-principles.md#factor-out-commonalities) | [redundancy](lens-redundancy.md) |
| P09 | Reify a query of several literals that gets asked often | [`docs/oe-principles.md` § reify a repeated join](../oe-principles.md#reify-a-repeated-join); rule R17 (this document) | [redundancy](lens-redundancy.md) |
| P10 | If values want a hierarchy, they aren't individuals | [`docs/oe-principles.md` § nesting values aren't individuals](../oe-principles.md#nesting-values-arent-individuals) | [kinds](lens-kinds.md) |
| P11 | A union type or a disjunctive argument usually marks a needed refactor | [`docs/oe-principles.md` § unions are a smell](../oe-principles.md#unions-are-a-smell); rule R4 (this document) | [kinds](lens-kinds.md) |
| P12 | Beware predicate genls between differently typed args | [`docs/oe-principles.md` § different-type genl](../oe-principles.md#different-type-genl) | [declarations](lens-declarations.md) |
| P13 | Comments state the meaning, not the term again | [`docs/oe-principles.md` § meaning, not name](../oe-principles.md#meaning-not-name) | [rationale](lens-rationale.md) |
| P14 | A modelling choice never rests on how a natural language reads | [`docs/oe-principles.md` § no natural-language reading](../oe-principles.md#no-natural-language-reading) | [kinds](lens-kinds.md) |
| P15 | Classify before you constrain | [`docs/oe-principles.md` § classify before you constrain](../oe-principles.md#classify-before-you-constrain) | [separations](lens-separations.md) |
| P16 | One thing, one representation | [`docs/oe-principles.md` § DRY](../oe-principles.md#dry) | [redundancy](lens-redundancy.md) |
| P17 | Don't state what the KB already derives | [`docs/oe-principles.md` § state it once](../oe-principles.md#state-it-once) | [redundancy](lens-redundancy.md) |
| P18 | Make an edit's consequences explicit | [`docs/oe-principles.md` § no silent side effects](../oe-principles.md#no-silent-side-effects); rule R6 (this document) | [declarations](lens-declarations.md) |
| P19 | Don't skip the predicate | [`docs/oe-principles.md` § don't skip the predicate](../oe-principles.md#dont-skip-the-predicate); this document | [declarations](lens-declarations.md) |
| P20 | A predicate named for an ability splits into `able` and an activity | [`docs/oe-principles.md` § abilities factor out](../oe-principles.md#abilities-factor-out) | [kinds](lens-kinds.md) |
| P21 | Tighten genls by walking down | [`docs/oe-principles.md` § walk down](../oe-principles.md#walk-down) | [strength](lens-strength.md) |
| P22 | Few direct specs of thing, all broad | [`docs/oe-principles.md` § broad under thing](../oe-principles.md#broad-under-thing) | [strength](lens-strength.md) |
| P23 | Keep a type consistent with its siblings | [`docs/oe-principles.md` § match the siblings](../oe-principles.md#match-the-siblings) | [strength](lens-strength.md) |
| P24 | Can `disjoint` be a `partition`? | [`docs/oe-principles.md` § partition over disjoint](../oe-principles.md#partition-over-disjoint) | [separations](lens-separations.md) |
| P25 | Measure a removed separation before shipping it | [`docs/oe-principles.md` § measure a removed separation](../oe-principles.md#measure-a-removed-separation) | [separations](lens-separations.md) |
| P27 | Include X in concept Y? Compare what's true of each side | [`docs/oe-principles.md` § does it have rules?](../oe-principles.md#does-it-have-rules) | [kinds](lens-kinds.md) |
| P28 | No teleology in a type's definition | [`docs/oe-principles.md` § no teleology](../oe-principles.md#no-teleology) | [kinds](lens-kinds.md) |
| P29 | Beware "entity" (a discrete, countable object) | [`docs/oe-principles.md` § beware entity](../oe-principles.md#beware-entity) | [kinds](lens-kinds.md) |
| P30 | Can one thing be both? Ask what ends a member of each | [`docs/oe-principles.md` § what ends a member](../oe-principles.md#what-ends-a-member) | [separations](lens-separations.md) |
| P31 | Find a type's differentia from its complement | [`docs/oe-principles.md` § differentia from near-misses](../oe-principles.md#differentia-from-near-misses) | [kinds](lens-kinds.md) |
| P32 | Hypothesized vocabulary comes with its definitional assertions | [`docs/oe-principles.md` § no naked terms](../oe-principles.md#no-naked-terms) | [declarations](lens-declarations.md) |
| P33 | Ship the right ontology over an engine quirk | [`docs/oe-principles.md` § ontology over quirk](../oe-principles.md#ontology-over-quirk); rule R12 (this document) | [engine-boundary](lens-engine-boundary.md) |
| P34 | Whether a sentence is true doesn't depend on how the engine proves it | [`docs/oe-principles.md` § truth, not provability](../oe-principles.md#truth-not-provability) | [engine-boundary](lens-engine-boundary.md) |
| P35 | Never add a literal to a rule only to steer the engine | [`docs/oe-principles.md` § no pragmatic literals](../oe-principles.md#no-pragmatic-literals); rule R2 (this document) | [engine-boundary](lens-engine-boundary.md) |
| P36 | Relevance comes from the query, not from what the KB happens to reify | [`docs/oe-principles.md` § ignorance-based solutions](../oe-principles.md#ignorance-based-solutions); rule R5 (this document) | [engine-boundary](lens-engine-boundary.md) |
| P37 | Inference and canonicalization stay outside a `Quote` | [`docs/oe-principles.md` § quoted terms are opaque](../oe-principles.md#quoted-terms-are-opaque); rule R3 (this document) | [engine-boundary](lens-engine-boundary.md) |
| P38 | The Davidsonian convention: the event goes in argument 1 | [`docs/oe-principles.md` § event arg1](../oe-principles.md#event-arg1) | [time-events](lens-time-events.md) |
| P40 | Default + exception vs. enumeration | [`docs/oe-principles.md` § default or enumerate](../oe-principles.md#default-or-enumerate) | [strength](lens-strength.md) |
| P41 | Monotonic until a real fiction needs the overlap | [`docs/oe-principles.md` § catbus principle](../oe-principles.md#catbus-principle) | [strength](lens-strength.md) |
| P42 | True and useful, not OE calligraphy | [`docs/oe-principles.md` § no OE calligraphy](../oe-principles.md#no-oe-calligraphy) | [kinds](lens-kinds.md) |
| P43 | References go in seeAlso/termsRelated, not comment prose | [`docs/oe-principles.md` § references in seeAlso](../oe-principles.md#references-in-seealso) | [rationale](lens-rationale.md) |
| P44 | Prefer representation over code over prose | [`docs/oe-principles.md` § OE over code over text](../oe-principles.md#oe-over-code-over-text) | [rationale](lens-rationale.md) |
| P45 | State a new term's definition as rules, not only in its comment | [`docs/oe-principles.md` § represent the definition](../oe-principles.md#represent-the-definition) | [rationale](lens-rationale.md) |
| P46 | If you think about something and decide not to do it, bank that decision | [`docs/oe-principles.md` § bank the decision](../oe-principles.md#bank-the-decision) | [rationale](lens-rationale.md) |
| P47 | Before adding instance data, state which data the KB expects | [`docs/oe-principles.md` § state the expected data first](../oe-principles.md#state-the-expected-data-first) | [declarations](lens-declarations.md) |
| P48 | Each declarative sentence in a comment is a candidate fact | [`docs/oe-principles.md` § state the comment](../oe-principles.md#state-the-comment) | [rationale](lens-rationale.md) |
| P49 | "X's Y" asserts a relation between X and Y | [`docs/oe-principles.md` § possessives are relations](../oe-principles.md#possessives-are-relations) | [rationale](lens-rationale.md) |
| P50 | An arg constraint names a kind; a capacity that comes and goes is a time-varying fact | [`docs/oe-principles.md` § kinds in arg constraints](../oe-principles.md#kinds-in-arg-constraints) | [strength](lens-strength.md) |
| P51 | A relation's comment and its uses state the same kind of fact | [`docs/oe-principles.md` § one relation, one kind of fact](../oe-principles.md#one-relation-one-kind-of-fact) | [declarations](lens-declarations.md) |
| P52 | Don't promote a plan decomposition to a truth condition without warrant | [`docs/oe-principles.md` § steps don't prove the goal](../oe-principles.md#steps-dont-prove-the-goal) | [engine-boundary](lens-engine-boundary.md) |
| P53 | Fix a cause by making its condition false, not by retracting a true rule | [`docs/oe-principles.md` § falsify the antecedent](../oe-principles.md#falsify-the-antecedent) | [engine-boundary](lens-engine-boundary.md) |
| P54 | State the positive fact where the data is complete, rather than conclude from an `unknown` | [`docs/oe-principles.md` § avoid unknown](../oe-principles.md#avoid-unknown); rules R14 and R18 (this document) | [engine-boundary](lens-engine-boundary.md) |
| P55 | A rule with many antecedent literals or many terms is a review trigger | [`docs/oe-principles.md` § large rules are a smell](../oe-principles.md#large-rules-are-a-smell); rules R15 and R16 (this document) | [redundancy](lens-redundancy.md) |
| P56 | Reify events when a rule compares one time with another | [`docs/oe-principles.md` § events for comparisons across time](../oe-principles.md#events-for-comparisons-across-time) | [time-events](lens-time-events.md) |
| P57 | A modelling decision names the principle that settles it, or what that principle leaves open | [`docs/oe-principles.md` § name the settling principle](../oe-principles.md#name-the-settling-principle) | [rationale](lens-rationale.md) |
| P58 | Keep implementation details out of `comment` | [`docs/oe-principles.md` § implementation details out of comment](../oe-principles.md#implementation-details-out-of-comment) | [rationale](lens-rationale.md) |
| R1 | When feasible, minimize the KB/engine interface surface. | rule R1 (this document) | [engine-boundary](lens-engine-boundary.md) |
| R8 | A symbol whose name carries most of its meaning is a candidate for a string. | rule R8 (this document) | [kinds](lens-kinds.md) |
| R9 | Minimize contexts: new vocabulary goes in an existing context unless a stated reason requires a new one. | rule R9 (this document) | [contexts](lens-contexts.md) |
| R10 | A time-dependent predicate takes its time from the context, unless the predicate declares a `temporalIndexArg`. | rule R10 (this document) | [time-events](lens-time-events.md) |
| R11 | A fact meant for upstream goes in CxWell. A fact internal to one deployment goes in that deployment's own context. | rule R11 (this document) | [contexts](lens-contexts.md) |
| R13 | A list of modelling options leads with the inferentially strongest option. | rule R13 (this document) | [strength](lens-strength.md) |
| C1 | Each rule guard, type constraint and argument constraint names the most general class under which the sentence stays true. | catch C1 (this document) | [strength](lens-strength.md) |
| D01 | defence: Mass and location are two axes, not one | [`docs/oe-defenses.md` § Mass and location are two axes, not one](../oe-defenses.md#mass-and-location-are-two-axes-not-one) | [separations](lens-separations.md) |
| D02 | defence: An event is temporal, and has no place as such | [`docs/oe-defenses.md` § An event is temporal, and has no place as such](../oe-defenses.md#an-event-is-temporal-and-has-no-place-as-such) | [time-events](lens-time-events.md) |
| D03 | defence: `orthogonal` for axes that cut across each other | [`docs/oe-defenses.md` § `orthogonal` for axes that cut across each other](../oe-defenses.md#orthogonal-for-axes-that-cut-across-each-other) | [separations](lens-separations.md) |
| D04 | defence: `transitiveInArg` points the way Cyc's does | [`docs/oe-defenses.md` § `transitiveInArg` points the way Cyc's does](../oe-defenses.md#transitiveinarg-points-the-way-cycs-does) | [declarations](lens-declarations.md) |
| D05 | defence: Abilities are event kinds, not an `ability` type | [`docs/oe-defenses.md` § Abilities are event kinds, not an `ability` type](../oe-defenses.md#abilities-are-event-kinds-not-an-ability-type) | [kinds](lens-kinds.md) |
| D06 | defence: An event's doer is causal, and an intentional doer is an agent | [`docs/oe-defenses.md` § An event's doer is causal, and an intentional doer is an agent](../oe-defenses.md#an-events-doer-is-causal-and-an-intentional-doer-is-an-agent) | [declarations](lens-declarations.md) |
| D07 | defence: Food and body part overlap | [`docs/oe-defenses.md` § Food and body part overlap](../oe-defenses.md#food-and-body-part-overlap) | [separations](lens-separations.md) |
| D08 | defence: Biology properties have genls | [`docs/oe-defenses.md` § Biology properties have genls](../oe-defenses.md#biology-properties-have-genls) | [kinds](lens-kinds.md) |
| D09 | defence: A kind may sit below a property | [`docs/oe-defenses.md` § A kind may sit below a property](../oe-defenses.md#a-kind-may-sit-below-a-property) | [kinds](lens-kinds.md) |
| D10 | defence: Metal is solid by default, and a portion in another phase is the stated exception | [`docs/oe-defenses.md` § Metal is solid by default, and a portion in another phase is the stated exception](../oe-defenses.md#metal-is-solid-by-default-and-a-portion-in-another-phase-is-the-stated-exception) | [strength](lens-strength.md) |
| D11 | defence: `empty` and `nonempty` partition `unary_predicate` | [`docs/oe-defenses.md` § `empty` and `nonempty` partition `unary_predicate`](../oe-defenses.md#empty-and-nonempty-partition-unary_predicate) | [separations](lens-separations.md) |
| D12 | defence: No `rigid` term for users to learn | this document | [kinds](lens-kinds.md) |
| D13 | defence: No `possibly_time_varying_relation` | this document | [kinds](lens-kinds.md) |
| B01 | query before asserting; vaelii's own metatypes | this document | [declarations](lens-declarations.md) |
| B02 | a new upper term gets an entry in `predicates.clj` | this document | [declarations](lens-declarations.md) |
| B03 | each upper fact in the file of its subject | this document | [contexts](lens-contexts.md) |
| B04 | durable prose | this document | [rationale](lens-rationale.md) |
| B05 | an unstated modelling decision is a CONFLICT, not an invention | this document | [rationale](lens-rationale.md) |
| B06 | hand-listed GAF runs get a verdict | this document | [redundancy](lens-redundancy.md) |
| B07 | an arg-family declaration names thing almost never | this document | [declarations](lens-declarations.md) |
| B08 | a conviction test asserts the constraint-only reading | this document | [declarations](lens-declarations.md) |
| B11 | genl edges over intersections for placement | this document | [engine-boundary](lens-engine-boundary.md) |
| B12 | strongest form on genls | this document | [strength](lens-strength.md) |
| B13 | one test fixture per filler kind | this document | [declarations](lens-declarations.md) |
| B14 | a widened arg type states what the relation means for each filler kind | this document | [declarations](lens-declarations.md) |
| T1 | time.md: The interval algebra; the thirteen base relations; the composition table; the point algebra | [`docs/time.md` § The interval algebra (`vaelii.impl.interval`)](../time.md#the-interval-algebra-vaeliiimplinterval); [`docs/time.md` § The thirteen base relations](../time.md#the-thirteen-base-relations); [`docs/time.md` § The composition table, and why it is checked](../time.md#the-composition-table-and-why-it-is-checked); [`docs/time.md` § Reading the KB, and reading an answer back](../time.md#reading-the-kb-and-reading-an-answer-back); [`docs/time.md` § The point algebra (`vaelii.impl.point`)](../time.md#the-point-algebra-vaeliiimplpoint) | [time-events](lens-time-events.md) |
| T2 | time.md: The points of a temporal thing | [`docs/time.md` § The points of a temporal thing](../time.md#the-points-of-a-temporal-thing) | [time-events](lens-time-events.md) |
| T3 | time.md: The time a thing occupies | [`docs/time.md` § The time a thing occupies](../time.md#the-time-a-thing-occupies) | [time-events](lens-time-events.md) |
| T4 | time.md: Naming an interval: the calendar constructors | [`docs/time.md` § Naming an interval: the calendar constructors](../time.md#naming-an-interval-the-calendar-constructors) | [time-events](lens-time-events.md) |
| T5 | time.md: A context at a time: `CxTimeFn` and the monad | [`docs/time.md` § A context at a time: `CxTimeFn` and the monad](../time.md#a-context-at-a-time-cxtimefn-and-the-monad) | [time-events](lens-time-events.md) |
| T6 | time.md: Change over time: events, fluents, and inertia | [`docs/time.md` § Change over time: events, fluents, and inertia](../time.md#change-over-time-events-fluents-and-inertia) | [time-events](lens-time-events.md) |
| T7 | time.md: Where the layers meet: the calendar clock; absolute time | [`docs/time.md` § Where the layers meet](../time.md#where-the-layers-meet) | [time-events](lens-time-events.md) |
| X1 | contexts.md: The context topology (CxUniverse, the middle theories, opt-in theories) | [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology) | [contexts](lens-contexts.md) |
| X2 | contexts.md: The context topology: the time-from-context example | [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology) | [time-events](lens-time-events.md) |
| X3 | contexts.md: The context topology (CxWell, sync, middle contexts); the shipped KB is schema only; adding a context | [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology); [`docs/contexts.md` § The shipped KB is schema only](../contexts.md#the-shipped-kb-is-schema-only); [`docs/contexts.md` § Adding a context](../contexts.md#adding-a-context) | [contexts](lens-contexts.md) |
| X4 | contexts.md: Context placement of justifications | [`docs/contexts.md` § Context placement of justifications](../contexts.md#context-placement-of-justifications) | [contexts](lens-contexts.md) |
| X5 | contexts.md: ist: find or create in a context | [`docs/contexts.md` § ist: find or create in a context](../contexts.md#ist-find-or-create-in-a-context) | [contexts](lens-contexts.md) |
| X6 | contexts.md: decontextualized_predicate | [`docs/contexts.md` § decontextualized_predicate: a fact that belongs to the KB, not to one theory](../contexts.md#decontextualized_predicate-a-fact-that-belongs-to-the-kb-not-to-one-theory) | [contexts](lens-contexts.md) |
| X7 | contexts.md: eternal_predicate | [`docs/contexts.md` § eternal_predicate: a fact stated in a time slice holds in what it slices](../contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices) | [contexts](lens-contexts.md) |
| X8 | contexts.md: Context-scoped constraint checks | [`docs/contexts.md` § Context-scoped constraint checks](../contexts.md#context-scoped-constraint-checks) | [contexts](lens-contexts.md) |
| X9 | contexts.md: The consumers, and what each of them may reach | [`docs/contexts.md` § The consumers, and what each of them may reach](../contexts.md#the-consumers-and-what-each-of-them-may-reach) | [contexts](lens-contexts.md) |
| A1 | argtypes.md: Relation-wide declarations; a unary predicate carries no `arg` declaration | [`docs/argtypes.md` § Relation-wide declarations and the runtime boundary](../argtypes.md#relation-wide-declarations-and-the-runtime-boundary) | [declarations](lens-declarations.md) |
| A2 | argtypes.md: The covering constraints: typing an unbounded-arity tail | [`docs/argtypes.md` § The covering constraints: typing an unbounded-arity tail](../argtypes.md#the-covering-constraints-typing-an-unbounded-arity-tail) | [declarations](lens-declarations.md) |
| A3 | argtypes.md: Constraint and entailment readings; typing a position `thing` | [`docs/argtypes.md` § Constraint and entailment readings](../argtypes.md#constraint-and-entailment-readings); [`docs/argtypes.md` § What this is not](../argtypes.md#what-this-is-not) | [declarations](lens-declarations.md) |
| A4 | argtypes.md: An argument constraint derives; inert arguments and rules | [`docs/argtypes.md` § An argument constraint derives; `try-assert` refuses a separated argument](../argtypes.md#an-argument-constraint-derives-try-assert-refuses-a-separated-argument) | [declarations](lens-declarations.md) |
| A5 | argtypes.md: The rules that govern what is drawn | [`docs/argtypes.md` § The rules that govern what is drawn](../argtypes.md#the-rules-that-govern-what-is-drawn) | [declarations](lens-declarations.md) |
| A6 | argtypes.md: The conditional form; `argArg`; `interArgEqual`; `interArgs` | [`docs/argtypes.md` § The conditional form](../argtypes.md#the-conditional-form); [`docs/argtypes.md` § A type another argument names: `argArg`](../argtypes.md#a-type-another-argument-names-argarg); [`docs/argtypes.md` § A type conditioned on an argument value: `interArgEqual`](../argtypes.md#a-type-conditioned-on-an-argument-value-interargequal); [`docs/argtypes.md` § Suffix homogeneity: `interArgs` and `interArgAndRest`](../argtypes.md#suffix-homogeneity-interargs-and-interargandrest) | [declarations](lens-declarations.md) |
| A7 | argtypes.md: The quoted twin; what a quoted form is; scope | [`docs/argtypes.md` § The quoted twin](../argtypes.md#the-quoted-twin); [`docs/argtypes.md` § What a quoted form is](../argtypes.md#what-a-quoted-form-is); [`docs/argtypes.md` § Scope](../argtypes.md#scope) | [engine-boundary](lens-engine-boundary.md) |
| N1 | naming.md: Naming invariants: the role table and notes | [`docs/naming.md` § Naming invariants](../naming.md#naming-invariants); [`docs/naming.md` § Notes](../naming.md#notes) | [declarations](lens-declarations.md) |
| N3 | naming.md: Advice: the sentence that breaks no invariant and still means nothing | [`docs/naming.md` § Advice: the sentence that breaks no invariant and still means nothing](../naming.md#advice-the-sentence-that-breaks-no-invariant-and-still-means-nothing) | [declarations](lens-declarations.md) |
| N4 | naming.md: Reserved words | [`docs/naming.md` § Reserved words](../naming.md#reserved-words) | [rationale](lens-rationale.md) |
| N5 | naming.md: Temporaries in tests | [`docs/naming.md` § Temporaries in tests](../naming.md#temporaries-in-tests) | [declarations](lens-declarations.md) |
| I1 | inference.md: Predicate subsumption in matching; an edge's reading | [`docs/inference.md` § Predicate subsumption in matching](../inference.md#predicate-subsumption-in-matching) | [strength](lens-strength.md) |
| I2 | inference.md: A `monotonic` antecedent reads the routes held at `:monotonic` | [`docs/inference.md` § A `monotonic` antecedent reads the routes held at `:monotonic`](../inference.md#a-monotonic-antecedent-reads-the-routes-held-at-monotonic) | [strength](lens-strength.md) |
| Y1 | taxonomy.md: genl: the type hierarchy; two uses of genl | [`docs/taxonomy.md` § genl: the type hierarchy](../taxonomy.md#genl-the-type-hierarchy) | [strength](lens-strength.md) |
| Y2 | taxonomy.md: Relations and arity policy | [`docs/taxonomy.md` § Relations and arity policy](../taxonomy.md#relations-and-arity-policy) | [declarations](lens-declarations.md) |
| Y3 | taxonomy.md: The closure is not materialized (cycles refused) | [`docs/taxonomy.md` § The closure is not materialized — it is answered on demand](../taxonomy.md#the-closure-is-not-materialized--it-is-answered-on-demand) | [strength](lens-strength.md) |
| Y4 | taxonomy.md: Strength of a subsumption path | [`docs/taxonomy.md` § Strength of a subsumption path](../taxonomy.md#strength-of-a-subsumption-path) | [strength](lens-strength.md) |
| Y5 | taxonomy.md: Disjointness (sibling_disjoint, orthogonal, exceptions, the audit) | [`docs/taxonomy.md` § Disjointness](../taxonomy.md#disjointness) | [separations](lens-separations.md) |
| Y6 | taxonomy.md: Covering: a whole and the parts named against it; the three partitions of `thing` | [`docs/taxonomy.md` § Covering: a whole and the parts named against it](../taxonomy.md#covering-a-whole-and-the-parts-named-against-it) | [separations](lens-separations.md) |
| Y7 | taxonomy.md: Predicate metadata | [`docs/taxonomy.md` § Predicate metadata](../taxonomy.md#predicate-metadata) | [declarations](lens-declarations.md) |
| Y8 | taxonomy.md: The predicate meta-ontology | [`docs/taxonomy.md` § The predicate meta-ontology](../taxonomy.md#the-predicate-meta-ontology) | [declarations](lens-declarations.md) |
| Y10 | taxonomy.md: Two argument constraints; arity; checks against each other and against a rule's variables | [`docs/taxonomy.md` § Two argument constraints](../taxonomy.md#two-argument-constraints) | [declarations](lens-declarations.md) |
| Y11 | taxonomy.md: What is cached; what each constraint does in each arrival order | [`docs/taxonomy.md` § What is cached, what is not, and why](../taxonomy.md#what-is-cached-what-is-not-and-why) | [declarations](lens-declarations.md) |

### Lines that hold no OE principle

The preamble lines of each source (scope, audience, the handle convention) state no principle.

## Not a review lens

Each row stays in the sources; a lens doesn't ask it of a diff.

| Row | Principle | Source | Why not a lens |
|---|---|---|---|
| P26 | top unknowns | [`docs/oe-principles.md` § top unknowns](../oe-principles.md#top-unknowns) | a whole-KB audit report, not a diff check |
| P39 | unbounded arity for same-type lists | [`docs/oe-principles.md` § unbounded arity for same-type lists](../oe-principles.md#unbounded-arity-for-same-type-lists) | folded into the declarations lens's check 6 |
| F2 | from-prolog.md: Your capitals mean the opposite here | [`docs/from-prolog.md` § Your capitals mean the opposite here](../from-prolog.md#your-capitals-mean-the-opposite-here) | Prolog habit the engine already refuses |
| F3 | from-prolog.md: What your habits will do here | [`docs/from-prolog.md` § What your habits will do here](../from-prolog.md#what-your-habits-will-do-here) | Prolog habit the engine already ignores |
| F1 | from-prolog.md: Word for word | [`docs/from-prolog.md` § Word for word](../from-prolog.md#word-for-word) | Prolog habit the engine already handles |
| F4 | from-prolog.md: Negation | [`docs/from-prolog.md` § Negation](../from-prolog.md#negation) | Prolog habit the engine already handles |
| F5 | from-prolog.md: Rules | [`docs/from-prolog.md` § Rules](../from-prolog.md#rules) | Prolog habit the engine already handles |
| F6 | from-prolog.md: What you keep; what you lose; what you gain | [`docs/from-prolog.md` § What you keep](../from-prolog.md#what-you-keep); [`docs/from-prolog.md` § What you lose](../from-prolog.md#what-you-lose); [`docs/from-prolog.md` § What you gain](../from-prolog.md#what-you-gain) | Prolog habit the engine already handles |
| N2 | naming.md: Enforcement: every literal, and the arity biconditional | [`docs/naming.md` § Enforcement: every literal, and the arity biconditional](../naming.md#enforcement-every-literal-and-the-arity-biconditional) | CI refuses it (`invariant_sweep_test`), so an author checks it before the first draft |
| Y9 | taxonomy.md: Well-formedness | [`docs/taxonomy.md` § Well-formedness (`vaelii.impl.wff`)](../taxonomy.md#well-formedness-vaeliiimplwff) | CI refuses it (`invariant_sweep_test`), so an author checks it before the first draft |
| B09 | a shared band type keeps its genl edge in the shared layer | this document | its contexts merged into CxUniverse in v0.26.0, so no band contexts remain to check |
| B10 | each context states only what it alone sees | this document | its member contexts merged into CxUniverse in v0.26.0, so no band contexts remain to check |
