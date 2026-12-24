# Inference and truth maintenance

- **Covers:** how a rule fires forward and backward — direction, the forward agenda, the two
  backward chainers (`prove` and the node engine), predicate subsumption, query planning, and
  the `ask` prover registry.
- **Not here:** resumable, resource-bounded search → [anytime.md](anytime.md); belief
  maintenance, defeat classes and contradiction resolution → [nmtms.md](nmtms.md); this
  same machinery named in Prolog's and Datalog's vocabulary → [from-prolog.md](from-prolog.md).
- **Assumes:** sentex, context, `genl`, JTMS → [glossary.md](glossary.md).

`vaelii.impl.rules`, `vaelii.impl.resolution`, `vaelii.impl.jtms`, the forward chainer in
`vaelii.impl.chain`, and the fixpoint that follows it in `vaelii.impl.settle`.

For this machinery as worked, verified examples rather than prose, see the `/reasoning`
browser page ([web.md](web.md)) — each card runs a real query against the shipped
ontology, and a change to the KB that alters a card's answer fails
[`examples_test.clj`](../test/vaelii/examples_test.clj).

## Rules are sentexes

A rule's sentence is an implication `(implies (and <ante> ...) <conseq>)`, in a
context — an ordinary sentex, so it gets a handle, TMS support, and retraction
for free (its handle is the informant of every justification it licenses, and a
justification is valid only while its rule is believed, so retracting the rule sweeps
them). Rules must be **range-restricted**: every
consequent variable appears in an antecedent, so a fired consequent is ground.

A rule is polycanonicalized when what it says is not about one rule, and there are
**two causes**: a conjunctive consequent splits per conjunct (`rules/expand-consequent`)
and a disjunctive antecedent distributes per alternative (`rules/expand-antecedent`), the
product alternatives-outermost. `assert` and `assert-rule` return the **vector** of
handles whenever the expansion produced more than one. See
[canonicalization.md](canonicalization.md#polycanonicalization-one-rule-written-several-stored).

A rule that concludes a **rule** is a *generator*: its firing stores the rule it
concludes rather than a fact, and range restriction is asked one level in. See
[generators.md](generators.md).

## Rule direction (virtual predicates)

By default a rule is used **backward only**: forward chaining materializes a conclusion
per match, which is intractable on a large KB, so a rule forward-chains only when the
author asks for it. Wrap a rule to change that — these `set/*Rule` virtual predicates are
interpreted on assert, not stored as facts:

| Wrapper | Forward-chained? | Used in backward? |
|---------|------------------|-------------------|
| `set/forwardRule`  | yes | yes |
| `set/backwardRule` | no  | yes |
| `set/forwardOnlyRule` | yes | no |
| `set/lazyForwardRule` | no; a forward join proves its conclusion | yes |
| `set/inertRule`    | no  | no (documentation) |
| (bare `implies`)   | no  | yes |

`set/forwardRule` **adds** forward chaining rather than replacing the backward use, so a
forward rule also answers backward goals (its engines are `#{:forward :backward}`, and
`rules/backward-sentex?` reads `:backward` among them). Moving a rule to forward is therefore adding the wrapper alone — no backward use it
had is taken away. A **generator** (a rule concluding a rule, [generators.md](generators.md))
is the one shape that defaults to forward even bare: it generates a rule by firing forward and
no backward goal asks for a rule.

`set/forwardOnlyRule` is the fourth direction: it forward-chains but is **never** used in
backward proof (engines `#{:forward}`, `rules/backward-sentex?` false). Tests use it to exercise
forward chaining in isolation, and **the shipped ontology uses it once**: `core.txt`'s
`(commutative ?p) ∧ (predicate ?p) ∧ (arity ?p 2) ⇒ (symmetric ?p)` bridge, whose
backward use would pose its own antecedent as a goal. Every other ontology rule that materializes is
`set/forwardRule`, which stays backward-usable too.

Direction is not an indexing choice: **every** rule is registered under all of its
antecedent predicates *and* its consequent predicate, whatever its direction
(`special/index-rule-sentex`, [indexing.md](indexing.md)). What the wrapper decides is
which chainer will *use* what the index already holds.

**An inert rule is documentation with a handle, and indexing it is the point.** It is
believed like any other rule and posted under all of its predicates, so it is findable
by its terms and readable in the browser; what it never does is fire. That is how a
rule the engine does *not* execute is still written down where a reader looks for it —
`core.txt`'s rules equating `commutative` with `(commutativeInArgAndRest ?p 1)`, a
relationship the taxonomy's commuting table implements in code
([taxonomy.md](taxonomy.md)). Two consequences follow: an inert rule is the one
rule shape whose *antecedent* predicate may be a **variable**, exempt from the
`:not-indexable` refusal because a rule that runs in neither engine claims nothing the
index has to honour (a variable *consequent* functor is allowed for every rule, filed
under the catch-all bucket `protocols/var-consequent-key`); and it is
**not** the same inertness as `core/assert-inert`, which stores a sentex that is never
a premise and so never believed at all ([solving.md](solving.md)). One is a believed
rule that does not fire; the other is a sentex nothing believes. `assert-inert` refuses
a rule outright, so the two cannot be confused in a stored KB.

`assert-rule` also accepts `{:direction :forward|:backward|:inert|:both}` (default
`:backward`; a generator defaults to `:forward`) — and so does `assert`, as the
programmatic spelling of the `set/*Rule` wrappers. The record holds the engines the
direction names (`:engines`), never the keyword
([storage.md](storage.md#the-sentex-records--literalsentex-and-rulesentex)).

Re-asserting an α-equivalent rule dedups to the one stored handle, and its
`:engines` / `:defeasible` / `:strength` slots resolve from **content**, not arrival
order, reaching the justifications already recorded. To *remove* a direction or
defeasibility a rule has acquired, retract it and re-assert the narrower spelling.
[canonicalization.md](canonicalization.md#rule-wrappers-become-fields).

### A lazy-forward rule

`set/lazyForwardRule` stores a rule with engines `#{:backward :lazy}`. Backward proof
uses it as it uses a backward rule, and forward chaining fires it on no datum, so it
stores no conclusion. A forward rule's antecedent on the functor a lazy-forward rule
concludes is proved inside the join (`chain/solve-lazy`): the lazy rule's variables are
renamed apart, its antecedents are joined under the bindings its consequent takes from
the literal, and each row's conclusion is unified back into the join. The row carries
the lazy rule's handle and the handles its join read, so the firing's justification rests
on them, and retracting any of them withdraws the conclusion through the JTMS. A
backward rule's conclusion is not read by a forward join. Cyc's `backchainRequired` is
the analogue of the marking.

A positive `rewriteOf` lazy head is compared after public representative normalization
after its raw body inputs are bound. The firing also retains the actual normalization
supports and the grounded raw head it read, without materializing an equation. Its
proof-local reader counterguards detect a changed endpoint, including a private rival;
the rule/body supports and ordinary lazy-rule validity checks remain required.
An exact certified head uses those counterguards rather than a fact-only re-query,
which cannot establish an unmaterialized lazy conclusion.

A datum on a lazy rule's antecedent predicate owes a re-join to each rule whose join
proves what the lazy rule concludes (`chain/lazy-readers`), by the route a computed
antecedent's source takes (`chain/owe-computed-rejoins`), keeping past the lazy
antecedent the rows that rest on an owing positive datum. A chaining run reads the record
of each such rule once, however many of its datums owe the rule a re-join
(`record_fetch_cost_test/a-run-reads-each-reader-of-a-lazy-conclusion-once`). A join
state resting on no owing datum proves the lazy literal from those datums alone
(`chain/delta-lazy-rows`): each is matched at each of the lazy rule's antecedents, and the
others are joined from there. The re-join reads each owing datum's record once
(`chain/delta-facts`), whatever the number of join states and lazy rules it proves the
literal for
(`record_fetch_cost_test/a-lazy-reader-s-batch-re-join-reads-each-owing-membership-once`).
A lazy rule with an antecedent the matcher does not answer alone, or a datum read
in another argument order, is joined in full instead. The re-joins are owed per
settle: a write outside a batch runs them at the end of its own chaining run, and inside
a `with-deferred-settle` batch they collect in `chain/*batch-rejoins*` and the closing
settle runs each owed rule once (`chain/run-batch-rejoins`). A restore replays a batch's
frames the same way: they collect in `oplog/*replay-batch*` under the batch id each frame
records, and the batch's `:settle` frame runs them. A batch that throws leaves them unrun,
as it leaves its settle, and the next batch's frames start an empty map. The
`lazy-reader-load` perf check holds the per-membership cost of a one-settle load flat,
and `lazy-reader-rejoin-outside-a-batch` the cost of one membership written alone. A
lazy rule's own arrival, or a re-assert that adds `:lazy` to a backward rule, re-joins
the same readers. A membership that moves `(nonempty C)` re-joins the forward readers of
a lazy rule reading `nonempty` over the moved types alone, each variable the reader's
literal puts at the `nonempty` argument bound to each type
(`chain/rejoin-lazy-readers-over-types`), and the
`nonempty-lazy-reader-beside-unrelated-membership` perf check holds that cost flat.

- `chain/delta-lazy-rows` starts from the owing datums at the lazy literal alone. A
  reader whose plan joins another antecedent before the lazy literal joins that
  antecedent's whole extent on each write that owes the reader a re-join
  (`chain/run-owed-rejoin`), so the cost of that write grows with the extent.
  `core.txt`'s `(commutative ?p) ∧ (predicate ?p) ∧ (arity ?p 2) ⇒ (symmetric ?p)` is
  such a reader when its plan joins `commutative` or `predicate` before the lazy
  `(arity ?p 2)`.
- A lazy rule is not offered to the join of its own antecedents (`chain/*lazy-solving*`),
  so a recursive lazy-forward rule answers one level deep in a forward join.
- A lazy rule with an `unknown`, aggregate, `different` or closed-extent antecedent, or
  with an `exceptWhen`, is not offered: the join decides none of those. A firing resting
  on a lazy rule that is not offered is blocked (`chain/lazy-firing-blocked?`), and an
  `exceptWhen` arriving on the rule or leaving it re-joins the rule's readers
  (`settle/rechain-exception-rules`), so a reader believes the same in either order.
- The literal's functor must be the lazy rule's consequent functor. A lazy rule
  concluding a sub-predicate does not answer a literal on its `genl`.
- A rule concluding the predicate that a lazy rule on the literal's functor reads takes
  the matcher alone for that literal, as `walks-its-own-conclusion?` does for a walk. The
  forward class rule `(arity ?r 2) ⇒ (binary ?r)` beside its lazy converse `(binary ?r) ⇒
  (arity ?r 2)` therefore runs no cycle ([generators.md](generators.md)). A rule concluding
  a predicate below the one the lazy rule reads joins the literal, and its firing places
  nothing in a placement context whose `genls` of the concluded predicate hold the read one
  (`chain/converse-lazy-reading?`); its justification is blocked there
  (`chain/lazy-firing-blocked?`).
- A firing that proves a lazy literal and concludes a membership `(C x)` beside a matched
  fact `(T x)` places nothing in a placement context whose `genls` of `T` holds `C`
  (`chain/unrestated-placements`), since that context's taxonomy holds the conclusion from
  that fact. `core.txt`'s `(arity ?r ?n) ⇒ (fixed_arity ?r)` and `at_least_*` rules draw
  such a firing for every relation its exact-arity class declares. Inside a
  `with-deferred-settle` batch, a firing with a placement context whose `T` is below no
  `C` yet places nothing either and owes its rule a re-join at the batch's settle, so the
  batch's whole taxonomy decides every such firing in any arrival order. Outside a batch,
  an edge arriving in a later write blocks the placed firing's justification
  (`chain/lazy-firing-blocked?`), and the sweep removes the conclusion. The sweep records
  the firing as a refusal, and a re-join of the reader releases it only once
  `lazy-firing-blocked?` stops holding (`chain/refusal-state`).
- A `genl` edge arriving, departing or moving in belief queues `:all-rejoin` the forward
  readers whose placement it moves (`special/lazy-guard-readers`): one concluding on a
  predicate at or below the edge's lower end beside a lazy rule reading a predicate at or
  above its upper end, and one concluding a membership at or above its upper end beside
  a type at or below its lower end that holds a stored fact and sits at or below a
  predicate the reader or its lazy rules read without the edge. The settle blocks a
  firing the edge turns into a converse reading or a membership its taxonomy holds, and
  re-joins each such reader in full, so a firing an edge withheld is placed once the edge
  departs. The `genl-edge-beside-lazy-reader-members` perf check holds the cost of an
  edge that moves no reader flat in the lazy rule's extent.
- `edit-records!` refuses a direction onto or off `:lazy-forward`.

### A rule that stores one justification per conclusion

`(set/oneJustificationRule <rule>)` adds `:one-justification` to the rule's `:engines`,
beside its direction wrapper's, and the rule-extent index files the rule under it
(`special/one-justification-rules`). Such a rule is a **tagged rule**. A forward firing of
a tagged rule places nothing when a stored justification of the same rule for the same
conclusion covers it (`chain/covers?`, `chain/covering-justification`). The conclusion is
stored at the firing's placement context, or at a `genlCx` ancestor of it where the
conclusion is held at every reader (`res/held-everywhere?`). A covering justification
meets four conditions:

- the stored justification is valid: `jtms/justification-confers` answers its class;
- the context it concludes at reads no `:guard`, `:blocked` or `:void` verdict on it
  (`exc/justification-verdicts`): a justification under a guard defeat in force there
  (docs/naf.md) stays stored and covers no firing;
- it outranks the firing: it confers a higher class, or the same class with a content key
  at or below the firing's;
- each of its antecedents outside the firing's is held at every reader
  (`res/held-everywhere?`): IN, and no placed `defeat` or `except` hides it anywhere.

A firing's content key (`chain/firing-key`) is the `[sentence context]` of each
antecedent other than the rule, greatest first under `nm/compare-form`. A firing that
outranks a stored one replaces it: `chain/drop-outranked-firings!` drops each stored
justification of the rule for the conclusion that the new one covers. A justification
under a `:guard`, `:blocked` or `:void` verdict at the conclusion's context drops none
(`exc/justification-verdicts`, `chain/best-justification`). Among the rule's
justifications no such verdict hides, a conclusion holds the one of highest class and,
within that class, of lowest content key. A justification under a guard defeat therefore
stays stored beside the believed one, which can be the higher content key. A
justification stored while a defeat or an `except` held two readers apart stays when the
split ends, so a conclusion can hold more than one. The belief check below also keeps more
than one.

Each placement of a tagged rule's firing owes the settle a drop at its conclusion
(`chain/note-owed-drop!`, the `:owed-drops` queue). A `defeat` sentex stored, removed or
relabelled owes a drop at its target for each tagged rule whose firing concludes it
(`special/recheck-defeat-target`), since the move can lift a guard verdict on it. The settle
makes the owed drops in the content order of the conclusions (`chain/run-owed-drops!`), at
its start and in each pass.
The start comes before the settle decides whether it owes a pass, so an owed tagged-rule
drop does not stop a settle that owes nothing from skipping its passes. A preserving-witness
entry in the same queue does prevent the skip while `chain/*drop-preserving-witnesses?*` is
true, because a pass clears it. The conclusion's
highest-ranked justification drops each justification of the rule it covers, at the
conclusion and at the same sentence stored at a context below the conclusion's
(`chain/lower-conclusions`). The lower drops need the conclusion held at every reader, as
the cover does. A drop the belief check refuses stays owed, and each settle tries it
again. A throw during the owed drops leaves the drop it interrupted and each later one
owed. A write a throw can take back makes no drop (`chain/*drop-covered?*`): an `assert`,
`edit!`'s adds, a bounded `retract!`'s suspend phase and a `preview`. Each drop stays owed
for the settle that follows the last point the write can refuse at:
`core/make-owed-drops!` after an `assert`'s settle and write check, `edit!`'s committed
phase and `retract!`'s teardown. A rollback puts the owed set back
([preview.md](preview.md#what-the-rollback-restores-and-what-it-does-not)) and finds each
justification a drop covers at the handle it had.
`recover` owes a drop at every conclusion of a tagged rule
(`chain/owe-tagged-drops!`), and a reasoning image carries the queue.

The belief check in `drop-outranked-firings!` drops nothing unless the conclusion stays
believed on the new justification alone, which `jtms/grounded-in-region` answers with the
conclusion's other justifications read as invalid. A new justification can rest on its
own conclusion through another tagged rule's conclusion: two combined kinds of the same
parts each satisfy both antecedents of the other's rule. Dropping the justifications over
the parts would leave each conclusion resting on the other alone, and both go OUT
(`intersection_test`'s `two-tagged-conclusions-over-each-other-stay-believed`).

A drop that removes justifications tries the drop again at each conclusion a removed
justification rested on, with that conclusion's highest-ranked stored justification
(`chain/drop-outranked-and-retry!`). The belief check can have refused the drop there
because the removed justification closed a cycle through the conclusion. CxUniverse holds
such a cycle for a quoted sentence: in content order, `closed_predication` first rests on
a justification over `closed_literal`, and a later firing over `declined_rule_macro` alone
removes it (`intersection_test`'s
`a-drop-refused-over-a-cycle-is-made-once-the-other-conclusion-drops-the-cycle`,
`late_route_test`'s `the-starter-in-authored-and-content-order-holds-the-same-justifications`).
A premise or an untagged firing that gives the other conclusion support lets the next
settle make the drop (`intersection_test`'s
`a-refused-drop-is-made-once-a-premise-grounds-the-other-conclusion`). When the
highest-ranked justifications of two conclusions rest on each other, the conclusion whose
drop comes second also keeps a justification that does not rest on the other. Which of the
two holds more than one justification then depends on arrival order, and their belief is
the same in every arrival order.

The check runs at two points. `place-conseq` runs it per firing, before the refusal check
(`chain/refusal-reason`): a covered firing places nothing whatever that check answers, and
the re-ask below joins it again once the cover ends. `fire-rules-for` runs it
once per trigger before the join (`chain/trigger-covered?`), when the consequent is
ground under the trigger's bindings and no `except` is stored. The check reads the
conclusion at the rule's context, the trigger's, and their ancestors. A justification
there that covers a firing over the trigger alone covers every firing the trigger can
make: that firing's class bounds theirs from above, and its content key bounds theirs
from below. Every placement context sees
both contexts, so the trigger check holds the conclusion there to `res/held-everywhere?`
as well. A join's states are placed by class and then by content key
(`chain/strongest-first`), so the first placement covers most of the rest. A firing
placed below a covering conclusion stores no justification in any arrival order
(`intersection_test`'s `a-firing-below-a-covering-conclusion-is-stored-in-no-arrival-order`).

A withheld firing is found again when the stored justification stops covering it.
`settle` asks the rule again for the conclusion (`chain/reask!`, the consequent bound to
the conclusion) when the stored justification:

- goes OUT or loses a class through an antecedent (`jtms/touched-down`);
- rests on a handle a placed defeat moved at its own context, or on the target of a
  defeat stored, removed or relabelled (`special/recheck-defeat-target`);
- rests on a handle an `except` arrived for or left (`special/recheck-except`);
- concludes a handle a defeat or an `except` targets, since a conclusion it hides at a
  reader covers no firing placed below it;
- is removed: `integrate/apply-removals!`, `core/retract-storage!` and
  `chain/drop-stale-preserving-firings!` read the record before deleting it and queue
  `special/note-removed-firings!`;
- is newly blocked.

A datum whose class rose (`jtms/touched-up`) fires the tagged rules over it again
(`chain/reask-raised!`), so a withheld firing it raises above the stored one replaces it.
The re-asks queue on `:except-moves`' `:reask` and `settle/reask-seeds` drains them,
reading each `[handle class]` move once a settle. A re-ask joins under one conclusion's
bindings, so it can find a firing that matched no stored fact and no closure link. Such a
firing rests on provers alone, and no trigger makes it: CxUniverse's provers answer
`closed_expression` and `predication` for any quoted sentence. The re-ask places such a
firing only when the rule's unbound join finds a firing of that kind under the same
bindings (`intersection_test`'s `a-re-ask-places-no-firing-that-rests-on-provers-alone`).

A reader believes what it believes under the unwrapped rule, at the same class:
`intersection_test`'s `a-tagged-rule-reads-as-the-untagged-rule-at-every-reader`
compares the two at three readers in sampled orders and after a retraction.
CxUniverse's intersection generator wraps the membership rule it generates, since a
thing stated in k subtypes of each part matches that rule over k² pairs. The
`tagged-rule-over-typed-terms` perf check holds a membership's cost flat from 2 to 16
subtypes per part, measured 0.93x; the unwrapped rule measured 2.48x there.

## Forward chaining

Semi-naive fixpoint (`chain/chain`), with **one agenda for every forward rule,
strict and defeasible alike**. A newly asserted **fact** fires rules keyed
by its predicate *and its supertypes* (specificity); a newly asserted **rule** is
joined over existing facts. Each full match records a `Justification` (including
the rule handle) and places the consequent in its placement contexts (see
[contexts.md](contexts.md)), at the firing rule's own **strength**: `:monotonic` for a
strict rule (one without `set/defaultRule`) — which adds no defeasibility, so the
conclusion is capped at its weakest antecedent — or `:default` when the rule is
defeasible. `rule-fields-of` reads that off the record's
`:defeasible` field, the same authority `:engines` is read from — a rule needs no
index entry to know how it fires.

**One agenda serves both strict and defeasible rules; there is no separate defaults
phase.** [why](defenses.md#there-is-no-separate-defaults-phase) A default conclusion
is placed *unconditionally*, and whether it survives is decided later by `settle` from
recomputed belief: the default conclusion lands on the agenda and triggers strict
rules like any other new datum, so a **strict consequence of a default conclusion**
still gets derived. A default rule's truncation reaches the run's `:truncated?` flag on
the same path as any other rule's.

**Connected conjunctive antecedents.** Antecedents that share a variable **join** —
a binding from one match is carried into the next. The starter leans on this:
`(implies (and (parentOf ?x ?y) (parentOf ?y ?z)) (grandparentOf ?x ?z))` joins on
`?y`; a transitive `locatedIn` plus `(implies (and (tangiblePartOf ?part ?whole) (locatedIn
?whole ?place)) (locatedIn ?part ?place))` puts a part wherever its whole is; and
`(implies (and (owns ?p ?whole) (tangiblePartOf ?part ?whole)) (owns ?p ?part))` propagates
ownership to a whole's parts (its placement is context-sensitive — see
[contexts.md](contexts.md)). The `vaelii.world-fables` stories derive their morals the
same way — a 2- or 3-antecedent join over the tale's facts.

**Antecedents nothing stored.** Two kinds of antecedent are satisfied by content that
has no handle to be an antecedent *of*: a relation a constraint network entails
([qcn.md](qcn.md)) and a claim argument-position preservation licenses
([inherit.md](inherit.md)). Both are answered the same way, in `chain/join-antecedent`
and beside the ordinary matcher rather than in place of it: the join contributes the
handles the answer was **read from**, so the firing's justification names them, the
conclusion is withdrawn when any of them goes, and placement sees where they live.
Both also need a trigger the predicate-keyed index cannot give — the arriving sentence
need not unify with the antecedent it enabled — so both re-join their rules in full and
drop them from the trigger set. The deferred (evaluable) path does neither and correctly
does not try: `(lessThan 1 2)` is a function of the bindings, where an entailed or
inherited claim is a function of what is stored.

**A fact read in another argument order names the mark that licenses the order.** The
matcher reads a stored fact in every arrangement its own functor's permuting marks allow
(`symmetric`, `commutative`, `commutativeInArgs`, `commutativeInArgAndRest`), so
`(noted ?x ?y) ⇐ (pr ?x ?y)` fires `(noted Bb Aa)` over the stored `(pr Aa Bb)` while
`(symmetric pr)` holds. That firing holds only while a mark does, so the join, the
trigger and a rete run each compare the instantiated antecedent's arguments with the
stored fact's (`chain/read-marks`), and where they differ the justification names the
mark statements that license the rearrangement (`inherit/permuted-read-supports`). A
compound below the literal read in another order adds its own functor's statements, one
set per compound, to each alternative. Each
minimal set of statements that licenses it is its own justification: a binary fact under
both `symmetric` and `commutative` is read backwards by either, and the firing survives
retracting one of them. The statement named is the CxUniverse copy the engine lifts
every permuting mark into
([contexts.md](contexts.md#where-a-relation-property-is-read-from)), which stands while
any statement does, and where no copy is believed, each statement no other covers. It
joins the justification and not the placement: the firing is placed by the rule and the
facts it matched (`chain/placement-antecedents`), because the store reads the mark from
every context, and a context that sees no statement of it places the firing where it
places one over a fact stored in the order the rule reads
([contexts.md](contexts.md#cxuniverse-is-the-implicit-root)). The mark costs a firing no
index read, since the statements come off the taxonomy's supporter sets (`firing_cost_test`'s symmetric-trigger workload). The comparison runs
only for an antecedent whose sub-predicate closure carries a permuting mark
(`chain/permuting-antecedent?`), and at a trigger only for a fact whose own predicate
carries one, so a KB with no such mark pays two empty-table reads per antecedent.

**Termination.** A function-free rule set terminates on the data. Re-deriving an existing
sentex only adds a justification and never re-enqueues it, and finitely many constants
admit finitely many sentences, so a cyclic rule set or a chain of any length runs to its
fixpoint: a 400-link chain through one recursive rule derives all 400 conclusions
(`chaining_contracts_test`). A rule that builds terms does not terminate on the data.
`(implies (num ?x) (num (SuccFn ?x)))` mints a new constant per firing
([nat.md](nat.md#derivation-path)), and a recursive head existential mints a new witness
per firing ([skolem.md](skolem.md#termination)).

The **term-nesting bound** `:max-term-depth` (`chain/default-chain-opts`, 8) ends that
recursion. A term's nesting is 0 for an atom, one more than its deepest argument for a
compound, and for a reified constant the nesting of the expression its `natFormula` names.
A constant met again inside its own expression, which two merged formulas can make, counts 1
there, so the measure ends on a cycle.
A sentence's nesting is the deepest among its literals' arguments, so a wrapper (`not`,
`ist`, a rule) adds no level. A firing is not placed when its conclusion nests deeper than
the bound **and** deeper than every term the firing rests on: the matched facts, the
binding values and the ground terms the rule writes (`chain/term-cut?`). The run returns
`:term-cut`, the number of firings the bound refused, and logs it at `:info`.

- A rule that passes an asserted term through is never cut, however deep the term.
- With finitely many function symbols and constants, every fixpoint under the bound is
  finite.
- The cut is a function of the firing's content, the `natFormula` of each constant it
  names and the bound, so it is order independent and local. Each firing reads the
  formulas stored when it fires. No record of a cut firing is kept: no later write under
  the same bound can place it, and a `forward-chain` with a larger bound joins from every
  believed sentex and places it.
- An equality merge that changes a constant's `natFormula` after a firing over it was cut
  does not re-ask that firing unless the merge restates a fact the firing rests on
  ([equality.md](equality.md#what-a-merge-does)).
- The bound reads nesting and nothing else. A computed antecedent that binds a new number
  per firing concludes a new sentence at nesting 0 each time, and no default ends that
  run; the caller's bound does ([Stopping a run](#stopping-a-run)).
- `{:max-term-depth nil}` turns the bound off.

`:max-term-depth` is the only bound a run takes by default (`chain/default-chain-opts`).
`:max-derivations` caps the conclusions and minted writes one run makes, and is a caller's
bound ([Stopping a run](#stopping-a-run)). `:max-depth` bounds derivation depth (`1 + max`
antecedent depth, held by the TMS: [nmtms.md](nmtms.md#derivation-depth)). A firing past
`:max-depth` places nothing and the run goes on; the run returns `:truncated? true` with no
`:bound` and logs a `:warn`.

**A write's three bounds reach the runs the write starts, its own settle's re-chain
included.** `chain/call-with-stop` holds them in force (`chain/*bounds*`), and a run takes
each bound its own options do not name from there. The closure a write derives is
therefore the same whether a fact or the `genlCx` edge that shows it a rule arrives last
(`chaining_contracts_test`). A rollback and a settle that closes a call
(`chain/call-unbounded`), `forward-chain`'s included, drop `:max-derivations` and run under
the call's `:max-depth` and `:max-term-depth`, which decide the closure a run derives and
not when it stops. `assert-many`'s closing settle takes the call's `:max-depth` and
`:max-term-depth` and not its `:max-derivations`, the way it takes no `:max-ms`. A user's
`with-deferred-settle` block and `bulk-assert-facts!` re-chain at their closing settle
under the default bounds, and their `:settle` oplog frame records no bounds, so a replay
re-derives at the defaults too.

**A write a firing makes is chained by the run that fired it.** A firing that mints the
constant of a reifiable NAT ([nat.md](nat.md#derivation-path)) or a skolem witness
([skolem.md](skolem.md)) asserts the mint's sentences, and each of those asserts hands
its seeds to `chain/chain-all`. Inside a run over the same store, `chain-all` queues them
for that run (`chain/*run-queue*`) and starts none; `chain` takes them onto its agenda
after the datum whose firing wrote them, ahead of that datum's conclusions, less any a
refused write took back. A run therefore starts no run inside itself: its bounds and a
caller's bound reach every firing a mint leads to, `:max-derivations` counts the seeds
the run takes this way beside the conclusions it places, a line of mints grows the agenda
rather than the stack, and `chain-stats` counts the one run.

<a id="a-firing-that-restates-its-antecedent"></a>
**A firing whose conclusion is one of the facts it matched places nothing**
(`chain/restates-an-antecedent?`). A rule concluding a type its own antecedents read
through `genl` draws such firings: `(implies (and (aspatial ?x) (atemporal ?x))
(nowhere_never ?x))` matches a stored `(nowhere_never X)` at both positions. Every
placement context sees the matched fact, and a justification holding its own conclusion
among its antecedents never brings that conclusion IN and confers no class above the
fact's. `derive-conclusion` drops the conclusion before placement, and `fire-rules-for`
skips the join when the trigger binding alone fixes the conclusion to the arriving
datum. The drop leaves the sentexes and the belief the same; what it saves on the
starter and the test-world is
[measured](defenses.md#a-firing-that-restates-an-antecedent-places-nothing)
(`starter_test/no-stored-justification-holds-its-own-conclusion-among-its-antecedents`).
The comparison is on the substituted sentence, so a symmetric conclusion spelled as the
matched fact's mirror is not dropped.

### Stopping a run

A caller bounds a chaining call with three options: `:max-ms`, wall-clock milliseconds
from the call; `:stop?`, a function of no arguments whose truthy answer ends the call,
asked at most every `:progress-every-ms` (250 by default); and `:max-derivations`. A run
whose stop rolls the write back ends once it has made more conclusions than
`:max-derivations`, so a write whose closure holds exactly that many stores it. A run
that keeps what it placed ends once it has made that many. The
bound is in force for every run the call starts (`chain/call-with-stop`, which binds
`chain/*stop*`), a mint's own asserts included. A run reads `:max-ms` and `:stop?` at
three points:

- the agenda loop, before each datum;
- each firing, before its conclusion is placed (`derive-conclusion`);
- each join that enumerates firings, before each row it pulls, on every pass over the
  partial rows (`planned-join`), so a prover a computed antecedent asks is asked no more
  once the bound is reached.

A join that tests a condition is not cut: an `exceptWhen` guard and `why-not` join
through `solve-rule`. Once reached, the bound stays reached.

**A write the bound ends is rolled back.** `assert`, `try-assert`, `assert-rule`, the adds
of `edit!` and `edit-with-consequences!`, and a bounded `retract!`'s suspend phase run their
chaining inside `chain/*rollback-scope*`, where a run that reaches the bound throws
`:interrupted`, with `:bound` naming `:max-ms`, `:stop?` or `:max-derivations`. The throw
takes the path every refusal takes (`undoing-refusal`, `edit!`'s batch rollback, the path
a shutdown-stopped write takes): the audited premises are retracted, their consequences
torn down, and the ledgers and the refusal record put back, so the store and belief are as
the write found them, the handle counter aside. A throw from `:on-progress` takes the same
rollback. The interrupt is the caller's own cancel and not a judgement on the content, and
the same write with a larger bound or none stores what it would have stored.

- `assert-many` takes the bound for the whole call. It reads the bound and the heap mark
  before each sentence (`chain/check-stop!`), since under `:chain? false` an assert runs no
  agenda loop to read them. The sentence in flight is rolled back,
  the sentences before it keep their whole closure, the closing settle runs, and the call
  throws `:interrupted` with `:stored`, their handles. A write under
  `*bulk-load?*` is audited and rolled back as one outside it is.
- `bulk-assert-facts!` chains nothing, so it reads the bound and the heap mark before
  each fact (`chain/check-stop!`). On a stop the facts before it stay, the closing settle
  runs, and the call throws `:interrupted` with `:stored`, as `assert-many` does.
- `edit!` honours the bound until its first deletion. Under a bound, after the adds and
  the removals' refusals, it suspends the removed premises and settles, as `retract!` does
  below, and a stop there rolls the whole batch back (`:in :remove`). The bound is read
  once more after that settle (`chain/check-stop!`), so a stop asked while nothing chained
  rolls the batch back too. Past that point the batch is committed, as it is against a
  shutdown, and the deletions and the settle run unbounded.
- `forward-chain` takes `:on-stop`. Under `:rollback`, the default, it runs inside
  `chain/*rollback-scope*` as a write does: a run that `:max-ms`, `:stop?`,
  `:max-derivations` or an `:on-progress` throw ends throws `:interrupted` (`:bound
  :on-progress` for the throw, which is the cause). The premise audit reaches only the
  premises the run writes (a mint's projection) and the rule slots a re-asserted rule
  rewrites, so the rollback also takes a mark when the call starts (`entry/*write-mark*`)
  and removes every justification and then every sentex stored above it, newest first,
  before the settle. Under `:keep` the run keeps what it placed, is settled, and returns
  `:truncated? true` with `:bound` naming `:max-ms`, `:stop?` or `:max-derivations`; an
  `:on-progress` throw is rethrown after the settle. A kept run is incomplete. Under
  `:default` rules it can leave a conclusion believed whose defeater the run did not
  derive, and the conclusion stays believed until a complete run derives the defeater. A later `forward-chain` with no bound joins from
  every believed sentex and completes the closure. The catalog loader, the browser's chain
  job and the generator pass `:keep`.
- `retract!` honours the bound until its first deletion. Under a bound it first suspends
  the premise, as `preview` does (`jtms/suspend-premise`), and settles as a write settles,
  so the re-chain the removal releases runs before any record is deleted, and reads the
  bound once more after that settle. A stop there restores the premise and removes every
  record above the call's mark, and the rollback's settle re-chains what the first settle
  swept, as a write's rollback does. The teardown
  then deletes the records and settles, unbounded. With no bound, `retract!` deletes and
  settles once. Belief after the call is the same either way; the handles differ for a
  conclusion the release re-derives, which keeps its record under a bound and comes back
  at a new handle without one.
- `settle-record-edits!` honours the bound in its chain and re-chain steps only. A stop
  there removes what those steps created and throws `:interrupted`. The record edits it
  settles are already applied and stay; a second call over the same `:seeds` runs the
  steps again ([storage.md](storage.md#editing-the-records-of-a-kb-without-belief)).

A bound limits a call's new work only. A write's rollback, and a settle that closes a call
after the bound ended its run, run unbounded (`chain/call-unbounded`). A rollback's settle
re-chains what the rolled-back write had swept, and any re-chain still owed to a write the
call keeps (an earlier sentence of `assert-many`). A closing settle re-chains what the
writes the call keeps are owed. Either settle stopped part-way would leave a store that
matches neither the state before the call nor the state after it.

**A preview's rollback is the exception.** `preview` runs its rollback's settle under the
batch's `:max-derivations` and the caller's `:rollback-max-ms`, because that settle can
re-derive the cascade the batch set off rather than undo it
([preview.md](preview.md#cost)). The audit and the record removal run outside the bound,
so a cut rollback holds no record the batch wrote. A cut answers `:rollback-truncated`
with `:bounded? true`, and the re-checks the settle did not finish wait on the queue for
the next settle. A rollback that throws while putting the batch back refuses the preview
(`:rollback-failed`).

A logged write that the bound interrupted marks the operation log unusable, as a
shutdown-stopped write does, and a logged frame holds the call without its bound
(`core/unbounded-args`), since a frame describes a write that completed. The daemon holds a
chaining write to `VAELII_MAX_WRITE_MS` once an operator sets it
([operations.md](operations.md#operator)).

**A run over a nearly full heap stops.** A collection that leaves the old generation over
92% sets `caches/heap-critical?`, through the heap mark every `open-kb` arms or through
the memory-pressure guard ([caches.md](caches.md#the-heap-mark)). The agenda loop reads it
before each datum, `derive-conclusion` before each firing, and `cut` before each join row
under a bound (`chain/heap-check!`). Inside `chain/*rollback-scope*` each read throws
`:interrupted` with `:bound :heap`, and the write rolls back in the remaining 8%.
`forward-chain` rolls back on the heap mark under `:on-stop :keep` too: a kept run over a
nearly full heap would go on to an unbounded settle. A replay (`oplog/*replaying?*`) takes
no heap stop, in a write, in `bulk-assert-facts!` or in a `forward-chain` frame
(`chain/heap-stop?`), and runs each logged write to its end, as the logged write ran: the
log holds a frame only for a write that ended without a stop. Every other run outside a
rollback scope goes on, since stopping it would leave a removal or a recovery that nothing
completes. The teardown of a `retract!` or an `edit!`, a rollback and `recover`'s
re-chains run to their end. This stop is the only one a
run takes by default, and it prevents an `OutOfMemoryError` rather than judging a cost. No
check reads the stack depth.

## Incremental rule matching (`vaelii.impl.rete`)

The reference chainer re-joins a candidate rule's non-trigger antecedents against the
store on every assert, through `res/match-pattern` (the count-aware trie). The trie
narrows strictly left to right, so a non-trigger antecedent with a **leading
variable** — `(parentOf ?x Pi)`, the second half of a grandparent join — has no
selective prefix. The **secondary argument roots** answer it instead, by one set
intersection rather than a fan-out over every first-argument value
([indexing.md](indexing.md), "Argument-root retrieval", `res/*arg-root-retrieval*`,
on by default), so that shape is flat in the extent on the reference path.

The other cost the trie carries is the **sub-predicate fan**: `match-pattern` walks
once per member of the functor's spec closure, so a bound type test — `(animal ?x)`
with `?x` already bound by the trigger, the commonest non-trigger antecedent — is
`|specs|` walks to confirm one membership, per firing attempt. A substituted
antecedent with a bound indexable argument is therefore read through
`res/matches-hierarchical` at `?ctx` (`chain/join-matches`, `res/lead-literal?`): one
slot-set read kept to the closure and a read of each kept predicate's node, or one
scoped read per spec where that side is smaller (`res/*lead-side*`), the identical set under the same
belief filter, polarity check and symmetric mirror. The route is taken only with the
reference matcher bound and `res/*hierarchical-retrieval*` on, so a rete run keeps its
boundary and the reference-retrieval sweep keeps the trie everywhere.

**And only where there is a fan to collapse.** A functor with no sub-predicates has a
singleton spec closure, which is `match-pattern`'s own fast path — one cached set lookup
and a single `raw-match`, whose `candidate-handles` already reads the argument roots for
the form the trie cannot narrow and the trie for the shapes it can. Nothing is saved
there and the lead is not free, so `join-matches` asks the closure width first
(2 index reads per firing on a binary join, measured over 2,000 firings: 52,003 reads
against 48,003). That is the common case — every predicate nobody has written a `genl`
under — and `join_lead_cost_test` measures at width 0 as well as at 4 and 16, since a cost
that is wrong at every width is flat in the width and a shape check rewards flat.

`vaelii.impl.rete` is an opt-in **TREAT-style alpha network** over the same question.
It keeps the stored facts in RAM — grouped by functor and indexed by argument value,
the *alpha memories* — and answers a non-trigger antecedent by a hash lookup on its
most selective ground argument. What that is worth depends on the rule shape, and the
two measurements bracket it. On the grandparent load (`lein bench-forward`, a 2-join
and a 3-join over a sparse random parent graph) the two paths are level from n=2000
up, both flat at ~500µs/fact with identical derived counts and RAM — the argument
roots already answer what the alpha memories would. On the OpenRuleBench join pyramid
(`vaelii.bench.pyramid` at join.1k, C2, six interleaved runs a side) the alpha memories
hold a thin lead on the identical answer set: 11.8s against 12.5s. Matching is ~12% of
that run (the rest is placement), which is the ceiling on what any matcher moves there.

**One boundary, one novelty.** The only thing the network changes is *which stored facts a
non-trigger antecedent finds*. Forward chaining looks them up through a dynamic
`chain/*matcher*`, whose default is `res/match-pattern` (the reference path,
unchanged). `rete` binds it to a matcher that returns the **identical set**:
`rete-match-pattern` calls the reference's two fans, `res/fanned-match` (sub-predicates at
every arity) and `res/raw-match-with` (the symmetric mirror and the commuting
arrangements), with its own probe in place of `match-one`. That probe keeps
`match-one`'s belief filter via `jtms/in?`, polarity check and `?ctx` binding, and differs
only in the candidate *source*: a RAM bucket (a superset of the trie hits) filtered by the
identical `unify`. So the agenda, the trigger
match (`match1`), context placement, `exceptWhen` blocking, the definitional checks,
justification dedup, functional twins, and the depth guard are all the reference's,
reached by binding one var and calling `chain/chain-all` unchanged. The network decides
which firings are new; the reference does everything else.

**Belief is not baked into the memories.** A datum stays in its alpha memory when it is
defeated or superseded. `jtms/in?` is consulted at read time exactly as `match-one` does,
and the caller drops what its reader hides. So a belief flip needs no memory update — the only structural mutations are a stored fact
arriving (`kb/create-sentex`) or leaving (`integrate/sentex-removed!`), routed to the
network through the leaf `vaelii.impl.observe` extension point so no require cycle forms. Subtype and
symmetric resolution also happen at read time over the live taxonomy, so a `genl` or
`symmetric` edge change needs no memory update either.

**Correctness is enforced by an oracle test**, the same discipline the taxonomy closures
get: `rete_oracle_test` asserts `rete-match-pattern`'s set-equality against `match-pattern`
directly, and the derived sentex + justification sets end-to-end against the reference
`chain` over randomized assert/retract sequences, with targeted tests for recursion +
the depth guard, `exceptWhen`, a deferred antecedent, a symmetric non-trigger antecedent,
a functional twin, sibling-context no-placement, and retraction. The whole suite also
runs through it (`VAELII_RETE=1 lein test`) with a failing-set identical to the reference
path. It is **off by default** (the reference matcher is the root of `chain/*matcher*`);
`(rete/enable!)` installs it globally, and `rete/track!` plus the caller's own
`(binding [chain/*matcher* rete/rete-match-pattern] …)` scopes it to one KB.
There is no **beta network**: TREAT re-joins from the alpha memories on every firing,
so a repeated multi-way join is recomputed rather than cached.

A run caches `inherit/declarations-exist?` (`chain/*declarations-cell*`), whether the KB
declares any preservation, since `preserving-antecedent?` asks it of every non-trigger
antecedent of every firing attempt and the two cardinality reads answer false for nearly
every KB. `chain` binds it once and `derive-conclusion` resets it when a placed conclusion
roots at a declaration functor (`note-placed-declaration!`, asked of every firing that
reached placement, including one that dedups onto a stored sentex and adds only a
justification). Only a cached false can go stale, because a declaration leaves only outside
a run (`retract!`).

## What a run pays per witness (`chain/*agenda-arrivals*`)

A conclusion reached k ways costs k **firings**, and the cost of a firing is not the
join — it is what happens after one: placement, the definitional checks, the JTMS node,
the justification. So a firing is worth generating once. Measured on the OpenRuleBench
join pyramid at 1k (the field bench's W4 cell: five base relations of 1,000 pairs, four
rules, 65,236 derived facts), one run stores **428,900** justifications, 6.6 per derived
fact — one per distinct witness, which is what a JTMS is for: a conclusion with k
justifications survives the retraction of any one of them.

**One firing per combination** (`chain/*agenda-arrivals*`). A rule
`a(x,y) ← b1(x,z), b2(z,y)` is triggered by its `b1` datum at position 0 and by its `b2`
datum at position 1, and both enumerate the same pair — the second runs the whole join,
rebuilds the same conclusion, resolves the same placement contexts, and is thrown away
by `jtms/has-justification?`. `chain/chain` therefore tags each datum with the
position at which it joined the agenda, and `complete-antecedents` admits at the other
antecedents only facts that arrived **no later than the trigger**, so every satisfying
combination is enumerated by the trigger holding the latest arrival among its facts and
by no other.

**The rule is a participant too.** `forward-chain` seeds every believed datum onto one
agenda, rules included, and a rule's own datum joins the whole store (`fire-rule`). So
the rule's arrival is compared as well: the rule datum's join admits only facts that
arrived no later than the rule (`rule-arrival-admit`), and a believed fact datum skips a
rule that arrived after it (`fire-rules-for`), since that rule's join will find it.
Where the fact's own `symmetric` or commuting mark rearranges its trigger match, the
fact keeps the rule, because the join is not asked to follow those marks. On the W4 cell
at 1k, placements fall from 1,286,700 with every trigger enumerated, and 857,800 with the
facts compared but not the rule, to 428,900 — one per justification, the identical
428,900.

This **decides work, not belief.** The firing that survives is the firing the other
trigger would have made — same bindings, same antecedent set, same justification — so
the derived set and its supports are the same either way, and nothing here is read when
belief is computed. `chain/*suppress-duplicate-firings*` bound **false** enumerates
every trigger, which is the reference `witness_order_test` and `rete_oracle_test`'s
third oracle compare against, and `vaelii.bench.pyramid`'s `-nosup` modes measure.

The order is the run's **arrival** order and not the creation order the handles carry,
because a datum can be put *back* on the agenda with an old handle: a fact revived from
OUT, a fact newly matchable under a `genl` edge the run itself derived
(`special/subsumption-seeds`), a seed list in whatever order `jtms/in-datums` produced.
Tagged on arrival, such a datum sorts after the partner already processed and so is the
one that enumerates the pair. Six things then decline the filter outright, each because
a firing there is enumerable at one trigger and not at the other:

- **A handle the run never enqueued** has no arrival — a sentex some other write placed
  while the run was going, and every join outside a run.
- **A disbelieved trigger.** A datum triggers on `res/match1`, a plain unify; the join
  finds facts through `*matcher*`, which follows belief. So a defeated default still
  fires its rules while no other trigger's join can find it. (A spelling an equality
  merge **superseded** is the one disbelieved datum that never reaches a trigger at all,
  and [equality.md](equality.md) says why: a defeat is a label the conclusion inherits,
  where a supersession is not.)
- **A mirrored antecedent** — a binary literal whose predicate is `symmetric`. The join
  probes both argument orders (`res/raw-match`) where the trigger unify does not, so a
  mirrored hit is a firing the join can make and the arriving datum cannot.
- **A computed antecedent**, whose handles are what a `prover-types/SupportingProver` read
  out of the store rather than the tuple that satisfied the position.
- **An inherited antecedent**, satisfied by a claim nobody stored, whose handles name
  the stated claim, the declaration and the reach edges rather than a matched fact.
- **A qualitative antecedent**, whose handles are the support of a network entailment
  rather than the fact that satisfied the position, and `rejoin-qualitative`, which
  re-joins over the pairs that moved rather than at a trigger position at all.

Declining the filter is always safe, since it re-derives a duplicate justification the TMS rejects, where suppressing wrongly loses a firing.

A `<=` at every position rather than a `<` after the trigger admits one combination
twice, the **self-join** where one fact satisfies two positions of the same rule and
ties with itself; both of its triggers build the identical justification and the dedup
rejects the second.

Two further per-witness costs are paid once a run rather than once a witness.

**The stored-handle cache.** `place-conclusion` opens by asking whether its conclusion
is already stored (`kb/find-sentex-handle`), which canonicalizes the sentence and walks
the trie — for a handle the run itself minted moments earlier. `observe/*handle-cache*`
is a positive memo over that lookup, bound for the length of a run by `chain/chain`
(`observe/with-handle-cache`). Three things make it safe to believe:

- **Only hits are cached, never misses.** A sentence absent now is one a firing is
  about to store, so a cached absence would be wrong within microseconds; a cached
  presence stays true until the sentex is removed.
- **Removal is a choke point.** `integrate/sentex-removed!` drops the entry, so the
  invalidation lives beside the event rather than in whichever caller has a cache bound.
  (Within a run there is nothing to invalidate — `settle` runs after chaining, not
  during it — but the cache is correct without leaning on that.)
- **Every entry is filled under a two-part cache key** (`kb/handle-cache-key`): the KB's
  record store, and what canonicalization reads off the KB — the set of predicates declared
  `symmetric` (consumed by `res/kb-sentex`). The record store rides in the key because
  `with-handle-cache` reuses an outer run's map, so a nested run on a *second* KB shares
  the cache and would otherwise read the first's handles. A raw sentence reaching a
  *different* canonical form — a
  `(symmetric p)` declaration arriving, leaving, or changing belief — replaces that set,
  and a cache-key mismatch empties the map. Nothing else in a sentex's key is a function of
  the KB, so nothing else can go stale.

**A cache miss as proof of absence.** For a functor the store held no sentex under when the
run began, nothing outside the run could have stored one and everything the run stored is
cached, so a miss skips the trie walk (a ~5-level walk per novel conclusion; `find-sentex-handle`
fell from 9.95% to 2.47% in the `w4.join` profile). `kb/functor-cache-authoritative?` records the
verdict per functor at its first probe, before the first conclusion is placed.

- **The verdict is as old as the cache's filling.** The cache empties when its key moves
  (`observe/cache-generation`; a rule concluding `(symmetric P)` moves it mid-fixpoint), so the
  memo drops every verdict when the generation steps.
- **Armed only for a bulk frontier** (`chain-authority-min-frontier`). The probe is a
  `count-with-functor` read, repaid when a run concludes many facts of the functor; an incremental
  `assert` seeds one fact and would pay a probe it cannot amortize.
- **The key is the store's root key.** A negative roots under its positive body's predicate
  (`kv/root-keys`), so the memo keys on `(sx/body built)`'s functor and not on `not`. A rule has
  no body and no extent posting, so the memo declines it.

**Justification dedup, indexed for the length of a run.** `has-justification?` asks
whether a conclusion already rests on exactly these antecedents, and a conclusion
re-derived by k witnesses is asked once per witness. The reference answer scans every
justification the conclusion already holds — Θ(k²) `same-antecedents?` comparisons
apiece, testing mutual containment by index rather than building two hash sets, which
allocates nothing and is a large line in the W4 profile (~430k firings over ~66k
conclusions at 1k). `jtms/*dedup-cache*`, which `chain/chain` binds for the length of a
run and `chain/place-nogoods!` for a settle pass's placement, builds each conclusion's key
set from `-supports` on the first ask and answers every later one in a single hash probe.
Before that first ask, the check reads the asked justification's antecedent with the
fewest dependents (`jtms/dependent-count`). When that antecedent has fewer dependents than
the conclusion has supports (`jtms/support-count`), the check scans those dependents.
`special/drop-replaced-routes!` reads the same antecedent, and `kb/defeat-walk` reads a
conclusion's placed targets before its supports.

That cache is one of four fast paths on the placement path, with the `ensure-node`
no-op skip (a node already present at a depth no higher moves neither the network nor the
change clock, so the scoped caches a run reads stay warm), the single-context placement
answer, and the run's held answers to whether an except reaches a support
(`jtms/*reach-memo*`, [contexts.md](contexts.md#except-removing-belief-down-a-context-subtree));
`observe/*chain-fast-paths*` is the one switch over all four, and binding it **false** runs
the reference paths instead. Each is a pure cost decision that computes exactly what its
reference computes, which is what `chain_fast_paths_test` compares (`jtms_locality_test`
for the reach answers) and what `vaelii.bench.pyramid`'s `-ref` modes measure. `handle_cache_test` is the regression test for the handle cache — its transparency, its
three invalidation cases, and a join pyramid checked for exactly one justification per
distinct witness. The two switches are independent — `chain/*suppress-duplicate-firings*`
and `observe/*chain-fast-paths*` — and the W4 fixpoint is content-identical under all
four settings of the pair (`vaelii.bench.pyramid`'s composable `-nosup` and `-ref`
flags).

## Predicate subsumption in matching

Matching fans the **functor** out over its genl spec closure, so a supertype is met
by its subtypes and — the same closure, one dimension over — a super-*predicate* by
its sub-predicates. The type case is the familiar one: `(animal ?x)` is satisfied by
a stored `(dog Muffet)`. Generalized to every arity, `(parentOf a ?x)` reaches a stored
`(fatherOf a v)`, and a `(parentOf ?x ?y)` rule antecedent fires on a
`(fatherOf Tom Bob)` fact, once `(genl fatherOf parentOf)` holds.

No new taxonomy state carries this. `wff` already accepts a genl edge between
predicates (it only forbids individuals), so the edge flows into the existing genl
closure and follows belief like any other — retract it and the subsumption is gone.
The whole change is `res/match1` and `res/match-pattern` reading `specs(functor)`
for all arities instead of only unary: when the functors are equal, or the
antecedent's functor has no sub-predicates (a singleton closure — the overwhelming
common case), it degenerates to a plain unify, so a KB with no predicate-genl edges
is unaffected. `fire-rules-for` already fans the *fact's* functor up via `genls` to
find candidate rules, and `match1` agrees with it — which is what completes the
forward-chaining subsumption an exact-functor unify rejects. `predicate_subsumption_test` asserts
both directions (it is one-way — a sub-predicate satisfies a super, not the reverse),
forward chaining and `ask` reaching through it, belief-following on retract, and that
`match-pattern` equals exactly the union of raw matches over the spec closure.

A `context` scopes `match1`'s closure to the edges that context sees, so a watcher in one context
(`core/watch-match`) does not answer through another's edge, as `ask` from that context would not.
The two-arity is unscoped for `chain/fire-rules-for`: the forward trigger match is a candidate
filter, and placement re-derives the genlCx supporters the firing rests on, so a subsumption
invisible to the placement context drops out at placement.

**Under a negation the fan reverses.** A `genl` edge carries the other way through
one: `dog ⊑ animal` puts a stored `(dog Muffet)` under the pattern `(animal ?x)`, and
puts a stored `(not (animal Muffet))` under the pattern `(not (dog ?x))`, because
`¬animal ⊑ ¬dog` is the contrapositive of the same edge. So a negative literal fans its
**body's** functor over `genls` where a positive one fans over `specs` —
`res/contrapositive-predicates` beside `res/sub-predicates`, one definition each so the
reference matcher and the rete alpha matcher cannot drift. The `not` itself heads nothing
and has no closure, so the fan reads inside it and rebuilds the negation around each
member.

**Only a `:monotonic` edge contraposes.** The negative fan climbs the `genl` and
`genlInverse` edges the reader holds at `:monotonic`: an edge's class is its strongest
visible supporter's, read with `res/holding-class`, so a cover declaration that installs the edge
counts as `:monotonic` (`tax/contrapositive-closure`). "A `pa` is typically a `pb`"
leaves room for an atypical `pa` outside `pb`, so with `(genl pa pb)` at `:default` and
`(not (pb Zz))` stored, `query (not (pa Zz))` answers nothing and `argue (pa Zz)` answers
`:unknown`. A separation's denial takes the same rule ([taxonomy.md](taxonomy.md), *A
separation answers a denial*). `match1`, `subsuming-unify` and `fanned-match` read the
one closure, so a stored denial, a backward rule's denial and a forward firing on a
negated antecedent stop at the same edges. A firing's negated links, a guard defeat's
negated links, a `supertype` nogood's link and a cover nogood's link from a part to a
denied supertype of it ([nmtms.md](nmtms.md#the-nogood-families)) are placed only where a path of
`:monotonic` edges is seen: with the edge at `:default` in CxUniverse and at `:monotonic`
in a context below it, a rule in CxUniverse places its conclusion in that context and not
in CxUniverse (`chain/placements-over`'s `strict`). A `:monotonic` supporter arriving for
an edge already installed re-seeds the negations above it as a new edge does
(`special/subsumption-seeds`). `rules/trigger-keys` keys a negated antecedent over every
visible edge, a superset the matcher filters.

The two directions are exclusive, and the wrong one is what `negative_subsumption_test`
asserts hardest: `(not (dog Muffet))` does **not** satisfy `(not (animal ?x))`, since a
non-dog may be any other animal. Polarity does not cross either, in either direction. The
up set is bounded by the hierarchy's depth where the down set is a whole subtree, so the
negative fan is the cheaper of the two per pattern; the cost lands on the other side
instead, in which rules an arriving negation reaches. The key is the body's predicate
rather than `not`
([why](defenses.md#a-negated-antecedent-is-keyed-by-its-bodys-predicate-not-under-not),
[indexing.md §3](indexing.md#3-the-rule-index)).

**The two things a subsumption match owes beyond the match reverse with it.** A firing
that climbed an edge names a witness for the path it climbed, and under a negation that
path runs from the *antecedent's* body up to the fact's rather than the other way — so
`chain/subsumption-links` pairs each matched fact with the antecedent **key** it satisfied
(`rules/antecedent-key`: a functor, or `[:not functor]`) instead of with a bare functor,
which is `not` for every negation there is, and reads the direction off that key's
polarity. And an edge arriving *after* the facts owes a re-seeding of what it newly makes
matchable, which for a negated antecedent sits on the far side of the edge:
`special/subsumption-seeds` reads a positive antecedent's new facts down `sub`'s spec
subtree and a negated one's negative facts up `super`'s genl closure. The former runs
only when some rule reads a term at or above `super`, the latter only when some rule reads
a negation under `sub`, so that a KB with neither pays a pass over the stored rule
antecedents and reads no subtree. Without either half, retracting the edge leaves the conclusion
standing and the same three sentences derive it in one arrival order and not the other.

**What already fired follows the edge too.** A subsumption match is a use of the edge,
so the firing's justification names a witness for the `genl` path it climbed
(`taxonomy/reach-support`, one supporter per edge, drawn from what the conclusion's
placement context can see) beside the fact and the rule. Retracting the edge therefore
withdraws the conclusion through the ordinary dependency-directed sweep, and `why`
shows the edge as one of the things the conclusion rests on rather than leaving the
reader to wonder how a `fatherOf` fact satisfied a `parentOf` antecedent. The `genlCx`
edges the conclusion's context saw the rule and the facts over are named the same way
and for the same reason, so both relations withdraw through one path. See
docs/contexts.md for the placement half, `subsumption_support_test` and
`placement_context_witness_test`.

**Backward chaining has the dual.** `fire-rules-for` fans a *fact's* functor **up**
over `genls` to find rules whose antecedent it triggers; the mirror image is that a
rule concluding a *spec* of a **goal's** predicate answers the goal — a `(dog ?x)`
conclusion satisfies an `(animal ?y)` goal. So `candidate-rules` draws its candidates
from `res/concluding-rule-handles`, the intersection `specs(pred) ∩
rules-by-consequent` (iterate the small spec closure, probe the consequent index —
bounded by the number of concluding rules, never the taxonomy), and both chainers
(`prove` and the node engine) unify the goal against the consequent with
`res/subsuming-unifiers`: `res/subsuming-unify`, which is `match1` with the roles
swapped and binds the goal variable to the subtype instance, over every argument order
the consequent's permuting marks allow
([canonicalization.md](canonicalization.md#a-rule-head-matched-in-every-order)). Exact-functor and inert cases still degenerate to a plain
`unify`. A supertype-concluding rule does **not** answer a subtype goal (the
one-wayness again), and the whole thing follows belief through the same closure. The
negative mirror holds here too: a rule concluding `(not (animal ?x))` answers the goal
`(not (dog A))`, `subsuming-unify` reading `genls` where the polarity is negative and
`specs` where it is positive. No index change carries it, because every negated
conclusion is already filed under one `not` bucket (`rules/consequent-predicate` reads
the predicate extent), so the candidate set was always the coarse one and it is
`subsuming-unify` that decides. In the
default assert-then-query flow a forward-capable rule has already materialized the
subtype conclusion, so this only *adds* answers where forward has not run it — a
backward-only rule, `{:chain? false}`, or a goal past the forward run's depth.

### An edge's reading

A denial of a supertype stops the positive fan where the edge does not contrapose. With
`(genl beast perishing)` at `:default`, `(beast Hydra)` and `(not (perishing Hydra))`
stored, the edge reads `(perishing Hydra)` off the membership, and the denial states the
contrary of that reading about `Hydra` itself. The denial undercuts the reading at either
strength, as a stated claim undercuts an inherited `:default` one
([inherit.md](inherit.md#specificity-undercuts-and-does-not-arbitrate)). `ask?`, `query`
and `argue` answer `(perishing Hydra)` false, `(beast Hydra)` stays believed, and
`contradictions` reports nothing. A `genl` edge carries no `exceptWhen`, so a denial is
the exception a `:default` edge takes for one term. A separation and a cover convict the
reading the same way: `(immortal Hydra)` of either strength under `(disjoint perishing
immortal)` undercuts it, and so do denials of every part of a stored cover of
`perishing`.

The reading is a stored sentex, the **edge reading**. Each route of a membership nogood
(`membership/routes`, [nmtms.md](nmtms.md#the-nogood-families)) lists as `:climbs` the
links from a held type `s` up to the type `q` the nogood reads it in.
`chain/sync-edge-readings!` stores `(q x)` for each climb
and its membership `(s x)`, at each placement of the membership and a path from `s` to `q`
that sees no path of `:monotonic` edges. The reading's informant is `edgeReading`, and its
justification holds the membership and the path's edge supporters. A climb is a
`:strict-links` of its route too, so the nogood over `(s x)` is placed only where a
`:monotonic` path is seen. `membership/membership-routes` drops a climb from both lists when
every supporter of every edge on every path from `s` to `q` is `:monotonic`: such a climb
holds at every reader and owes no reading.

A climb also stores a reading of each type `t` between `s` and `q` that reaches `q` over a
path of `:monotonic` edges, where no `:monotonic` path from `s` to `t` is seen. That path
contraposes the conviction to `t`, so the reading of `t` is the one a `:default` edge
below it draws. With `(genl beast mortal)` at `:default` and `(genl mortal perishing)` at
`:monotonic`, a denial of `(perishing Hydra)` stores `(mortal Hydra)` and `(perishing
Hydra)` as readings. The membership nogood of `(mortal Hydra)` and the denial undercuts the
first. `(mortal Hydra)` answers false and `(not (mortal Hydra))` true. With both edges
at `:default`, only `(perishing Hydra)` is read, and `(mortal Hydra)` stands. A type with
both a `:monotonic` and a `:default` path to `q` is read at each placement that sees the
`:monotonic` one.

The reading's convicting members undercut it (`chain/edge-reading-defeat-placements`).
Each stored denial of `(q x)` places a guard defeat of the reading at the maximal contexts
that see both, resting on the denial and the reading's antecedents. Each membership nogood
holding the reading whose other members no edge reading alone concludes places one at the
placements its routes give, resting on those members and the route's grounds. That nogood
is not placed itself (`chain/reading-led?`). A reader that sees a defeat in force reads
the reading's justification invalid, and only that justification: a second support of
`(q x)`, stated or derived, stands and meets the convicting members as a nogood. A pair
whose positive side holds only as edge readings is no nogood (`exc/edge-read-only?`). Two
readings a nogood convicts, `(perishing Hydra)` from `(beast Hydra)` and `(immortal
Hydra)` from `(god Hydra)`, have no other member to undercut either, so the nogood is
placed between them as a dilemma: both stay believed, and `contradictions` reports it.
Where a path of `:monotonic` edges is seen, the edge contraposes, no reading is stored,
and the nogood weighs the membership against its convicting members.

The fan and the chainer read the reading instead of the membership.
`res/without-hidden-matches` drops a fan match of `(s x)` for a goal on `q` where an edge
reading of `(q x)` rests on the match and the reader sees no `:monotonic` path
(`without-edge-read-matches`). A forward firing through the link is placed only where a
`:monotonic` path is seen (`chain/edge-read-links`), so a rule on `(q ?x)` fires on the
reading and follows its undercut. A guard defeat through the link is placed the same way
(`chain/guard-solution-placements`), so an `exceptWhen` on `(q ?x)` holds where the reading
holds. A reading leaves with its denial, its membership or its edge, and its membership is
re-chained so that the firings through the link are placed again. `constraint_nogood_test` holds each claim in every arrival order at both strengths
of the convicting member.

### `genlInverse`: the fan with the arguments swapped

`(genlInverse P Q)` is binary `genl` with arguments 1 and 2 swapped: a `(P a b)` tuple is
a `(Q b a)` tuple. The fan reads it beside `genl`, so a stored `(childOf Bob Tom)` under
`(genlInverse childOf parentOf)` answers `(parentOf Tom Bob)`, satisfies a
`(parentOf ?x ?y)` antecedent with `?x = Tom` and `?y = Bob`, and is reached by a rule
concluding `childOf` for a `parentOf` goal. It licenses no converse: a stored
`(parentOf Tom Bob)` answers no `childOf` goal.

The edges are not edges of the `genl` relation. Every type read, placement and
disjointness check walks that closure, and a swapped member in it would be read as a
plain spec there. They are a flat-cache entry (`tax/add-genl-inverse`), held both ways
round, and `tax/signed-closure` walks the two together with a **parity bit**: a `genl`
edge keeps it and a `genlInverse` edge flips it. The closure answers two sets, the
predicates reached at even parity, which are read as written, and those reached at odd
parity, which are read with the two arguments exchanged. So a chain swaps exactly when it
holds an odd number of `genlInverse` edges, and two of them in a row answer what one
`genl` edge answers. `res/sub-predicates` and `res/super-predicates` are the even sets,
`res/swapped-sub-predicates` and `res/swapped-super-predicates` the odd ones.

The walk reads an `(inverse P Q)` declaration's flat-cache entry as the two edges `P → Q`
and `Q → P`. A `genlInverse` edge or either of these is a **swap edge** (`tax/swap-hop`),
and the parity counts swap edges. Under `(inverse childOf parentOf)`, a stored `(childOf
C0 P0)` therefore satisfies a forward rule's `(parentOf ?p ?c)` antecedent in every
arrival order, and the firing's justification names the `inverse` declaration where it
names a `genlInverse` edge. `provers/InverseProver` still answers a goal the partner
answers through another prover, a declared-transitive partner's closure among them. A KB
declaring no `genlInverse` and no `inverse` reads the `genl` closure itself, two map reads
deciding it (`tax/swap-free?`). The `inverse-partner-fact-beside-rules` perf check holds the
cost of a partner's fact flat in the forward rules on unrelated predicates.

Every reader of the fan takes the swap from those two sets:

- `res/fanned-match`, and through it `match-pattern` and the rete alpha matcher, reads a
  swapped member with its arguments exchanged. Only a binary literal takes one.
- `res/match1` and `res/subsuming-unify` unify a swapped fact or consequent with its
  arguments exchanged, positive against the spec set and negated against the
  contrapositive set.
  The contrapositive is the same as `genl`'s: a stored `(not (parentOf Tom Bob))` answers
  `(not (childOf Bob Tom))`. A fact the fan reaches both as written and swapped binds once
  per reading at the trigger (`res/match1-readings`), as it does at the join.
- `rules/trigger-keys` and `res/concluding-rule-handles` read both sets.
- `chain/subsumption-links` records the parity a link was reached at, and
  `tax/signed-reach-support` names one supporter per `genl` and swap edge along the path
  with the fewest swap edges. The firing's justification therefore names the swap edges
  as it names `genl` ones. A match whose bindings read the fact only swapped records its
  odd-parity link where it is made (`chain/matched-entry`). The reading therefore picks
  the path even where the two predicates are one, under `(inverse P P)`, or are also
  related by `genl`. A default edge caps the conclusion at
  `:default`, and an `except` on the edge hides the swapped reading from the context
  holding the except.
- `special/subsumption-seeds` re-seeds the facts a swap edge newly brings under a rule,
  so a conclusion does not depend on whether the edge or the fact arrived last. A
  retracted swap edge re-seeds the same facts (`special/witness-edge?`), as a retracted
  `genl` edge does, so a firing that named it is drawn again over a second route.
- A defeated or excepted swap edge stays IN in the network, and the read walk's
  second-route search (`except/rerouted`) keeps a firing that named it where a second
  route licenses the reading. The search instantiates the goal of a literal read across
  an odd number of swap edges with the claim's two arguments exchanged
  (`inherit/firing-goals`), and its backward search starts from the predicates holding a
  fact with either argument first (`inherit/stated-reached?`). Swap edges join the witness
  paths of a firing with no goal, a negated literal's included, and a path crossing them
  is reached through the scoped signed closure (`except/witness-paths`).

Four readers take less than the full swap, and each is recorded here:

- `res/matches-hierarchical` hands a binary literal with a swapped spec to the reference
  fan-out, since its argument-root reads do not exchange arguments. The answer is the
  same and the cost is the reference fan's.
- An open-functor pattern (`with-open-functor-supers`) binds its functor variable to the
  even supers only. A swapped super would need the arguments exchanged as well.
- A descent placement (`chain/descent-placements`) places a firing over a `genlInverse`
  link once, over the route with the fewest `genlInverse` edges, where a `genl` link
  places it once per uncovered route. The witness of such a link is not held in
  `*witnesses*`, because it reads the flat cache that the `genl` read scope does not key.
- The probe-size estimate in `inherit/extent-size` counts the even fan only.

This is the predicate dimension of the hierarchical query `(p a ?x)@c`; the context
dimension is the genlCx up-closure (`matches-visible`), and both are answered
efficiently by the set-algebra retrieval in [indexing.md](indexing.md), "Retrieval
from the roots".

## A `genl` / `genlCx` antecedent reads the closure

`TransitivityProver` answers a `genl` or `genlCx` goal from the cached closure, so a query
answers `(genl dog dog)` and `(genl pug mammal)` with no edge stating either. A forward
join answers the same literal the same way: `chain/solve-closure` adds the closure's
answers to the matcher's stored edges, so a rule reading `(genl ?a ?b)` fires on the
reflexive pair and on a pair several edges apart, and `ask` and forward chaining agree
about the rule.

- **The bounded arms answer.** With both ends bound the arm is a membership test. With
  one end bound it reads that end's closure, the reflexive member included — the set
  `(genl pug ?y)` answers as a query. With both ends open it contributes nothing, and the
  stored edges answer alone: the closure over every pair is quadratic in a chain's
  length, the trade `(transitive P)` antecedents make ([taxonomy.md](taxonomy.md), "The
  other direction"). So `(genl ?x ?x)` in a join reads no reflexive pair, and a rule that
  wants the closure binds an end with another antecedent. The join runs that antecedent
  first whatever the planner ranks, since `plan/order` places it by `:end-vars`. When
  only the rule's recursive literal binds an end, as in `(implies (and (genl ?a ?b)
  (reaches ?b ?c)) (reaches ?a ?c))`, the closure literal runs after the recursive one: a
  full join reads the recursive literal's stored extent and one closure per end value it
  binds, where reading the closure literal first would read every stored edge and miss
  the pairs no edge states (`closure_join_test`).
- **A stored edge the closure answers is matched as the closure's pair.** The join drops
  the matcher's match of a stored edge whose pair the bounded arm answers, so the firing
  names what the two bullets below name for the pair, and not the edge as a fact. A
  trigger on the edge seeds the join with the closure's answer
  (`chain/closure-trigger-seed`) when the full join reaches the literal with an end bound.
  A stated edge and a cover installing it therefore yield one justification in every
  arrival order, and retracting either keeps the firing over the other
  (`late_route_test`). A literal the join reaches with both ends open reads the stored
  edges alone, and its firings name the edge as a fact.
- **A reflexive pair rests on nothing.** The firing names the rule and the other
  antecedents and no edge, as a reflexive `genlCx` reach in placement names none.
- **A pair two terms apart rests on one path.** For `genl` the pair is recorded as a
  closure link on the join state, and placement treats it as it treats the link a
  subsumed match makes (above): the conclusion lands in the maximal contexts that see
  the rule, the facts and a path, each placement names the edges of the strongest path
  it sees, and two paths stated in sibling contexts each place the conclusion below
  their own context. For `genlCx` the pair names the edges of the strongest path on the
  join state's handles, read from the lower context as the prover reads it. Retracting an
  edge of the named path withdraws the conclusion by the ordinary sweep, and `why` shows
  the edges.
- **An edge moving re-joins the rule.** An arriving edge offers the trigger index the
  tuple it is stated at, and the pairs it adds through edges already stored are reached
  by joining, so `chain/closure-rejoins` re-joins every forward rule with an antecedent
  on that relation. A `(genl s t)` edge between symbols adds only pairs from the global
  closure below `s` to the one above `t`, and a cover adds them per part edge
  (`tax/installed-edges`). Each `genl` antecedent starts its join from those pairs
  (`chain/edge-closure-starts`), and a rule whose antecedents take none is not re-joined.
  Any other edge and a `genl` antecedent of another shape re-join the rule in full. A
  departing edge puts the same rules back on the agenda (`special/resubsumption-seeds`,
  `special/departed-edge-seeds`), so a second path re-derives the conclusion the departed
  edge's path licensed. A retracted `genl` edge re-joins them over its pairs
  (`special/closure-edge-rejoins`), read before the teardown, and counts an
  `(unknown (genl x y))` antecedent as a site too, since the departure can make it hold. An
  edge that loses belief, or that a settle withdraws, re-joins them in full: one relabel can
  take several edges, and pairs read after it miss a path through two of them. The arrival
  and the departure re-joins are both conditional on the antecedent keys some stored rule
  reads (`reads/stored-rule-key?`), so a KB whose rules read neither relation pays one
  membership test per edge. One chaining run re-joins a
  rule in full once per taxonomy-generations value (`special/taxonomy-generations`,
  recorded in `chain/*closure-rejoins*`). A later edge datum at the same value fires the
  rule at its trigger position only. A full join reads the closure and the stored facts,
  so a second full join at an unmoved value finds what the first one found, plus what each
  fact that arrived since finds at its own trigger position. A departing `genlCx` edge
  re-chains every `genl` fact its upper context's ancestor set holds, and without that
  record each of those facts re-joins the same rules in full.
- **A withdrawn mint re-joins the rule over the stated route.** The settle withdraws a
  minted `genl` edge that a stated route has made redundant
  (`special/subsumed-mint-blocks`), and the sweep deletes every rule firing that names
  the minted edge as its witness. Before the sweep, `special/withdrawn-edge-seeds`
  collects the facts and rules of each withdrawn edge that a rule firing names as its
  witness. After the sweep, `settle/apply-pass!` re-chains those seeds, so each firing
  is stored again over the stated route. The condition is a dependent justification whose
  informant is a rule, not a dependent conclusion that went OUT, because the firing's
  conclusion usually stands on another firing. Both arrival orders therefore store the
  same firings, which
  `late_route_test/a-stated-route-withdrawing-a-mint-keeps-the-firings-the-mint-carried`
  asks.
- **A rule concluding the relation it reads takes the matcher alone.** Its conclusions
  are edges of the closure it would read, so the path a firing names would depend on how
  far the rule had got; `chain/walks-its-own-conclusion?` is the test, shared with the
  transitive arm.

`closure_join_test` asserts each arm, the placement, the re-derivation over a second path,
and four arrival orders.

## A `disjoint` antecedent reads the separations

`DisjointnessProver` answers `(disjoint qa qb)` from every separation the taxonomy holds:
a stated `disjoint` over a supertype of each side, a `partition` or `separating` declaration, a
`disjoint_metatype` and a `sibling_disjoint` parent. Only the first is a sentence, and
the cover declarations and marks are never written out per pair ([taxonomy.md](taxonomy.md)). A
forward join answers the literal the same way: `chain/solve-separation` unions the
separations' answers with the matcher's stored `disjoint` sentences, so a rule reading
`(disjoint ?a ?b)` fires on a pair two parts of a partition separate, and `ask` and
forward chaining agree about the rule.

- **The bounded arms answer.** With both ends bound the arm reads the routes between the
  two (`tax/separation-routes`). With one end bound it reads the routes to every subtype
  of a type a declaration separates the bound end from, the set `(disjoint qa ?y)`
  answers as a query at a reader that sees every declaration. With both ends open it
  contributes nothing, and the stored sentences answer alone. The literal waits for a
  binder (`open-ends`). A rule whose only antecedent is `(disjoint ?a ?b)` therefore
  fires on the stated pairs alone, in every arrival order, while `ask` answers every
  separated pair. A literal whose variables the other antecedents all bind is
  joined after every planned literal (`chain/planned-join`), so it tests two bound ends
  and never enumerates the types separated from one of them.
- **A `disjoint` literal a closure literal waits on leads a second join.** In `(and
  (disjoint ?a ?b) (genl ?a ?b))` each literal binds the other's ends and nothing else
  binds either, so the join reaches the `genl` literal with both ends open and reads the
  stored edges alone. `chain/separation-lead` names the held `disjoint` literal, and
  `planned-join` joins a second time with that literal first. The second join reads the
  stored `disjoint` sentences, and the closure arm tests each pair, as a trigger on the
  sentence does. A first-join row that matched a stored `disjoint` sentence yields to the
  second join's row for the same bindings, so a stated pair over a stated edge is read
  once, as a closure pair. The rule fires on a pair two edges apart, with one
  justification, whichever ingredient arrived last (`closure_join_test`).
- **`core.txt`'s emptiness rule reads `(disjoint ?type ?type)`.** A type below two separated
  types is disjoint from itself, so the rule tests one type per `unary` binding, where a
  pair of `genl` literals would test every pair of its supertypes.
- **A firing rests on one route.** Each route yields its own firing. The declarations the
  route reads (the `disjoint` sentence, the cover declaration, the mark and the two memberships, or
  the `sibling_disjoint` mark) are antecedents, one believed supporter per declaration.
  The `genl` subsumptions the route climbs are closure links, placed and named as the
  closure arm's are. Retracting the cover declaration or an edge of the named path withdraws the
  firing, and the re-join below re-derives it over a second path. A route over the stated
  sentence that climbs no subsumption is left to the matcher. That covers the sentence read
  mirrored while a mark licenses the read, and the matcher's firing names the mark.
  Withdrawing that mark respells the row as stated, and the matcher fires on it directly
  with no mark among the antecedents
  (`withdrawing-the-symmetric-mark-respells-the-pair-and-the-firing-stays-in`).
- **A `genl` edge blocks at the conclusion's context, and an exception at its readers.**
  The join and the placement read no `siblingDisjointException`, and a mark spares two
  types one of which is a `genl` of the other. A firing whose conclusion's context reads
  the pair not separated with exceptions left out, and sees no stated `disjoint`, is
  refused as `:separation` or blocked (`chain/separation-exempted?`). A firing over a
  mark route is placed whatever exception is stated. Each `siblingDisjointException`
  over the route's pair places a guard defeat of the conclusion with the exception among
  its blockers (`chain/separation-guard-placements`), so a reader that believes the
  exception does not believe the firing. The guard removes the justification over that
  route alone (`exc/guard-owners`), so a justification over a second route, whose pair no
  exception names, keeps the conclusion believed. `chain-report` reports a firing that
  guard holds out at its conclusion's context as a `:blocked` `:separation` refusal
  (`a-separation-firing-is-believed-where-its-exception-is-not-in-every-order`).
- **A separation moving re-checks and re-joins the rule over the types it moved.** A
  `partition`, `separating`, `disjoint_metatype`, `sibling_disjoint` or
  `siblingDisjointException` sentence, a membership in a disjoint metatype, a stated
  `disjoint` over a type with a proper subtype, or a `genl` edge (a cover's installed
  edges included) whose upper end a separation reaches (`tax/separable?`), arriving or
  leaving, moves the separations of the subtypes of the types it names
  (`special/separation-moved-types`). A pair neither of whose types is among them reads
  the separation it read before. The sentence queues every forward rule with a
  `disjoint` antecedent under a `{::separation types}` marker
  (`special/recheck-on-separation`). The next settle re-decides the firings and refusals
  whose bindings name a moved type, and re-joins the rule once per moved type with a
  `disjoint` antecedent's variable end bound to it (`chain/fire-rule-over-types`).
  The re-join binds both ends of a `disjoint` antecedent when another positive,
  non-evaluable antecedent names either one. It binds neither end when no other
  antecedent names one, because the arrival join reads that literal from the stored
  sentences alone. A `disjoint` antecedent with a ground end among the moved types
  re-joins the rule in full. So a `genl` edge retracted between two marked types
  separates them as an edge never stated does, one arriving withdraws the firing, and the
  write costs the types it moves rather than the rule's extent: `perf`'s
  `separation-rule-under-moving-edge` measures one edge beside n unrelated `unary` types.
  Any other sentence costs taxonomy reads and no index read, which `assert_cost_test`
  asserts.
- **A rule concluding `disjoint` takes the matcher alone**, for the closure arm's reason.

`closure_join_test` asserts the five separation spellings, the two bounded arms, the
withdrawal by the cover declaration and by an edge, the exception, a `genl` edge between two marked
types arriving and leaving, and the arrival orders;
`emptiness_test` asserts `core.txt`'s rule over a partition.

## A negated antecedent reads a separation's denial

`DisjointnessNegationProver` answers a ground `(not (T x))` from a believed membership
`(S x)` whose type a separation holds apart from `T` ([taxonomy.md](taxonomy.md), *A
separation answers a denial*). A forward join answers a negated unary antecedent on a `T` a
separation reaches the same way: `chain/solve-separation-denial` unions the separations'
denials with the matcher's stored negations. So with `(disjoint dog cat)` and `(cat
Tom)`, the rule `(implies (and (pet ?x) (not (dog ?x))) (stray ?x))` derives `(stray
Tom)` forward, as `prove` answers it backward.

- **The arm answers a bound argument.** It reads the memberships of a ground argument,
  as the prover does, and contributes nothing for an open one. A negated literal whose
  variable another antecedent binds is joined after every planned literal
  (`chain/join-order`). An open literal is answered by the stored negations alone.
- **A firing rests on one membership and one route.** Each believed membership `(S x)` and
  each route a declaration separates `S` from `T` through (`tax/separation-routes-held`)
  yields its own firing. The membership and the route's declarations are antecedents, one
  believed supporter per declaration, and a disjoint metatype's membership takes only a
  `:monotonic` supporter. The `genl` subsumptions the route climbs, on both sides, go on
  the firing as contrapositive links under the literal's `[:not T]` key, so placement
  witnesses each with a path of `:monotonic` edges (`chain/strict-links`). A `:default`
  edge on either side places nothing, which is the rule `res/separation-denials` applies
  to the query.
- **A mark spared blocks at the conclusion's context, and an exception at its readers.**
  The join and the placement read no `siblingDisjointException`, and the join reads the
  global closure. A firing is refused as `:separation` or blocked
  (`chain/separation-exempted?`) when its conclusion's context reads no denial of the
  literal. The context reads a denial through a believed negation it sees, through a
  separation read with exceptions left out (`res/separation-denied?`), or through the
  level-6 question (`provers/exception-holds?`). The level-6 question reads a closed
  extent too, so a literal a grant withholds from the join is not refused here. A firing
  over a mark route is placed whatever exception is stated, and each
  `siblingDisjointException` over the route's pair places a guard defeat of the
  conclusion, as for a `disjoint` antecedent (`chain/separation-guard-placements`). A
  context below the exception's that believes a denial of the exception believes the
  firing (`a-separation-denial-firing-is-believed-below-a-denial-of-its-exception`).
- **An arriving membership re-joins the rules it can satisfy.** The rule index files the
  antecedent under `[:not T]`, which `(S x)` does not trigger.
  `chain/separation-denial-rejoins` reads the stored `[:not T]` keys a declaration
  separates from `S`, and re-joins each such rule with the literal's variable bound to
  `x`. A lazy-forward rule among them owes its readers a re-join (`chain/lazy-readers`).
- **A separation moving re-joins the rules in full.** A sentence that moves separations
  (`tax/sentence-separation-ends`) queues `:all-rejoin` for each rule with a `[:not T]`
  antecedent whose `T` lies below an end, above an end, or apart from an end by a
  declaration (`special/requeue-separation-denial-rules`). The settle re-decides every
  firing of the rule and re-joins its extent. The queue holds the rule alone, so the
  readers of a lazy-forward rule a separation moves are not re-joined.

`closure_join_test` asserts the arrival orders, the withdrawal by each ingredient, the
`:monotonic` edge rule on both sides, the exception and a denial of it below its context,
and an edge between two marked types.

## A type an application's function declares

`ResultTypeProver` answers `(k (F a…))` from `F`'s `(result F t)` and `(resultArg F n)`
declarations ([nat.md](nat.md)), and no stored fact holds the membership of an application
that is never minted, such as `(YearFn 2000)`. A forward join answers the same literal
(`chain/result-type-antecedent?`): `chain/solve-result-type` reads the stored declarations
of the application's function and yields one solution per declaration whose type is `k` or
below it in the global `genl` closure. The declaration is the firing's antecedent, and a
type below `k` goes on the firing as a closure link, so placement witnesses the edges as it
does for a matched sub-type fact. The arm answers a ground application only, and the
planner holds a written application until its variables are bound
(`chain/result-type-est`). A declaration or a `genl` edge arriving re-joins the rules
with an antecedent written over the application (the table in [Full re-joins on an arriving datum](#full-re-joins-on-an-arriving-datum-chainrejoin-in-full)).

An antecedent written `(k ?x)` reads the declarations too, over the applications the KB
mentions. The arm reads the antecedent as the rule writes it (`written-antecedent`).
Bound to an application, the literal answers from the declarations. Unbound, it yields
each ground application of a function a declaration types at or below `k` that a believed
stored fact mentions (`chain/mentioned-applications`), beside the stored members the
matcher yields. The arm reads a `(k ?x)` only when a stored declaration types an
application at or below `k`. `chain/result-type-uppers` holds those types: each `t` of a
`(result F t)`, each symbol at a `resultArg` position of an application a stored fact uses,
and every type above one. It reads no belief and is resident by the change clock. It reads
the `resultArg` symbols off the application-argument index
([indexing.md](indexing.md#the-application-arguments)), one name-set read per
declaration, whatever the count of facts using the function's applications (`lein perf`'s
`result-arg-re-mention`). The index counts an attitude's payload as a use, so the set can
hold a type no answer of the arm reaches, and the arm then answers nothing. Any other `(k ?x)` is a matched
literal, as on a KB with no result declaration, and a rule over it pages no declaration
(`record_fetch_cost_test/a-type-antecedent-no-declared-type-reaches-pages-no-declaration-per-rule`).
Either answer owes a mention of the application (`chain/owe-mention`), which
`planned-join` settles on each row (`chain/settle-owed-mentions`). A row whose handles
already hold a fact naming the application stands. Any other row takes one row per
mentioning fact, which joins the firing's antecedents. The firing therefore goes with the
last fact that mentions its application, and a rule whose type literal is its only binder,
`(time ?t) → (timeOf ?t ?t)`, stores one conclusion per mentioned calendar term. The
planner holds the literal until another antecedent binds `?x`, ranked or not
(`:end-vars`), when one that is neither an open type literal nor computed can. A firing
so reads the mentions of the applications its trigger reaches and no other
(`context_nat_test/a-link-to-the-calendar-reads-no-other-fact-naming-a-time-in-the-month`).
A mention is a use as `named_application` reads one: the payload of a `natFormula` or
`rewriteOf` fact, a quoting function's arguments and a modal attitude's payload are
syntax, so none of them is a mention.

The prover and the join both read the value's existence when the type `k` is
existence-bounded at the asking context (`existence/existence-bounded-positions`). The
answer then requires the context's time to overlap the value's existence factors visible
from that context (`existence/existence-visible?`, [time.md](time.md#reading-a-membership-through-the-values-existence)).
No visible bound is no restriction (`Forever`), a KB storing no existence mark answers
as before, and a type that is eternal or not existence-bounded is unaffected. The prover
reads the query context's time through `res/read-times`, so an unwritten slice answers
by the read hint. In the forward join the rule's context is the goal context; each
placement context is also checked (`place-conseq`). A bound arriving after a firing drops
the justifications the bound blocks at their conclusion context
(`chain/drop-blocked-result-type-firings!`), and a bound or classification departing
re-joins the rules `chain/result-type-rejoin-handles` names in the settle pass. A
`result` on a non-reifiable function with no visible bound keeps answering its type, and
nothing is minted on `result`.

Three arrivals start the joins no trigger reaches (`chain/result-type-seeds`), each
binding `?x` to an application with its mentions as the candidates the settle reads:

| datum | rules joined | over |
|---|---|---|
| a fact mentioning an application `(F a…)` | a `(k ?x)` antecedent with `k` at or above a type `F`'s declarations give it | that application, the fact its mention |
| a `(result F t)` or `(resultArg F n)` declaration | the same | each mentioned application of `F` |
| a `genl` edge or cover installing `[s t]` | a `(k ?x)` antecedent with `k` at or above `t` | each mentioned application of a type at or below `s` |

A mention starts only the rules over its application's declared types, and a declaration
starts only the mentions of its function, so the work an arrival adds grows with those
rules and mentions, not with the KB. A fact holding an application first reads three O(1)
counts (`nat-read/any-result-declarations?`) on every KB, the `:compound` budget in
`assert_cost_test`. An edge first reads the rules on `t`, the read its re-join takes. An
edge whose `s` no declared type reaches reads no mention (`chain/result-type-uppers`).
`computed_support_test` asserts each ingredient
arriving last, the withdrawal by the declaration, by the edge and by the last mention, and
both variable forms in every arrival order.

A fact naming a fresh calendar term `T` stores three sentexes: the fact, `(timeOf T T)` and
`(uninterrupted_time T)`, the three a stated `(time_point X)` stores. Each further fact
naming `T` re-joins the rules over its declared types and adds one justification to each
conclusion they place, so `(timeOf T T)` holds one support per fact naming `T`. Adding the
nth support reads the dependents of the justification's rarest antecedent, not the n−1
supports before it ([What a run pays per witness](#what-a-run-pays-per-witness-chainagenda-arrivals)).
At n = 100, 1000 and 2000 the nth fact reads one support, three dependents and six
justifications from the network. `lein perf`'s `calendar-re-mention` holds the 4000th fact naming one
moment to the cost of the 100th
(`computed_support_test/a-conclusion-rests-once-on-each-mention-in-every-order-and-after-a-retraction`
holds the count of supports).

## A `stored` antecedent reads the stored sentexes

`(stored S)` holds for each believed, visible stored sentex whose sentence unifies
with the literal `S` on `S`'s own predicate. No closure, separation, computed answer,
lazy-forward rule or spec predicate's fact satisfies it. So `(stored (genl ?a
?b))` reads the stated edges and not the closure, and `(stored (disjoint ?a ?b))`
reads the stated declarations and none of the pairs the sections above answer. A sentex
on a symmetric or commutative predicate satisfies `(stored S)` in each argument order its
mark licenses, and the reordered reading rests on the mark, as a bare literal's does. So a
rule over `(stored (disjoint ?a ?b))` fires once for each order of a stated declaration.

- **A generator over a declaration a closure reaches uses it.** A generator whose
  antecedent reads the closure mints one rule per pair the closure answers, and every
  `genl` edge moves that set and re-joins the generator. Over the stored declaration it
  fires once per declaration and argument order, and the generated rule reaches the
  subtypes in its own antecedents, through a `genl` literal that reads the closure
  ([generators.md](generators.md)).
- **The forward join and the trigger read `S`.** The rule index files the antecedent
  under `S`'s key (`rules/antecedent-key`), and an arriving fact on `S`'s predicate
  triggers it. A fact on a spec of that predicate triggers nothing
  (`rules/stored-read-key`). In a join, `chain/join-stored-shape` takes the matcher's
  facts for `S` and runs no computing arm.
- **A query reads the store.** `provers/StoredSentenceProver` answers the goal from
  `res/matches-visible` and is authoritative, so the backward chainers agree with the
  forward join.
- **The planner prices it as `S`**, and prices `(monotonic S)` the same way:
  `plan/est-matches` and `plan/est-rows` read `S`'s counts, which bound the stored subset
  from above. A selective `(stored (dog ?x))` therefore leads an open `(stored (?p ?x))`.
- **It is refused where it would mean nothing.** An asserted `(stored S)`, one in
  a consequent, one under a `not`, and one over anything but a literal are refused at
  assert.

`closure_join_test` asserts the stated edges in both arrival orders, the query, a
`disjoint` over an inherited and a partitioned pair, a spec predicate's fact, and the
refusals. `plan_test` asserts the pricing.

## A `monotonic` antecedent reads the routes held at `:monotonic`

`(monotonic (genl x y))` holds for each pair the `genl` closure joins through edges a
reader holds at `:monotonic`. A `:default` edge does not contrapose, so a rule that
concludes from a denial of the upper type reads its edges this way, as the negative fan
does ("Under a negation the fan reverses", [Predicate subsumption in
matching](#predicate-subsumption-in-matching)).

- **The join reads the closure alone.** `chain/join-stored-shape` answers the literal
  from `chain/solve-closure` and from no stored edge, and records each pair as a closure
  link carrying `:strict`. An arriving edge seeds the trigger with that link too
  (`chain/closure-trigger-seed`).
- **Placement holds the link at `:monotonic`.** `chain/strict-links` puts the link beside
  a negated literal's contrapositive ones, so each placement names a path whose every
  edge `res/holding-class` reads `:monotonic` (`chain/strict-witness`). A firing over a
  `:default` path places nothing, and one whose `:monotonic` supporter is stated in
  another context lands below that context.
- **A query reads the same closure.** `provers/MonotonicReadProver` answers the goal from
  `tax/contrapositive-closure` at the asking context.
- **The rule index files it under `genl`** (`sx/read-literal`), so the closure re-joins
  reach it as they reach a plain `genl` antecedent.
- **It is refused where it would mean nothing.** An asserted `(monotonic S)`, one in a
  consequent, one under a `not`, and one over anything but a `genl` literal are refused
  at assert.

`closure_join_test` asserts the read over a `:default` and a `:monotonic` edge, the
placement below a `:monotonic` supporter and its retraction, and the refusals.

## Backward chaining

**Two chainers**, both type-aware (specificity) and context-aware (`matches-visible`):

- `prove` — a `loop`/`recur` DFS over an explicit goal stack, with a per-path `seen`
  set of variable-collapsed goal keys so recursive rules terminate. A key keeps its
  *ground* arguments, so a recursion that walks a chain keeps expanding while one that
  re-asks the same open goal is cut. `provable?` is the boolean form.

  The key alone cannot see one recursion: a rule that nests a function application
  around a head variable — `(implies (p (SuccFn ?x)) (p ?x))`, range-restricted and
  legal — asks `(p (SuccFn A))` of `(p A)`, then `(p (SuccFn (SuccFn A)))`, each a
  goal nobody has asked. So the guard has a second half, a **term-growth ceiling**:
  a subgoal whose arguments nest compound terms more than `:max-term-growth` levels
  (`res/default-max-term-growth`, 8) deeper than the deepest term its own path has met
  is cut exactly as a repeated key is — its stored matches still read, its expansion
  refused. What the ceiling refuses is nesting a **rule invented**, and the basis it
  measures against is what makes that distinction: the query's own depth to start with,
  raised whenever a leaf match binds a deeper *stored* term (`res/grown-term-base`) and
  never by a rule expansion. So structural recursion that *shrinks* a term (walking a
  list, counting a numeral down) is never touched at any depth; a query over a deeply
  nested term starts from that depth; and a conjunct handed a deep individual by the
  conjunct before it measures from that individual rather than from the query — without
  which reordering a conjunction could change the answer set, where
  [planning](#conjunctive-query-planning-vaeliiimplplan) promises it changes only the
  cost. The store holds finitely many terms and each is finitely deep, so the basis a
  path can reach is bounded and the search still terminates on the data.
- **the node engine** (`vaelii.impl.inference`) — a frontier of whole conjunctions
  ordered by cost, described below. `core/query` routes to it when given a
  `:max-depth`.

### The loop guard's scope is the subtree, not the frame

The `seen` set guards a goal against re-expanding **itself, below itself**. That is a
claim about a path, and a frame is not one: `prove-from` expands a goal by pushing a
single frame holding both the rule's antecedents and the conjuncts still queued behind
the goal, and those queued conjuncts are **siblings** of the expansion, not descendants
of it. [why not scope the guard to the frame](defenses.md#the-loop-guards-scope-is-the-subtree-not-the-frame)

So the scope an expansion started from is **restored at the point that subtree ends**,
by a marker pushed behind the antecedents: one stack entry per firing, the same
mechanism and the same cost as the `exceptWhen` guard. The guard stays a statement about
descent, which is the only thing it is sound to be, and the order conjuncts are tried in
is free — reordering them cannot change which one claims a key first.

### Answers belief has already decided against

A backward chainer filters *rules* by belief (`res/rule-believed?`) and *facts* by belief
(`res/matches-visible`), and an answer that is neither — a conclusion reached by opening a
rule — would pass both filters untouched. So a conclusion the JTMS holds **defeated** —
`(flies Tweety)`, derived from a default and beaten by a monotonic `(not (flies Tweety))`
— could be re-derived by opening the rule that concluded it and proving it again, and the
proving levels would answer both sides of a clash belief has settled.

The contract is that they do not: **the proving levels agree with belief.** Belief has
decided that datum is OUT under the current state, and a chainer that reads it IN is not
answering a harder question, it is answering a stale one. So an answer a **rule expansion**
produces whose instantiated sentence names a stored sentex that a nogood's defeat in force,
or a placed conflict, removes at the query's context is not produced — neither as a
top-level answer nor as an intermediate one a further derivation would read
([why its other derivations are not a second chance](defenses.md#a-defeated-datums-other-derivations-are-not-a-second-chance)).

Four things about the structure of it:

- **The check is where the answer becomes ground**, not over the top-level results. In
  `prove` that is a marker pushed behind the rule's antecedents, the third use of the same
  mechanism the `exceptWhen` guard and the loop-guard scope already ride; in the node
  engine it is a goal recorded on the child and asked in `step!`, where the guards are
  asked, for the same reason — that is the moment the argument is complete. A top-level
  post-filter would leave a defeated *subgoal* answer feeding a rule above it, and the
  second rule would derive from a datum belief had thrown out.
- **A defeated *premise* a rule re-derives from other believed premises is decided the same
  way**, deliberately: the defeat is a claim about the datum, not about one derivation of
  it, so a second route to the same sentence reaches the same OUT. Retract the defeater and
  the datum revives, and both chainers answer it again with nothing else having changed.
  A guard defeat is a claim about one firing (naf.md, "A guard defeat removes one firing,
  not the sentence"), so it removes no answer a rule expansion produces; the expanded
  rule's own `exceptWhen` is asked at the query's context.
- **Only `defeated`.** The other two non-belief states are handled elsewhere and are not
  folded in: a `blocked` justification is swept, so nothing survives for a chainer to find,
  and a `superseded` spelling is displaced by an equality merge, which the goal rewrite
  applies before any prover sees the goal ([equality.md](equality.md)).
- **It costs a KB with no contradiction nothing.** `res/defeated-index` is read once per
  query and is **nil** when no defeat is stored and no placed `contradicts` stands beside an
  `except`. It holds the targets of the stored defeats, and the members of the placed
  `contradicts` while an `except` is stored, and no nogood candidate
  (`backward-query-beside-candidates`). A goal whose functor no target carries is never
  checked. So no marker is pushed and no node records
  anything unless a defeat on that predicate is actually in play. Laziness and the anytime
  budget are untouched: the check is one lookup at a frame that was going to be popped
  anyway.

`defeated_goals_test` asserts it on both engines, and `ask` needs none of it — level 6
expands no rule and reads belief.

The same answer-level filter drops a conclusion the argument declarations hold inert. The
conviction the forward chainer places the conclusion under is asked at the same moment,
with the same two mechanisms, and an answer it holds is not produced
([argtypes.md](argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)).

Both engines find a goal's candidate rules through `res/concluding-rule-handles` —
the consequent index over the goal functor's spec closure, narrowed by the goal's argument
heads, plus the variable-consequent catch-all. A goal whose **functor is a variable**, `(?p Tom ?y)`, names no bucket and
any rule may conclude it, so there the candidates are every rule, enumerated off the
antecedent index, and `subsuming-unify` binds `?p` per rule to the consequent's
functor ([indexing.md](indexing.md), "The rule index"). Fact matching already answers
the open functor through the argument roots; rule expansion answers it the same way.

`ask` is **not** a third. It is the prover registry, and no member of the registry
expands a rule — which is what makes it the thing a closed-world reader can run from
inside a relabel loop, and what makes its cost a property of the goal rather than of
the rule graph.

`core/query` is the entry point in front of both, and `:max-depth` is the whole of what it
decides. A depth and it is the node engine, bounded there. No depth and it is the
registry alone — through `ask` for a single literal, and for a **conjunction** through
the DFS at depth 0, which is the registry as a leaf under a bound admitting no rewrite.
That last case is not a third semantics but the same one: a conjunction needs no rule to
be a conjunction, it needs its bindings threaded across conjuncts, and one `ask` per
literal cannot do that.

### The two side by side

They differ in **what a unit of work is** — a stack frame, or a whole conjunction — and
almost everything else follows from that.

| | `prove` (the DFS) | the node engine |
|---|---|---|
| **state** | an explicit goal stack | a frontier of nodes |
| **unit of work** | one stack frame | one whole conjunction |
| **structure** | path | set |
| **recursion** | `loop`/`recur`, heap | `loop`/`recur`, heap |
| **leaf** | the registry under `prove`, or any `:leaf-solver` | the registry under `prove` and `query`, or any `:leaf-solver` |
| **conjunctive query** | yes, a vector | yes, a vector |
| **laziness** | the loop is eager; `prove-seq` drives it lazily a solution per pull, and `prove-within` bounds and resumes | lazy, one node per pull |
| **termination** | per-path `seen` + the term-growth ceiling **+ optional `:max-depth`** | **the depth bound**, and nothing else |
| **deep chains** | 2000 fine | bounded by depth |
| **variables** | one flat map + `freshen-rule` | a namespace per node |
| **repeat work** | re-derives across branches | claimed keys, globally |
| **duplicate answers** | possible | deduped |
| **order** | rule/index order | a **policy** (`tactics`) |
| **continuation** | the goal stack | the session, a value |
| **artifacts** | dead ends (`*dead-end*`) | the whole search tree |
| **returns** | binding maps | binding maps |

**The leaf is a parameter, and it is where the two stop being about rules at all.**
`prove-from` and the node engine both take a `:leaf-solver` — how a literal the search
will *not* rewrite gets answered. nil is `matches-visible`, the stored facts.
`core/prove` and `core/query` pass `provers/solve-goal`, so a goal or an antecedent is
answerable by transitivity, an evaluable, a calculus or an inferred argument type, and a
backward search never finds less than `ask` does for the literal it stops at. There is no
chainer that exists only to reach the registry, and neither leaf itself expands a rule.
[why](defenses.md#the-leaf-must-never-itself-backchain)

Public positive `rewriteOf` rule heads use the same representative normalization as fact reads.
Both engines bind the raw rule body first, then compare the head's canonical endpoints
with the caller's goal before dependent guards or conjuncts consume its outputs. This
also covers a variable-predicate head whose body selects `rewriteOf`. The binding step
is internal search state, not a stored fact or an extra antecedent in a proof tree.

**Conjunct order is not a thing either of them can observe.** A rule's antecedents are
put into canonical order at *storage* (`sentex/canonicalize-rule`), so the same rule
written with its recursive literal first and last stores identically, and both engines
return the same answer set for either spelling with the ranking on or off.
"Left-recursive" is not a state a rule can be in here; `plan` places the recursive
literal last, which keeps the *cost model* from re-introducing one, and that placement is
not itself behind `plan/*enabled*` — see [the switch](#conjunctive-query-planning-vaeliiimplplan).

**Neither answer is a justification.** By default both return binding maps and nothing
else, and a backward answer is *ephemeral*: it is not stored and has no handle. `query`
under **`{:proof? true}`** changes the result shape to `[{:bindings … :proof …}]` and
hands back one justification tree per answer (`:goal` / `:via` / `:because`). It needs a depth — without one no rule was expanded and there is
no derivation to show — and the tree is a record of that search, not a stored
justification anything else can read. `proof-tree` replays the answering node's chain of
rewrites from the query's conjuncts. Where the collapse folded two copies of a literal into
one, the kept literal stands for both leaves, and a later rewrite of it grows each of them
with the same rule node, so the tree's `:leaf` goals are exactly the answering node's
literals. `why` / `why-not` explain a **stored** belief by
reading the JTMS, which is a different question about a different object: what forward
chaining and `assert` left behind, not what a query just computed.

**Which to reach for.** `prove` terminates on the *data*: a chain of length n finishes
after n steps whatever bound it was given, so it answers a derivation deeper than any
number you would have guessed — the one ceiling it carries is on how far a subgoal's
*terms* may grow past the query's, which no stored fact can answer past anyway. Both
engines run bounded and resumable under `prove-within`; `prove` is the only
one that reports dead ends, which is what abduction listens on (`abduce`). The node
engine trades a hard depth ceiling for set-at-a-time evaluation: its residual stays
symbolic, so its node count is a function of the rule graph rather than of the data, and
a frontier is a thing you can *order*.

**Measured, on the same KBs** (`lein bench-tactics`, and the table further down):

| | `prove` | node engine |
|---|---|---|
| open query, wide data | baseline | **2–6× faster** |
| bound query | **baseline** | 2–4× slower |
| conjunctive query | **baseline** | 2–3× slower |
| time to first answer, shallow needle | **baseline** | 1.4× slower |
| time to first answer, deep needle | baseline | **on par** (1.01×) |

The pattern is one thing said twice: **the node engine's advantage is throughput and the
DFS's is latency.** A symbolic residual amortizes over many answers, so it wins where
there are many; a needle has one answer and nothing to amortize over, so the path
engine's straight dive wins — but only while the derivation is shallow enough that it
does not start re-deriving across branches, which is gone by depth 6.

Both evaluate a **deferred** antecedent (`different` / `evaluate` / `unknown`) by
*computing* it through the registry (`res/solve-deferred`) rather than matching or
expanding it. `resolution` sits below `provers`, so it reaches `solve-goal` through
`wiring/solve-goal` (resolved once into a `delay`) rather than on a thread binding, which
would be lost inside a lazily realized seq. Without this, a chainer silently proved nothing
for a rule with such an antecedent while forward chaining honoured it (docs/naf.md).

### One search scope per run (`observe/with-search-scope`)

A search opens two things for its length and closes them after: the resident-value
**held values** (`observe/*held-values*`) and the transitive-closure **memo**
(`observe/*reach-memo*`). They travel together because a search is where both problems
appear at once — a rule's join solves one antecedent per binding of the join variable,
so the closure walk repeats over nodes those bindings share, and a caller placing
conclusions as it consumes the join would otherwise re-derive a network per solution.

Forward chaining binds the held values per agenda datum (`chain/process-datum`). Holding
them fixed is the fixpoint and not an approximation of it: an immediate-consequence step is
computed from one state by definition, and what a step enables is picked up by the next
round and not mid-step. A join over one network keyed on the change clock alone would
re-derive that network per solution and join half its bindings against a state the other
half never saw. The scope is therefore never wider than the thing whose answer must come
from one state. The change clock counts every write to one store, through any KB value open
over it, and a fork's adds its base's. It is coarse by design: a finer one would need a
judgement at each choke point about which caches a change concerns, which is the judgement
that gets a cache wrong, so a clock-keyed reader re-derives more often than it must and
never less.

The scope is one **search step**: one `prove-from` call (a `loop`, eager throughout) and
one node expansion for the node engine (`step!`, which reduces its solutions to a vector
before returning). Both compose with an outer scope rather than shadowing it, so a nested
expansion shares what its parent already paid for. The macro's one precondition is that
its body be **eager**: a lazy seq escaping the scope realizes later with the bindings
gone, which for the memo is a silent slowdown and for the held values is a join against a state
that moved.

A step rather than a query, because that precondition and laziness cannot both hold any
wider. `prove-seq` drives the loop in several calls, so a lazily consumed search opens one
scope per pull: the memo starts empty each time and resident values are re-read rather
than held across the seq. That is sound for a read — a query mutates no belief, so there
is nothing for the held values to hold still against, and what it provides there is only that a
consumer placing conclusions off the seq joins against one state per segment. An eager
`prove` keeps one scope and pays for the memo once, which is why it remains the call for
wanting the whole answer set.


### Each rule instance gets its own variables

A rule's variables are the rule's own, and every *use* of it needs a private set. Both
chainers here thread **one** binding map down a derivation path and hand it to every
expansion on that path, so the second use of a rule meets its own first use's bindings:
`(anc ?x ?z) :- (parentOf ?x ?y) (anc ?y ?z)` expanded twice asks `unify` to make `?x`
both the grandchild and the child. It cannot, the branch is dropped, and an ancestor
query answers at distance one — a wrong answer, not a slow one. The same collision
reaches sideways: an inner rule with a variable the outer rule has not bound yet (an
existential in its antecedent) binds the outer rule's still-unsolved conjunct.

Colliding is the normal case, not the unlucky one. A stored rule is spelled `?var0
?var1 …` (`sentex/canonicalize-rule`), so every rule in the KB draws its names from one
small pool — and a caller may write those names too.

`res/freshen-rule` renames each instance clear of every name already in play on the
path: what the bindings speak for, the goal's own variables, and the conjuncts still
queued (outer rules' unsolved antecedents). Each frame carries that set, extended by what
the frame adds, so an expansion reads it without walking the path. A renamed `?v` is
`?v'N`, N the size of the set, rather than a gensym, so the binding maps `prove` returns
are the same on every run of the same query. The set gains every name minted on the path,
so N differs at each renaming, and an expansion of a chain n deep costs the same at its
end as at its start. Nothing is renamed when nothing clashes, which is the top-level
expansion of every query and every rule used once per path.

The node engine has no such shared map — every node carries a namespace of its own, and
a rule is numbered *past* the node it rewrites, so the two are disjoint by construction
and nothing has to be renamed apart. Rule variables are internal to an expansion; once
the argument is complete they name nothing the asker knows, and letting them out is how
they collide. The node's `:answer-terms` is the only record of what the asker called
its variables, which is why reading an answer out is resolving those terms and nothing
more.

`prove` also carries the extension point **abduction** listens on, `res/*dead-end*`: an
observer of the subgoals it could neither match nor expand ([abduction.md](abduction.md)).

## The node engine (`vaelii.impl.inference`)

The other chainer is **path**-structured: `res/prove` / `prove-from` walks an explicit
goal stack. This one's state is a set of **nodes** ordered by cost, where a node
is an entire conjunction plus everything accumulated to reach it, and expanding one is a
single rewrite:

```
node:   [ L₁ … Lᵢ … Lₙ ]                    σ
rule:   A₁…Aₖ ⟹ C,   with  b = unify(Lᵢ, C)
child:  [ b(L₁) … b(Aᵢ…) … b(Lₙ) ]          σ ∪ b
```

The rule's antecedents under the head unifier are the **residual** — what is left to
prove if this rule fires — spliced in where `Lᵢ` was. Applied repeatedly that is the
whole search: every node is the query rewritten through some sequence of rules, and a
node whose conjunction solves against facts alone is a completed proof. Popping a node
does two things in order: solve its conjunction inline at depth 0 (`plan/order` over
`matches-visible`, with a deferred literal computed through the registry and never
rewritten), then build its residual children.

Three things it does differently, each because a node has no rule frame to hide in:

- **Every node is a canonicalized conjunction** (`sentex/canonical-conjunction`), so each
  node has a variable namespace of its own: `?var0 ?var1 …`, numbered by first occurrence
  across the whole conjunction. A rule is numbered **past** the node's variables before
  anything is unified, which makes the two namespaces disjoint by construction — a stored
  rule is spelled the same way, so without that step every rule would collide with every
  node and with every other rule. The alternative, one namespace threaded down a
  derivation, and what canonical numbering buys, is
  [defenses.md](defenses.md#the-node-engine-canonicalizes-each-node-rather-than-threading-one-namespace).
- **A guard is asked at the node's own solve**, which is the moment the argument is
  complete. `prove` reaches that moment by pushing a marker behind the antecedents; a
  node is already there.
- **Rewriting runs left to right and never backwards.** A conjunction is commutative, so
  rewriting literals 1-then-2 and 2-then-1 reach the same node by two routes; without a
  canonical order the frontier carries every interleaving.

**Depth is per literal**, not per node: each conjunct carries its own remaining budget,
decremented only for the one actually rewritten, so the conjunct expanded first cannot
spend the whole allowance the way a single per-frame depth lets it.

**A repeated conjunct collapses to one.** The splice can put a literal into a
conjunction that already holds it, and conjunction is idempotent, so the two spellings
are one question under two keys. The kept copy takes the **largest** depth of the copies
folded onto it, because a deeper copy admits every rewrite a shallower copy admits. The
rewrite start then moves back to the position a copy folded onto, which is what makes that
depth reachable. The child's rewrite record keeps the collapse map (`:slots`, the kept
position each spliced literal landed on), which the proof replay reads. Without the
collapse a rule graph containing a cycle adds a conjunct per turn. `inference_test`'s three-rule cycle (`(alpha ?x) ∧ (beta ?x) ⇒ (paired ?x)`,
and `paired` concluding each half) runs dry at depth 6 in under 200 nodes with the
collapse, and the test asserts that bound.

**A residual that asks its own goal again builds no child** (`restates-goal?`). An
`intersection` generates a rule whose consequent is a spec of each of its antecedents, so
`(event ?x) ∧ (spatial ?x) ⇒ (spatial_event ?x)` answers the goal `(spatial X)` through
`subsuming-unify` and splices `(spatial X)` back into the child. The same holds for a
residual literal that asks a spec of the goal over the goal's arguments: `(closed_expression
X)` in place of `(expression X)`. Such a child is dropped when the restating residual
literal lands at a depth no larger than the goal's, the collapse raised no carried
literal's depth, and the child's rewrite start lies at or right of the parent's. Each answer
of that child derives the goal within the depth the parent gave it, and the shallowest such
derivation reaches the answer through a sibling, because its top rewrite does not ask the
goal again. A carried literal equal to the goal does not count: a conjunction holding two
copies of one goal would drop the rewrite of each. `inference_test`'s
`a-residual-that-asks-its-own-goal-again-builds-no-node` asserts one node per depth at
depth 8.

**A dead conjunct prunes the node** (`dead-literal?`). `step!` drops a child when one of
its literals is a positive atomic literal with a non-variable symbol functor and at least
two arguments. The literal must have no candidate rule (`provers/candidate-rules`), no
stored match (`rewrite-query/fact-matches`), and no registered prover that could answer it
(`provers/prover-answerable?`). No descendant can answer such a literal: another
literal's rewrite can only instantiate its variables, and the literal has no rule, no
stored match and no prover under any instantiation. A deferred literal, a formula head, a
dotted or negated sentence, a variable- or compound-functor literal, a unary literal, a
nonground rewrite endpoint (`rewrite-nonground-endpoint?`) and a rule-head step are never
pruned. A prover or the registry may answer them once their inputs are bound.
`prover-answerable?` reads the functor against each registered prover's claimed functors,
the `:modal` mark and inherit positions a prover reads, and answers true for a prover
whose answer set it cannot name. The `:transitive`, `:symmetric`, `:reflexive` and inverse
provers apply to the goal as written, so `applicable-provers` decides them. A ground `genl`
that does not hold now expands one node instead of searching through the rules concluding
`genl`: the lifting rules' residual holds a `chosenVersionOf` or `versionOf` conjunct no
fact, prover or rule answers. `search-tree` runs the search `query` runs and prunes too.
`why-not`'s nearest report asks the node engine for the unpruned tree (`:prune-dead?
false`), because the rules that nearly fired are the rewrites whose dead child was
dropped. `inference_test`'s `a-ground-genl-over-an-unmatchable-lifting-rule-completes-empty`
and `a-ground-genl-between-predicates-that-does-not-hold-completes-empty` assert the two
shapes. `a-literal-whose-only-match-is-a-spec-stored-fact-is-not-pruned`,
`a-rewrite-endpoint-another-literal-binds-is-not-pruned` and
`a-deferred-literal-bound-by-the-rest-of-the-node-is-answered` assert the soundness
boundaries. `every-arrival-order-of-the-modal-mark-kb-is-prover-answerable` and
`every-arrival-order-of-the-inherit-declaration-kb-is-prover-answerable` witness the
`:modal` and inherit fallbacks, and `an-unnamed-prover-makes-a-goal-prover-answerable` the
unnamed-prover path.

**An interrupted thread stops the search between two expansions.** `step!` reads the
thread's interrupt flag before it pops a node and throws `InterruptedException`, leaving
the session as it was, so `future-cancel` on a running `query`, `query-status` or `argue`
stops it within one expansion. No code inside an expansion reads the flag.

Dedup is global rather than per-path — a key is claimed with a compare-and-set before a
node is enqueued, and a second arrival at an equivalent node is dropped. The key is the
node's literals, their depths, the map back to the asker's variables, the **set of
pending guard identities**, the goals answered on the way that belief may have defeated
(`:derived`), and the rewrite start. Identities, not a count: two distinct
rules each carrying its own `exceptWhen` can rewrite one goal to the same canonical
residual — through the `genl` fan — and a count reads those two children as one key, so
the second is dropped before it is enqueued and every answer only its exception admits is
lost. Each guard carries the rule it came from, which is what makes the two keys
distinct. The literals need no renaming to compare: they are
*already* canonical, which is what canonicalizing them is for, so two alpha-variant
conjunctions are one key with nothing further done about it. The map is in the key
because one conjunction can be asked **on behalf of different answers** — one path's
`?var0` is the asker's `?x` and another's is `?y` — and collapsing those loses an answer
set.

The price of a namespace per node is that nothing crosses between two of them for free.
Each node carries `:answer-terms` — the asker's variable to the term it stands for in
*this* node's numbering — and every rewrite **pushes** that map forward (`push-terms`):
each term is substituted through the head unifier, then renamed into the child's
canonical numbering. A **term** map rather than a variable map, because a rewrite can
*ground* what the asker asked about — unifying `(flies ?var0)` against a rule head for
the goal `(flies Robin)` leaves a child conjunction with no variable in it — and a map
carrying only the surviving variables would drop the answer at exactly the rewrite that
produced it. A solution is read out by resolving those terms against it
(`resolve-terms`); each pending guard carries a map of its own rule's names, pushed by
the same call and resolved the same way when the guard is asked.

The renaming half is `sentex/rename-vars`, applied in **one pass** — these maps are
permutations, and canonicalizing a query that already uses the canonical names, crossed
over, yields `{?var0 ?var1, ?var1 ?var0}`, which the chasing `res/substitute` would
follow forever (it raises `StackOverflowError`, which `canonical_vars_test` asserts). A
renaming and a substitution look alike and cannot share a function.

Answer projection falls out of this rather than being enforced: a rule's own variables
are named by nothing above the rewrite that made them, so `:answer-terms` has no key for
them and they are dropped on the way up. There is no basis to carry and nothing to
exclude by name. The unifier binds *our* variable to the rule's (`subsuming-unify` tests
the goal side first), which leaves the rule's variable carrying our identity — so each
rewrite records the aliases it created, or the link to the parent is dropped silently and
an answer goes with it.

### What it provides, and what it costs

The residual stays **symbolic** — `(anc ?y ?z)` is rewritten once, not re-asked per
binding of `?y` — so the node count is a function of the rule graph and the depth bound
and not of the data. Each node's conjunction is one planned join rather than a
tuple-at-a-time walk, which is where the engine's advantage on an open query comes from.
A **bound** query loses, because the rewrite ignores what the caller already knows and
computes the relation before filtering it, and a conjunctive query loses further. The
measurement, and why the engine is a second chainer rather than the DFS replaced, is
[defenses.md](defenses.md#the-node-engine-is-a-second-chainer-not-the-dfs-replaced).

### Which node pops next is a policy (`vaelii.impl.tactics`)

The frontier is a priority queue, so the ordering is a **number** rather than a
structure. That number is four additive terms:

```
estimate(node) = Σ literal-cost(Lᵢ)                     what the conjunction costs
               + size-penalty × |literals|              shorter conjunctions first
               + depth-sign × depth-weight × Σ dᵢ       rewriting allowance left
               + tree-sign  × tree-weight  × tree-depth search-tree level
```

The base term is the KB's own cost model and not a second one: `plan/explain` summed, so
each literal is estimated under the variables the literals ahead of it bind and the total
equals what `core/query-plan` prints for the same conjunction. One model, two readers.
The join *inside* a node stays strategy-blind (`plan/order` alone), because a complete
search has to visit the same literals whatever order nodes pop in.

A tactician is a pair of signs and a child bias, nothing more:

| tactician | depth | tree | pops first |
|---|---|---|---|
| `:cost` | 0 | 0 | the cheapest conjunction, and nothing else — the identity policy |
| `:budget-first` | −1 | 0 | the node with the most rewriting allowance left |
| `:ground-first` | +1 | 0 | the node closest to spending it, hence nearest to ground — **the default** |
| `:breadth-first` | 0 | +1 | level order |
| `:depth-first` | 0 | −1 | the deepest node — a dive |
| `:removal-first` | 0 | 0 | + a productive node's children sink |
| `:transformation-first` | 0 | 0 | + a productive node's children rise |

The last two act through a **child bias** — a large additive number applied at enqueue,
so `+bias` sinks a child behind the whole frontier without dropping it and `−bias` hoists
it. That is the only removal-versus-transformation distinction this engine has to offer:
a node solves its conjunction inline and rewrites it into children in one step, so there
are no two classes of child to choose between, only two readings of a parent that is
paying — finish it, or chase it. `:breadth-bias` scales the depth term for tuning without
a new tactician.

**Ordering is a cost decision and never a semantic one.** All seven return the same
answer set; only arrival order differs, and
`every-complete-tactician-returns-the-same-answers` is the regression test, with the whole suite
behind it, since `VAELII_QUERY_STRATEGY=breadth-first` beside `VAELII_QUERY_ENGINE=inference`
runs the whole suite under a different ordering and must be failing-set-identical. The one mode that
returns *fewer* answers is `:first-result?`, which stops a productive node building
children at all: it says so in its docstring, `tactics/complete?` reports it, the
portfolio refuses to race it, and the completeness sweep excludes it by name rather than
quietly failing on it.

Two knobs are off by default because they cost more than they decide. `:estimate-backchain?`
costs a literal through the rules that conclude it (`:first` takes the min — any one rule
suffices; `:all` the sum — a complete search runs them all; a repeated goal caps the
recursion). It exists because the index costs a **rule-only** predicate at zero, ranking
the most expensive literal in a conjunction as the cheapest — and it is a sub-search per
enqueued node, so it is asked only of a literal that still has allowance. `auto-strategy`
picks a tactician from the structure of the query in one index read: no allowance at all →
nothing to order; a conjunction or a literal several rules conclude → portfolio; one
route → dive.

`inference/portfolio-solutions` races whole searches and unions them. Its limit is the point
of it: **each racer is a complete search, so the union equals any single racer's answer
set** — diversity buys latency, not completeness. Racing is safe only because a query
here writes nothing; a search that wrote would have to stay out under the single-writer
contract (see [storage.md](storage.md)). Each racer runs with the write's `java.util` maps
unbound (the handle cache, the chain authority memo and the write record), so a race that a
prover starts inside a forward-chaining run leaves them to the writing thread. Each racer
reads the belief its caller reads: a race started inside a settle reads the belief the
settle is deciding, not the belief the settle holds for other threads
([storage.md](storage.md#the-single-writer-contract)). A race is
also not an *anytime* mode: it is driven to completion before it can be unioned, so it has
no partial answer to hand back, and `prove-within` drives the ordinary stream instead.

### Reading the search back (`search-tree` / `compare-tacticians`)

The tree outlives the search — a node registry keyed by allocation order, each node
recording the one rewrite that produced it — so `why did this cost so much` and `what else
was on the frontier` are reads of that state, not a second structure beside it
(`proof-tree` is the same idea for the path that answered). Two public reads expose it.

`core/search-tree` runs a **bounded** backward search for a goal and returns the tree as
data: every node the frontier reached, each with its itemized estimate
(`tactics/estimate-breakdown` — the same `plan/explain` numbers `query-plan` prints), the
rewrite that produced it, and the answers off it, each tagged with the node it came off. It
runs the search `query` runs — the registry as the leaf — so the tree and the answers
match `query`'s. It bounds its own work three ways: the depth bound the engine already
requires, a node-expansion budget (`inference/default-node-budget`), and an optional
wall-clock that reports `:timeout` rather than hanging — the engine's termination is the
depth bound and nothing else, so a wide frontier under a generous depth still stops.

`core/compare-tacticians` runs the same goal under several tacticians, each to completion,
and returns one row per ordering — its `tree-stats`, its wall-clock, and its answer *set*.
Because every tactician is complete, the sets must be identical; the rows let a caller
**verify** it rather than trust it, and read the latency each ordering pays for the same
answers. This is what the browser's `/inference` page tables (see [web.md](web.md)); both
reads return serializable data and hold no session, so the page works against a remote
daemon (`--attach`) exactly like every other read.

### What an ordering is worth (`lein bench-tactics`)

The validator runs every mode over one query set, checks each answer set against the
`:cost` baseline, and then measures. Its first result is the completeness invariant
showing up as a number: over seven backchaining-heavy goals **driven dry**, every mode
expands the same 480 nodes for the same 742 answers within 0.98–1.01×. An exhaustive
search is the same search whatever order it runs in, so ordering can pay only a consumer
that stops early.

Bounded, over ten goals on a 1200-fact / 400-rule layered corpus — at the first answer
(**ttfa**) and at the first fifty, against `:cost` as the reference:

| mode | nodes → 1 | ttfa | nodes → 50 | to 50 |
|---|---|---|---|---|
| `:ground-first` | **2.9** | **0.47×** | 13.9 | 0.93× |
| `:cost` + `:estimate-backchain? :all` | **2.1** | 0.52× | **8.4** | 0.82× |
| `:cost` + `:estimate-backchain? :first` | 2.3 | 0.60× | 13.7 | 0.82× |
| `:cost` | 5.3 | 1.00× | 28.3 | 1.00× |
| `:depth-first` | 4.5 | 1.03× | 40.8 | 9.54× |
| `:breadth-first` | 5.5 | 1.47× | 11.2 | **0.81×** |
| `:budget-first` | 9.9 | **15.87×** | 36.9 | 10.31× |

**The two columns want opposite orderings, and that is the finding.** Level order is the
best way to collect fifty answers (0.81×) and among the worst ways to find one (1.47×):
the shallow nodes are the cheap ones and enough of them are productive, which is exactly
the wrong instinct when the only answer is deep. `:budget-first` is the pathological case
in both directions — preferring the node with the most allowance left is preferring the
least-rewritten node, which is the one furthest from an answer, and it costs **15.9×** on
ttfa. A single fixed priority function cannot serve both columns, which is the whole
argument for the frontier order being a policy.

`:ground-first` is the best tactician on both first-answer columns and second only to
`:breadth-first` on both fifty-answer columns, and is therefore the default.

The **backchain estimate cuts nodes-to-50 by 3.4×** where a query has many answers:
without it a rule-only predicate costs zero and the frontier chases the literal that can
least afford it. On ttfa it buys fewer nodes but not much
time — with one answer to find there is nothing to amortize a sub-search per node over,
and its own cost lands on the critical path.

Two tacticians are **unexercised by this corpus** and read exactly 1.00×: `:removal-first`
and `:transformation-first`. Their bias applies to a productive node's children, and in a
stratified corpus a node produces answers precisely when its literals have reached the
band no rule concludes — so it has no children to bias. A predicate carrying both facts
and rules is what exercises them, which is what the unit test builds and this corpus does
not; the bench says so rather than reporting a tie as a finding.

### The needle: which *engine*, not which ordering

A corpus query has hundreds of answers, so ttfa on it is still a throughput measurement in
miniature. The test that isolates latency is a goal with **one** answer, deep, among
decoys that look identical to the cost model — each decoy chain bottoming out in a real
join over the haystack against a disjoint individual set, so it does index work and yields
nothing. The true rule is asserted between the decoys at every level, so no engine finds
it by insertion order. Time to that one answer, against `prove`'s DFS:

| needle depth | `prove` (DFS) | `ask` | `:ground-first` | `:cost` | `:breadth-first` |
|---|---|---|---|---|---|
| 3 | **0.52 ms** | 15.03× | 1.37× (28 nodes) | 1.79× (40) | 1.84× (40) |
| 6 | **3.11 ms** | 3.65× | 1.01× (74) | 1.23× (115) | 1.46× (121) |
| 9 | **5.60 ms** | 2.74× | 1.02× (128) | 1.27× (190) | 1.66× (214) |

The path-structured DFS is the right shape for a needle and the node engine's advantage
is **throughput, not latency**: a symbolic residual amortizes over many answers, and a
needle has one, so 74 node expansions buy a single binding. But the margin is a *shallow*
phenomenon — 1.37× at depth 3, gone by depth 6, where `:ground-first` ties it. Deep
derivations are where the DFS's own re-derivation across branches starts costing it back.

`ask` is the slowest at every depth, by 2.7–15×. It runs the whole prover registry per
subgoal, and a needle is precisely the query where none of the other provers can help.

### The bound is the termination condition

`inference/*max-depth*` is not a tuning knob, and its root value is **nil**: the node
engine refuses a query that names no depth rather than picking one. A residual grows a
conjunct per rewrite, and the claimed-key set cannot stop that — a rewrite naming a
literal the conjunction does not already hold yields a longer conjunction, and so a key
nothing has claimed. The DFS terminates on the **data** (it substitutes as it goes, so a
chain of length n ends after n steps whatever bound it was given, and a term a rule grows
past what the path has already met is cut by the term-growth ceiling); the node engine
terminates on the **bound**. So a derivation deeper than the bound is found by one and
not the other, and the depth a query needs is a property of the data, which is why there
is no default to pick.

Within the bound the two return the same answer **set**, which is what
`inference_parity_test` holds them to directly and what `VAELII_QUERY_ENGINE=inference`
checks across the whole suite at `:all`, failing-set-identical.

What the two do **not** share is multiplicity. The DFS returns one solution per
derivation, so a goal reachable two ways comes back twice with equal maps; the node
engine keys a `seen` set on the bindings, so two derivations of one answer are one
answer and the proof it hands back is the first found. Both spellings of that are
deliberate, and neither is a defect of the other — but it means **a caller counting
`prove`'s results rather than reading their set is reading an engine-specific number**.
`backward_test`'s multiplicity assertions therefore assert the multiplicity of the engine
in force — read off `tu/query-engine-override` — while its answer-set assertions are the
same under both, so the sweep runs every assertion and the counts agree. That is why
`*query-engine*` defaults to `:dfs`: two engines that disagree are worse than one engine
that is slow.

### Truncation is observable (`core/query-status`)

The bound has one silent failure mode. A query the depth bound cut short returns the same
empty (or short) seq as a query whose goal is genuinely unprovable, so a `:max-depth` set
one too low reads as "no" rather than "not deep enough" — and the missing behaviour
surfaces downstream, away from the bound that caused it. `core/query-status` reports it:
it runs the same search `query` does, at the same depth, and returns a map — the answers,
plus `:truncated?`, the phase timings, and the node engine's `tree-stats`.

`:truncated?` is set when the depth bound stopped a rewrite the search would otherwise
have taken. The node engine detects it where `children`'s `(>= depth 1)` filter drops a
rewrite site: a live literal at depth 0 that is not a deferred literal and that a
candidate rule's consequent unifies with (`depth-truncated?`). The flag is **conservative**
— it says a branch was cut at the bound, not that an answer was certainly lost, because a
converging rule graph reaches one subgoal at several depths and a branch cut at depth 0
may have been answered by a shallower one. So `false`, with `:unenumerated` empty,
guarantees the answers are every answer the KB entails at that depth; `true` is the signal to raise the bound and stop when
the flag clears and the answer set holds still. A cyclic rule set always has one deeper
level the bound refuses, so it is `:truncated?` at every depth — which is the report the
bound owes for a search it, not the data, terminated. `prove-within` carries the same key
in its partial result. On the DFS it is set where `res/prove-from` cuts a goal at
`:max-depth` and a candidate rule's consequent unifies with it, and the loop guard has
already cut a cyclic rule set's repeated goal there.

The detection is off the plain `query` path entirely: `session` allocates the flag only
under `:track-truncation?`, and `step!`'s candidate-rule probe runs only while it is set.
`query-status` asks for it and drives the search itself (`inference/search-report`), timing
the run — `:time-to-first-answer-ms` off the first realized answer, `:total-time-ms` off
the whole set. It reports one search over one concrete context's frontier, so a variable
or query context is refused, and `:portfolio?` picking a race is dropped.

An answer set can also lack an answer without a bound cutting the search. A literal `(P ?x ?y)` over a
`transitive` `P`, solved with both arguments still open, is answered by `P`'s extent and
not its closure ([taxonomy.md](taxonomy.md#predicate-metadata)), so a derived pair may be
missing from the answers. `TransitivePredicateProver` adds `P` to `provers/*unenumerated*` when it
declines that goal. The node engine's session holds the collector and `step!` binds it
around each expansion's solve, so `search-report`, `search-tree` and `compare-tacticians`
return the set as `:unenumerated`; `query-status`'s facts-only read binds it around the
realized read. `query-status` reports `:status :incomplete` when the set is non-empty and
the bound cut nothing, and the inference debugger page prints the predicates above its
answers. The anytime reads report it the same way
([anytime.md](anytime.md#where-the-collector-lives)).

The arm also runs inside an `unknown`, `thereExists` or `exceptWhen` evaluation, whenever
the inner query solves a `(P ?x ?y)` literal with both arguments open: a quantified
variable, or a join order that reaches the literal before the conjunct that binds an end.
Under `thereExists` the missed pair loses an answer, as at the top. Under `unknown` and
`exceptWhen` it can make the inner query fail where the closure would satisfy it, so
`(unknown S)` holds or an exception does not block, and the run returns an answer the
closure would refuse. Every arm records into `:unenumerated`, so each case reads
`:incomplete`. An arm reached inside `UnknownProver`'s or `exception-holds?`'s evaluation
records into `:unenumerated-in-guards` as well, which names the predicates whose missed
pairs can have admitted an answer. A `thereExists` under an `unknown` is one of those, and
the three `an-open-transitive-goal-…` tests in `query_status_test` cover the plain, the
`unknown` and the `exceptWhen` case.

## The literal cache (`vaelii.impl.literal-cache`)

The per-path `seen` guards above stop a goal re-*expanding* itself on one path; they say
nothing about the same literal being re-*solved* on another. Two sibling branches that
both need `(parentOf Tom ?y)` each answer it in full, and a diamond-shaped rule set pays
for the shared literal once per path through the diamond. So `matches-visible` answers
are cached per KB, keyed by the literal itself.

**The key** is `[canonical-literal context hierarchical? arg-root? structural?
belief-blind? time-filter unscoped-own? search network-belief]`. Canonical means
α-renamed to `?0 ?1 …` in first-occurrence order, **repetition-preserving**, with a map
back to the caller's names — so `(P ?x)` and `(P ?y)` share an entry while `(P ?x ?x)`
and `(P ?x ?y)` do not
([why neither existing renaming is the key](defenses.md#the-literal-caches-key-is-a-canonical-literal-not-a-goal-key)).
All three retrieval-strategy vars are in the key rather than assumed away, so a cache
cannot make `retrieval_completeness_test` or `structural_index_test`'s differential
oracle compare one path's answers against themselves. `res/*belief-blind*` rides the key
for a sharper version of the same reason: a `CxEverything` read and an ordinary one ask
the same literal at the same context and must never be served each other's answers.
`*time-filter*`, `exc/*unscoped-own*`, `tax/*search*` and `tax/*network-belief*` ride it
for that reason too.

Answers are stored in canonical space and renamed on the way out — **values as well as
keys**, since a literal whose two variables unify carries a canonical name in the value
slot. Nothing downstream ever sees a `?0`. Each renamed binding is added through `unify`
from empty bindings, so a renamed answer is the one `unify` gives the caller's literal and
the stored sentence directly. A stored formula (a `defnNecessary` condition, for one) can
carry the caller's own variable names: `(P ?x)` against the stored `(P ?x)` binds `?0` to
`?x`, the rename gives `{?x ?x}`, and `unify` reads that binding as none. Swapped names
rename to `{?x ?y, ?y ?x}`, which `unify`'s occurs check refuses, so that match answers
nothing on either path (`literal_cache_engine_test`).

**Invalidation is the change clock**, coarse and wholesale — the argument is
`observe/note-change`'s own docstring, not restated here. An entry is keyed by the
clock value it was computed under, and a hit whose clock value has moved is a miss. Any
mutation moves the clock, so a hit is served only across a stretch in which the engine
performed no mutation at all — which is the stretch a query spends reading.

Two rules keep that key from serving an answer computed across a mutation, and each is a
bug if broken:

- **The clock is sampled before the answer is computed, and the entry is stored only if
  it has not moved by the time the answer is complete.** Reading the clock afterwards
  would claim a value describes a state it was never computed from. A consequence worth
  naming: a scope that *writes while it reads* — forward chaining, under
  `observe/with-held-values` — fills the cache with nothing, because its own conclusions move the
  clock under it. A backward query moves the clock never, so it stores everything it
  finishes.
- **Only a completed realization is stored.** The cached seq accumulates as its consumer
  pulls and stores at the moment the *source* runs dry — never when the consumer stops.
  A bounded run (`:max-results`, a deadline, a `take`) therefore stores nothing, and
  cannot leave a prefix behind for a later unbounded ask to be served as the whole
  extent. See [anytime.md](anytime.md).

**One clock-keyed layer, no per-query twin**
([why](defenses.md#the-literal-cache-caches-visible-matches-not-solutions)).

## Sharing a subgoal across branches

Retrieval is not the only thing a converging rule graph repeats. The per-path `seen`
guard stops a goal re-entering *itself*; it says nothing about two different branches
needing the same subgoal, which is the common case in any rule set whose paths converge.
Over a kinship DAG in which four children share a parent, `(anc <parent> ?z)` is reached
once per child, and again per grandchild.

**What repeats is a subgoal with a residual** — one that survives substitution with an
argument still open. That distinction decides whether the sharing is worth anything: a
rule whose antecedents are *unary over a single variable* substitutes to a ground literal
that is distinct per binding and shares nothing, while a relational rule whose join
variable is not the head's leaves `(anc P1 ?z)` for many branches to ask.

**The node engine shares it structurally.** A node is a canonicalized conjunction and
the session holds a set of *claimed keys*, so the second branch to reach a subgoal is
dropped before it is ever enqueued — the sharing is the search's own structure rather
than a cache laid beside it, and there is nothing to invalidate, key or measure the
soundness of. Measured on a genuinely converging DAG (every node with two parents, so a
subgoal is asked from both), that is worth 1.5× at 5×4 with the head bound, 2.4× at 6×5,
and 3.1× open. The convergence has to be real: a rule set shaped like a tree, one parent
per node, asks no subgoal twice and shares exactly nothing.

`prove` does not share, and pays it: a path engine re-derives the subgoal per branch.
That is the axis the two engines are chosen on, and it is the same one the throughput /
latency table above reports.


**Why retrieval is cached differently.** `matches-visible` answers survive the query, in
a clock-keyed per-KB cache; rule expansions do not, and are memoized only per query
([why](defenses.md#the-literal-cache-caches-visible-matches-not-solutions)).

`literal-cache/*enabled*` is the toggle — a cost decision that must never change the
answer set, the same claim `plan/*enabled*` makes and the same way it is checked: the
suite is a regression test in both positions. `stats` reports `{:size :limit :hits :misses :clock}` and
`clear-cache` drops a KB's entries.

One reader opts out of it, and it is the reader with no repeat to serve: a transitive
closure walk visits each node once and so asks each neighbour literal once, while its
insertion per node would push the cache past its bound and clear it part-way through —
evicting the metadata literals a rule-heavy query really does re-ask. It opts out by
passing `matches-visible` a false `cached?` rather than by rebinding the toggle, so the exemption
reaches the neighbour probe and not everything under the walk. A walk's repetition is
held where it is instead, in the closure answers and the search step's reach memo
([caches.md](caches.md)).

### There is no cross-query subgoal table, and that is a measurement

A table of `solve-goal` answers — keyed `[canonical goal, context, prover set]`, holding
the answers with their supports, keyed by the same change clock — would be **sound**.
Every mutation that could move an answer moves that clock: the store choke points (both,
plus `kb/respell-sentex!`, which is their two halves back to back),
every mutating `jtms` entry point (so a relabel, a defeat and a premise change are all in
it) and a watch on the taxonomy's own atom, so a belief change and a `genlCx` edge both
retire the whole table (`observe/note-change`). The prover set belongs in the key for the
reason above — a cost-capped answer must not be served to an uncapped ask — and a bounded
run stores nothing, on `literal-cache/storing`'s discipline.

Such a table is not a **hit** count. `lein bench-subgoal` counts every registry dispatch
over the fables' question set, the shipped worked examples, a `query`/`prove`/`escalate`
pass that does expand rules, one render of the inference debugger, and a koinii
conversation — then replays the sequence with a prototype table switched on and off in one
JVM, the two arms interleaved:

| | calls | solves | distinct | repeat in a call | across calls | across, clock unmoved |
|---|---|---|---|---|---|---|
| the fables' questions | 12 | 284 | 284 | 0.0% | 0.0% | 0.0% |
| the worked examples | 17 | 51 | 34 | 33.3% | 0.0% | 0.0% |
| `query` / `prove` / `escalate` | 14 | 85 | 45 | 44.7% | 2.4% | 2.4% |
| one debugger render | 4 | 20 | 4 | 60.0% | 20.0% | 20.0% |
| **the sequence, once** | **47** | **440** | **361** | **15.2%** | **2.7%** | **2.7%** |
| the identical sequence twice | 94 | 880 | 361 | 15.2% | 43.8% | 43.8% |
| a koinii conversation | 7 | 7 | 2 | 0.0% | 71.4% | 14.3% |

The repetition is **inside** one call, not across calls — 15.2% against 2.7% — and what
is counted here is already what the claimed-key set let through, since the node engine
drops a converging node before it ever reaches the leaf. The replay prices the 2.7%:

| replayed | table off | table on | |
|---|---|---|---|
| one pass, every question asked once | 21.0 ms | 20.1 ms | 1.05× |
| five passes, nothing written between | 83.4 ms | 57.5 ms | 1.45× |
| five passes, one assert between each | 82.2 ms | 81.5 ms | 1.01× |

The middle row is the ceiling: 80% hits and 1.45× over a KB asked the identical question
set and written to *not once* in between. The bottom row is the structure of the thing — one
assert and its retraction between passes moves the global clock, retires every entry, and
takes the cross-query win with it. The 17.9% of hits left in that row are the within-call
repeats, which is why it reads 1.01× rather than 1.00×. The koinii row says it from the
other side: a conversation asks one question over and over (71.4% of its solves repeat a
key) and shares a clock with the earlier ask 14.3% of the time, because a speech act falls
between.

Coarseness is what does it, and the coarseness is the correctness argument
(`observe/note-change`): the clock says only *that* something moved, so a reader keyed on
it re-derives more often than it must and never less. The retrieval cache lives with that
because a literal is re-asked hundreds of times inside one query; a subgoal is not.

## Conjunctive query planning (`vaelii.impl.plan`)

A conjunction is commutative — `[(parentOf Tom ?y) (dog ?y)]` and its reverse have
the same solutions — but it is not equicost. Solved left to right, the first
literal's matches are each re-driven through the second, so its **fan-out multiplies
everything after it**, and the cost ratio between two orders grows with that fan-out.

`plan/order` chooses the order under **sideways information passing**: a literal is
costed under the variables bound at the point it would run. `(parentOf ?x ?y)` is the
whole extent of `parentOf`; after `?x` is bound it is one person's children.

### Two estimators, two contracts

Both read the count-aware trie and neither fetches a record, and they are **not**
interchangeable:

| | `est-matches` | `est-rows` |
|---|---|---|
| answers | can this literal fan out at all | how much does it fan out |
| contract | a sound **upper bound** | an **expected** value, wrong in both directions |
| reading of 1 | a *proof* of at most one match | a guess that there is about one row |
| composes across a join | no — maxima of products do not factor | yes — expectations do, under independence |

The placement rules read `est-matches`, and a join is costed in `est-rows`.

`est-rows` returns a **summary** — the structure of the relation a literal denotes, not one
number:

```clojure
(est-rows kb '(parentOf ?x ?y))
;; => {:rows 400 :vars #{?x ?y} :distinct {?x 20}}
```

`:distinct` holds only what the index can **count**. The trie narrows left to right, so
the one variable it counts exactly is the one at the first position the known prefix
cannot extend past — `(parentOf Tom ?y)` counts `?y`, `(parentOf ?x ?y)` counts `?x` and
leaves `?y` out. A variable in `:vars` and absent from `:distinct` is *uncounted*, which
is a different statement from zero.

`est-rows` takes no `bound` argument: a literal's own shape does not depend on what the
plan has bound. The planner seeds its prefix with the bound variables as a one-row
relation, and the join formula divides the literal's extent by its distinct count at the
bound position, the narrowing a per-literal model would charge as an average.

### Composing them

For a join on the variables two relations share:

```
divide by            rows(A ⋈ B) = rows(A) · rows(B) ÷ Π d(v)   over shared v
                            d(v) = max(d_A(v), d_B(v))          over whichever are read

then carry forward         d′(v) = min(d_A(v), d_B(v))          for a shared v
                           d′(u) = min(d_A(u), rows(A ⋈ B))     otherwise — no column has
                                                                more distinct values than
                                                                its relation has rows
```

The divisor and the count carried forward take the extremes in opposite directions: a
join cannot group more finely than the coarser side allows, so `d` is the **larger**; and
it cannot leave a column with more values than the finer side ever had, so `d′` is the
**smaller**. Carrying `rows` forward without `d′` leaves the second join nothing to
divide by, and the model degenerates to a product.

**A count the trie read beats one inferred.** `d(v)` is the maximum over the counts the
two sides read, and in `(p ?a ?b) ⋈ (q ?b ?c)` only `q` can read `?b`, since on `p` it
trails a free position the walk stops at. Where **neither** side read the variable,
dividing by 1 would call the join a cartesian product, the error that compounds fastest
with depth. The model divides instead by a proxy: the smaller of the two relations' own
most-duplicated readings, and 1 where neither has one. The proxy is the smaller because
an over-large divisor understates a join, which puts an exploding literal early. A
variable neither side read stays out of `:distinct`, since an invented count would rank
as a reading in the next join.

A variable repeated **inside** one literal is the same join, and priced the same way:
`(marriedTo ?x ?x)` is not the extent of `marriedTo` but that extent divided by `?x`'s
distinct count, since the second occurrence is an equality between two positions.

### Blocks, and the law that orders them

Two literals sharing a variable constrain each other; two that share none do not, and
no ordering *within* one group changes what the other costs. So the generators are
split into **connected components** — structural, exact, read off the conjunction and
costing nothing — and the estimate is asked only the two questions it can answer: which
literal to take next inside a block, and which block to run first.

A block producing `n` rows at internal intermediate cost `s`, placed after a prefix of
`P` rows, costs `P·s`, and run before another block it also multiplies that one by `n`.
Two blocks therefore compare by adjacent transposition:

```
cost[i,j] = P·(sᵢ + nᵢ·sⱼ)   against   cost[j,i] = P·(sⱼ + nⱼ·sᵢ)
i first  ⟺  sᵢ/(nᵢ−1) ≥ sⱼ/(nⱼ−1)
```

so a **descending sort on `s/(n−1)`** is optimal — O(k log k), and no search. It
degenerates correctly, which is the check that it is the right law: a single-literal
block has `s = n`, so its ratio `n/(n−1)` decreases in `n` and the law reduces to
smallest-extent-first; a block of one row ranks `+∞` and leads; a block of none would
make the ratio change sign, so `n ≤ 1` is ranked first structurally rather than by the
formula.

**A cartesian factor running last is a consequence of that law, not a rule of its
own.** A literal sharing no variable with anything else multiplies everything after it
wherever it runs, and its own extent ranks it exactly wrong under a cheapest-first pick.
The ratio says where the crossover is: against a chain of 20 rows fanning to 80
(`s/(n−1)` = 100/79 ≈ 1.27), a disconnected relation of four rows reads 4/3 and leads,
and one of five rows reads 5/4 and is held back. Both orders are the cheapest
permutation by the rows the engine runs (`plan_test`).

Because the law is stated over blocks rather than literals, it reaches the form a
one-literal-at-a-time rule cannot see: two literals disconnected from the rest but
sharing a variable with **each other** are a cartesian factor just as much, and neither
is isolated, because each shares a variable with something.

A block's literals run **consecutively**, which is an assumption rather than a theorem —
interleaving two blocks is a legal plan the law does not consider. It is measured rather
than asserted: on a four-literal conjunction of two disconnected pairs, the contiguous
plan is the cheapest of all twenty-four permutations, interleaved ones included
(`plan_test`).

Two placements sit outside the law, and both are claims the estimate cannot make:

- **A block that cannot multiply runs first.** `est-matches` bounds each literal from
  above, so a block whose literals each bound to 1 is *proved* to match at most once: it
  can only prune. The case that makes this required is the **ground** literal —
  both chaining paths substitute a rule's bindings into its antecedents *before*
  planning, so an antecedent whose variables the trigger bound arrives fully ground, and
  a literal with no variables shares none vacuously. Held back, `(dog Bob)` runs the
  whole join before the single lookup that refutes it.
- **The anchored block runs before the rest.** Every component reached by the caller's
  already-bound variables, a deferred literal, a waiting literal or the recursive literal
  is fused into one and leads. These narrowings are selectivity the summary algebra
  does not model — an evaluable prunes on values rather than on counts, and a
  bound variable narrows a literal in a way a rival block's own `n` cannot account for —
  so ranking those blocks by the law would rank them on numbers with the narrowing left
  out.

### Why a sort and not a search

The plan is chosen by sorting blocks under the transposition law above, not by
searching over candidate whole orders.
[why](defenses.md#why-a-sort-and-not-a-search)

### What it is worth, and how that is known

**The q-error curve is the check on the cost model, and it is read before any plan is
timed.** For each prefix of the chosen order, `q = max(est/actual, actual/est)` against
the count the engine actually returns for that prefix, reported per join depth by
`lein bench-plan`. Flat in the depth means the estimates compose; growing in the depth
means they do not, and no better ordering over them would rescue that. Judging a cost
model by the cost of the plans it produces is two inferences downstream of the defect:
it reports "the plan is bad" without reporting that the estimator is why.

- On a uniform chain the estimate is **exact at every depth**: q = 1.00 through six
  literals in `lein bench-plan`, and through three in `plan_test`.
- On a corpus built to break the assumption — one hub value taking three quarters of the
  first relation, fan-outs varying sharply with the join key — q reads 1.00, 2.75, 3.28
  at depths 1, 2, 3 (`plan_test`, `the-join-estimate-stays-bounded-when-the-assumption-is-false`).
  The third join multiplies the error by 1.19, where an error compounding per join would
  square it to ≈ 7.5.
- Against an oracle over all 24 permutations of twelve randomized four-way joins
  (`plan_test`, `the-planned-order-runs-close-to-the-best-permutation`, seed 20260809),
  the planned orders run 4.8% above the best on the totals, a mean 1.18× the best per
  trial and 2.25× at worst.
- On a chain beside one disconnected literal (`lein bench-plan`), intermediate rows at
  six literals fall from 80,040 to 18,000 for ~0.13 ms of planning — a 10.3× wall-clock
  ratio against ranking every generator alike.
- The same conjunction as a **rule's** antecedents runs **7.1× / 8.4×** faster planned
  at four and five antecedents (`lein bench-plan`). Canonical order is structural, and the
  bench spells the rule so that canonical order leads with the cartesian antecedent.

A plan is still **not** claimed to be optimal, for two assumptions the trie cannot
answer.

**Independence is assumed and is false.** Correlated arguments make the join formula
under-estimate, and no amount of trie reading fixes it — the trie stores per-position
counts, not joint ones, and sampling at plan time is not affordable at 100M facts.

**The counts span every context, and a read is scoped to one.** The trie key ends with
the context ([indexing.md](indexing.md)), so `count-at` under a prefix counts a sentence
once per context it is stored in, while the query it is costing sees one context and the
`genlCx` ancestor set above it. Nothing scopes the counts, and nothing cheaply could: a
per-context count is a second index, maintained on every write, for a number only the
planner reads. Three things follow.

- `est-matches` **stays sound**. An ancestor set is a subset of what is stored, so a count over all
  contexts can only be too large — the direction the bound is allowed to be wrong in, and
  a reading of 1 is still a proof.
- `est-rows` **over-counts, on the rows only**. The level the walk stops at holds argument
  values and the contexts sit a level below it, so `:distinct` counts what it should while
  `:rows` carries the multiplicity. A join divides by the one and multiplies by the other,
  so along a chain this compounds rather than cancelling.
- A **ground** literal is immune, because it is clamped to one row or none whatever the
  trie counts under it — which is the shape both chaining paths hand the planner most.

The practical size of it is a KB's own: where a sentence sits in one context the
multiplicity is 1 and the model is unaffected, and it grows with how much content is
asserted into several contexts at once. `plan_test` asserts all three consequences. The
q-error corpora are single-context, so the curve reports the independence assumption
alone.

There is deliberately **no statistics table**. Every number here is already in the
count-aware trie, and a second source of truth about cardinality would need maintaining
on every write.

**Planning one fixed conjunction is flat in the size of the KB**, and `lein perf`'s
`plan-scaling` check holds the claim. The cost model asks for the trie's distinct-value
count at a position once per literal per plan, and `reads/stored-count-children` answers
it off a cardinality rather than by materializing the child set
([why](defenses.md#child-count-is-its-own-read)). A plan is computed per rule expansion,
per node in the node engine and per `prove` call, so a planner that scaled with the KB
would scale on each of them.

**The per-literal model is the trie.** Walk the literal's token stream left to right
(`sx/key-stream`, the index key's own linearization), extending a known path prefix. A
compound argument contributes its arity marker, functor and elements, so
`(mass Obj1 (QuantityFn ?n Kilogram))` is costed under `[mass Obj1 <M> QuantityFn]`
rather than under `[mass Obj1]`.

| token | estimate |
|-------|----------|
| known value | extend the prefix; `count-at` it — exact, not an estimate |
| bound, value unknown | the prefix count stands; stop |
| free | the prefix count stands; stop |

The middle row keeps the bound one-sided. A bound variable takes one value, and that
value may be the one the whole prefix sits under, so charging it the average branch
`count-at(prefix) ÷ |children(prefix)|` would read too low (`plan_test`,
`a-bound-token-is-not-charged-an-average`). SIP prices that narrowing in the join formula
instead, where the trie's own fan-out is exactly the distinct-value count a textbook N/V
selectivity formula wants. Two corrections sit on top — the **argument roots** (`count-with-arg`) cover
a ground argument sitting *after* a variable, which no prefix can reach, and a
**unary type literal** is costed over its subtype closure, because matching fans out
there and a type high in the hierarchy usually has no instances of its own (costing
`animal` by its own extent would rank the dearest literal cheapest). Every input is
an upper bound on the true match count, so the minimum of them is the tightest bound
available without fetching a record.

**What the subtype fan costs.** The fan is the only branch of `est-matches` that is not a
handful of O(1) index reads: one estimate per subtype, summed, and `order` asks for it
once per pick, per plan, per firing attempt. For `(animal ?x)`, the argument a bare open
variable, the walk extends the prefix with the functor and stops at the variable, so the
estimate is exactly `count-at [t']` per subtype, and `plan/fan-of-roots` reads it that
way. A compound argument puts its own tokens on the prefix and takes the general walk,
as a bound one does. The direct read changes a constant factor and not the number, which
`plan_test` asserts against the walk itself. The fan is made cheaper rather than memoized
([why](defenses.md#the-subtype-fan-is-made-cheaper-not-memoized)).

**Every input must be an upper bound**, which is what decides how the three
functor-blind shapes are costed. Both of the functor-keyed models — the subtype fan
and the predicate extent — read the functor as a concrete symbol, and both answer *low*
when it is not one, which is the one direction a cost model may not err in: a lower
bound ranks the dearest literal cheapest and hoists it to the front, where its
fan-out multiplies everything after it. So an **open functor** (`(?type Muffet)`) is
costed by the argument roots alone — the same posting `res/candidate-handles`
actually reads for it — and a **dotted rest** (`(rel A . ?args)`), which binds no
argument position at all since its tail splices a whole list, falls back to the
predicate extent, or to unbounded when the functor is open too. A **negative** literal
keys under `[:false <body>]`, where no prefix of its own tokens reaches, so it is costed
by the predicate extent, which counts both polarities, or by the argument roots when its
functor is open.

Where a **complete** prover owns a goal, its own estimate is authoritative instead
(`provers/est-goal`), mirroring `solve-goal-with`: a `genl` conjunct is answered from
the cached closure, so its cost is the closure's size, not the handful of stored
edges. A *partial* prover's estimate is not used — several are constants, and the
index models fan-out better. The one partial estimate `est-goal` returns is
`provers/deferred-est`, from an applicable prover that reports it; `est-under` drops it
to 1 once the variables that prover reads are bound.

The forward join (`chain/join-order`) consults no prover for a `genl` literal, and
`chain/solve-closure` answers one with an end bound from that end's global closure, the
reflexive member included. `est-matches` prices a `genl` literal with one end open from
what the taxonomy holds, with no walk (`tax/held-closure-size`): 1 when no active edge
leaves the bound end in the read direction, the closure's size when the cache holds it,
and otherwise one more than the relation's active edges. `est-rows` takes the same size
when there is one, and otherwise the stored edges' rows plus the reflexive row. A price
read off the stored edges alone is 0 for a leaf, whose closure answers the leaf itself
(`plan_test`, `a-genl-read-with-one-end-open-is-priced-at-its-closure-without-a-walk`).

That substitution is an **extension point a caller opts into** (`plan/order`'s `:est-override`,
built by `provers/registry-est-override`), and which caller matters: it is right exactly
for an executor whose **leaf is the registry**, because only then is the closure what a
`genl` conjunct will actually be answered from. So level 7 and `query`'s depth-0
conjunction pass it, and `prove` — whose leaf is the stored facts — passes nothing and
keeps the index model, which for that leaf is the correct one. Getting this backwards is
not a slow plan but a wrong one: the index would rank the literal fanning out over a
whole type hierarchy as the *cheapest* in the conjunction. The override is memoized on
the goal, since `plan/order` re-estimates every remaining literal on every pick.

The forward join (`chain/planned-join`) keeps the index model for the same reason `prove`
does, except for the antecedents it answers by computation. A registered evaluatable is
costed by `provers/evaluatable-est-override`, and a literal a `SupportingProver` answers
by that prover's own estimate (`provers/support-est-override`). A prover that cannot
enumerate an open argument completely reports `provers/deferred-est` for it, so the
literal runs after its binders whatever order the rule's facts arrived in, and with the
ranking off as well (below). Both overrides, and the registry's, read the literal under
the variables the plan has bound (`provers/est-under`): `deferred-est` drops to 1 once
the inputs the prover reads are bound, so a result-binding evaluatable runs ahead of a
literal its output binds. The ranking takes a literal an override costs as a test once
the plan has bound every variable it holds: it costs at most 1 there
(`plan/override-cost`), so it runs ahead of every literal the model expects to multiply
the rows in hand. On a tie with another literal the test runs second,
since the model cannot say whether that literal keeps fewer rows. A check over the
variables of the first two literals, ahead of a third that multiplies their rows by five,
is asked once per row of the two (`evaluatable_test`). A literal costed at `deferred-est`
under the bindings in hand runs after every literal not costed at it, whatever rows the
join formula estimates for it. The formula can estimate it below its binders in two ways.
It divides `deferred-est` by the distinct count of each variable the literal shares with
the prefix, so a literal sharing four variables with a 64-row prefix is estimated below
an 80-row literal it does not share one with. A prefix the index counts at no rows ties
every literal at none, and the count can be wrong: a trigger that binds a commuting
literal to the spelling the store does not hold reads a row through the commutation that
the index does not count. Taken early, the computed literal would be asked open, answer
nothing, and leave the join without its firing.

**Ordering is a cost decision, never a semantic one.** Four classes of literal are
placed by readiness rather than by cost, the first two exactly as
`sentex/canonicalize-rule` places them when canonicalizing a rule for storage:

- **deferred literals** (`sentex/deferred-predicates`: `evaluate`, the comparisons,
  `different`, `unknown`, the aggregates and the rest) never outrun what binds their
  inputs (`sentex/deferred-input-vars`). A hoisted `evaluate` fails quietly: it yields
  *no* solutions rather than an error. (The forward join is the exception — it throws;
  see "Deferred antecedents in a forward join" below.) Each is pulled *forward* to the
  first point where its inputs are bound, so a test that can run early prunes early,
  where the storage canonicalization parks them uniformly last.
- **a rule's recursive literal** runs after the other generators, so the cost model
  cannot reorder a recursion into the shape `prove` prunes after one expansion. No
  generator follows it except a literal waiting on it for an end (below) and a literal
  the `:est-override` costs at `plan/unbounded` (below) whose inputs only the recursive
  literal binds: that literal is placed as a deferred literal, after the recursive
  literal, since ranked among the generators it computes on an open input and the join
  answers nothing (`plan/hold-computed`). The inputs count as bound when the variables in
  hand, the other generators, or a computed literal that is itself ready and binds them
  as output bind them, taken to a fixpoint. A computed literal's inputs are the variables
  its prover reads: every argument but an evaluatable's `:result` slot, `argN`'s formula,
  and every argument of any other prover (`provers/input-vars`).
- **a literal the caller names by `:end-vars`** answers in full only once one end is
  bound: the forward join's `genl` / `genlCx` and `disjoint` antecedent with both ends
  open ([above](#a-genl--genlcx-antecedent-reads-the-closure)). Its `(k ?x)` type
  antecedent with `?x` open reads every mentioned application, so it is named too when a
  generator binds `?x` that is neither such a literal nor costed at `plan/unbounded`. The
  literal runs right after the first generator that binds one of its ends, or after the
  recursive literal when only that binds one; one that no other literal can bind keeps
  its place among the generators.
- **a closed-extent negative literal** (`rules/closed-extent-antecedents`: a `(not (P
  …))` every variable of which a generator binds, over a predicate a closed extent is
  declared on) is placed as a deferred literal. Under the grant `ClosedExtentProver`
  answers it only ground, so run ahead of its binder it would find the stored negatives
  alone ([naf.md](naf.md#under-the-grant-a-negative-antecedent-is-naf)).

Ties break on written order, so a plan is a function of the conjunction and the KB's
counts, never of iteration order. Planning applies wherever a conjunction enters:
`prove`'s goal vector, each rule expansion in `prove`, the forward join, and each node's
inline join in the node engine. Antecedents are substituted *before* planning, so the
planner costs them against real values. The forward join plans again whenever a step
leaves exactly one row and two or more literals remain (`chain/replanned`): it orders the
rest with that row's values substituted, so a literal is priced at the count of the value
the row binds rather than at the predicate's estimate for an unknown one (`plan_test`,
`a-forward-join-re-plans-the-literals-left-at-the-values-of-its-one-row`). The re-plan
changes the order only, and each literal is joined in its own spelling. The
`separation-lead` join and the delta re-join keep their first plan, and with the ranking
off there is no re-plan. Stored antecedent order is *canonical* order,
chosen so two spellings of one rule dedup to one sentex; it bears no relation to the
estimated cost, so planning matters as much for a rule as for a query.

`(query-plan kb [g1 g2 …] ctx)` returns the chosen order with the numbers each literal
was placed on and the variables bound when it runs — `:est-matches` (the sound bound on
this literal), `:est-rows` (its own expected size), `:est-prefix` (the expected size of
the plan up to and including it, which is the number the ordering turned on),
`:block`, and the `:deferred?` / `:recursive?` / `:isolated?` flags. A literal placed
early on a small `:est-matches` whose `:est-prefix` then jumps is the cost model being
wrong about a *join* rather than about a literal, which is the distinction the three
columns exist to make. The flags and `:block` are read off the plan that ran, so a flag
cannot claim a literal was placed by a rule that did not fire. The three numbers are
recomputed through the same estimator calls, the override and the plan's memoized reads.
The browser renders the same table under "How it would be answered".

`vaelii.impl.tactics` is the other consumer: it sums `explain`'s `:est-matches` as a
node-selection cost, ceiling-clamped, and that is the sound bound rather than the
expected one on purpose — a clamped sum wants the quantity that is never too small.

Binding `plan/*enabled*` false runs the generators unranked, which is how `plan_test`
checks that every permutation of a conjunction returns the one answer set.

**What the switch turns off is the ranking, and only the ranking.** The **readiness
discipline** — a deferred literal behind what binds its inputs, an `:end-vars` literal
behind what binds an end, the recursive literal behind the other generators — runs
whether or not the ranking does, because an order that violates it is not slower but
illegal. A literal the `:est-override` costs at `plan/unbounded` (`provers/deferred-est`:
a registered evaluatable, or a prover that cannot enumerate an open argument) is computed
from its bindings too, and unranked it waits until its inputs are bound: the override
costs it below `plan/unbounded` under the bindings in hand (`provers/est-under`), or
every variable it holds is bound.
`[(big_enough ?n) (hasScore ?x ?n)]` with the check ahead of its binder computes on
nothing and answers empty; a recursive literal ahead of its generators is a rule that may
not terminate. Neither is a cost, so neither is behind the switch.

**`VAELII_PLAN=0` puts the ranking's claim to the whole suite.** Ranking a conjunction
is meant to be a cost decision that never changes the answer *set*, the claim
`VAELII_HIER` makes for retrieval and `VAELII_QUERY_STRATEGY` for goal ordering — so it
is checked the same way, by running every test unranked and requiring the failing set and
the assertion count to be identical (`scripts/test-sweeps.sh plan-off`). Twelve
randomized trials are what `plan_test` affords; every conjunction the suite runs is what
the sweep affords. A ranking bug is the structure that wants the larger sample: nothing
throws and an answer set is quietly smaller.

### Tests that force the ranking

Three tests force the shipped reader back (`tu/shipped-fixture`, `tu/with-shipped`) rather
than standing aside, so every configuration runs the same assertions: `plan_test`,
`plan_levels_edge_test` and `provers_test`'s registry-costing test measure the ranking,
which the switch removes.

**Three cases hold unranked without forcing.** A literal computed from its bindings
waits for its binders unranked, under the readiness discipline above (`evaluatable_test`,
`quote_test`). A literal a prover answers only once an open argument is bound waits the
same way, at `provers/deferred-est`, so the event calculus reaches the calendar clock with
both ends of an `instantBefore` bound in either order (`calendar_test`,
`inertia-over-computed-moments-reads-the-clocks-order`). Incremental forward chaining over
a *growing* transitive extent re-drives the join when the closure grows (the section
below), so order independence — the first of the five properties — does not rest on the
ranking picking the lead that re-drives it.

## Seeding a transitive closure (`special/transitive-seeds`)

A declared-`transitive` predicate's closure is **answered, never stored**. `(causes E0
E2)` is provable the moment both links are in and is never a record — so it is never a
datum, never on the agenda, and never a trigger. A rule joined to it, `[(does ?a ?act)
(causes ?act ?e)]`, can reach a closure pair only from its *other* antecedent's trigger,
which binds the shared variable before the transitive antecedent is asked. When the
closure grows, nothing put that trigger back:

```
(transitive causes)
[(does ?a ?act) (causes ?act ?e)] → (responsibleFor ?a ?e)
(does A1 E0)  (does A0 E1)  (causes E0 E1)  (causes E1 E2)
```

`(responsibleFor A1 E2)` needs `(does A1 E0)` joined to the closure pair `(causes E0
E2)`. Assert the `does` before the second link and its firing has already run against a
shorter closure; assert it after and the join reaches the whole of it
([why](defenses.md#a-transitive-closure-seeds-the-partner-triggers-not-the-links)).

`subsumption-seeds` states the principle for the taxonomy — *firing the rules keyed on the
arriving predicate is not the same thing as re-firing the rules the arrival just
connected* — and `transitive-seeds` is that, one closure over. The closure has **three
ingredients** and any of them can arrive last, which is the same three-cornered shape
`deduce-arg-types` / `entail-existing` / `entail-under-edge` have for an argument type:

| arriving last | what goes back |
|---|---|
| a **link** `(pred a b)` | the believed facts mentioning a term whose reach just grew — `a` and everything behind it |
| the **declaration** `(transitive pred)` | every believed fact on a partner functor: the whole closure appeared at once |
| the **rule** | the same, via `transitive-rule-seeds` — a rule joined over the store from the transitive side sees the stored links only, an open goal on an answered closure having no record to lead from |

The seeds are the **partner triggers, not the links**: re-seeding the `pred` facts buys
nothing, since their own trigger position joins the other antecedent at the term the link
already names, which is the pair the run made anyway.

Both arms are off unless some rule takes a `pred` antecedent, and the link arm reads the
inverted index's posting per left end rather than any functor extent — so a KB whose
transitive facts feed no rule pays two lookups and reads nothing, which is what keeps
`assert_cost_test`'s per-family read budgets where they were.

The **removal** side needs no twin: a retracted link withdraws the closure pairs that
rested on it through the justifications the firings recorded, which is ordinary TMS
business rather than a reachability question.

### Only for a new conclusion

A rule that **concludes** the transitive predicate is the case the seeding has to be made
conditional for, and it is the reason the derived arm in `place-fact-conclusion` reads `(when new?
…)` where the `genl` and `genlCx` arms beside it do not. Those seed facts that cannot
re-derive the edge which seeded them, so a re-derivation there costs one wasted pass and
converges. This one seeds the partner triggers of the rules joined to the predicate —
which, for a recursive rule, are exactly the facts whose firing concluded the link. So a
re-derivation would re-seed its own trigger, that trigger would re-derive the same pair,
and the agenda in `chain` is a plain queue with no dedup: two `edge` facts under

```
(transitive ancestorOf)
[(parentOf ?x ?y) (ancestorOf ?y ?z)] → (ancestorOf ?x ?z)
```

run to `:max-derivations` and truncate, on a KB whose whole content is three derivable
pairs.

Making the seeding conditional on `new?` drops no work the seeding is for: a re-derivation adds a *justification*
rather than a link, so the closure it would re-drive the join over is the one the join
already ran against. Asserted by
`chaining_contracts_test/a-recursive-rule-concluding-a-transitive-predicate-converges`,
which truncates without it.

Witnessed by
`order_independence_test/a-rule-joined-to-a-growing-transitive-extent-is-order-independent`
over every linear extension of the three ingredients.

## Full re-joins on an arriving datum (`chain/rejoin-in-full`)

An arriving sentence can change what an antecedent answers without unifying with it, and
the facts the antecedent now reaches have already arrived, so no trigger enumerates them.
Each of these datums re-joins the rules it moved, in full and not at a trigger position:

| datum | rules re-joined | function |
|---|---|---|
| a permuting mark (`symmetric`, `commutative`, `commutativeInArgs`, `commutativeInArgAndRest`) | an antecedent on `P` or a super-predicate of it (`genls`, since the matcher asks whether any sub-predicate of the functor carries the mark) | `permuting-rejoin-rules` |
| the `(transitive P)` declaration, or an edge of a declared walk (a fact on `P`, a sub-predicate, or an `inverse` partner) | an antecedent whose own functor is the declared one; over-approximating, since a re-join too many is a firing the TMS dedups and one too few depends on which hop arrived last | `transitive-rejoin-rules` |
| a `genl` or `genlCx` edge, or a cover | an antecedent on the same relation (`special/closure-edge-relation`); a `genl` edge or a cover whose `genl` pairs (`tax/installed-edges`) are between symbols joins from the pairs it adds instead (`edge-closure-starts`) | `closure-rejoins` |
| a datum on a predicate a `SupportingProver` reads | `special/computed-reading-rules` | |
| a datum on a lazy-forward rule's antecedent predicate, or the lazy rule itself | an antecedent on the functor the lazy rule concludes, and on through the lazy rules among those | `lazy-readers` |
| a preservation declaration, a positive claim on a preserved predicate, or a move of its reach | an antecedent on a preserved `P` whose claims for a goal the datum can move (`inherit/rejoin-channels`); a datum that moves denials alone is re-checked and re-joins nothing | `inherit/rejoin-rules` |
| a `(result F t)` or `(resultArg F n)` declaration, or a `(genl s t)` edge | an antecedent `(k (F a…))` over `F` with `k` at or above `t`, over `F` at any `k`, or with `k` at or above `t` | `result-type-rejoin-rules` |

The functor read is the sentence's underlying body's, so a believed `(not (causes B C))`
reaches `transitive-rejoin-rules` too. Each arm is bounded by the rules with an antecedent
on the predicate involved, and answers by a symbol compare for every other datum. Without
the re-join the same sentences derive a conclusion or not depending on which of them came
last (6 of the 24 orderings for `symmetric`). A commutativity mark re-spells an out-of-order
stored fact (`integrate/commute-existing`), which reaches the rules as new content; a fact
already in canonical order is reached only by this re-join. `delta` is `planned-join`'s, nil
for the full join. A rule is re-joined only when forward-capable and believed, because the
index posts on storage.

Inside a chaining run every full re-join but the closure arm's is owed
(`chain/owe-computed-rejoins`): the rule gets one marker at the back of the agenda, and
each datum that owes it before the marker runs shares that one join. n `genl` edges, each
moving a rule on a predicate preserved along `genl`, cost one full join of the rule and
not n (`lein perf`'s `preserved-reader-load`). The closure arm records its full joins per
taxonomy generation (`chain/*closure-rejoins*`). A join from bound starts runs at once.

## Deferred antecedents in a forward join

A **deferred** (evaluable) literal is computed, not stored. `sentex/deferred-predicates`
is the set, thirty-two members: `evaluate`, `lessThan`, `greaterThan`, `matchesPattern`,
`different`, `unknown`, the six value kinds
(`integer`, `string`, `number`, `boolean`, `keyword`, `character`), the six measure
comparisons (`sameQuantity`, `quantityLessThan`, `quantityGreaterThan`,
`quantityLessThanOrEqual`, `quantityGreaterThanOrEqual`, `measuresAgree`), the five
aggregates (`agg/count` / `sum` / `min` / `max` / `avg`), the four structure relations
(`elementOf`, `cardinalityOf`, `multiplicityOf`, `valueAt`) and the five structure
predicates (`listOf`, `multisetOf`, `setOf`, `mapOf`, `entryOf`). A forward join
that ran *every* antecedent through `res/match-pattern` would look a deferred one up
as a fact nobody ever asserts, find nothing, and kill the join — silently, since an
empty join is indistinguishable from a rule with nothing to fire on. The backward
chainers cannot make that mistake, because they discharge each antecedent through
`provers/solve-goal`, where the evaluable provers live; a forward join that did would
put the two chainers in disagreement about the same rule, the one thing they may never
do.

`chain/join-antecedent` closes it by sending a deferred antecedent to that same
registry rather than growing a second evaluator that could drift from it:

- **A test consumes bindings; `evaluate` produces one.** `solve-goal` returns
  solution binding maps, so `(lessThan 1970 1995)` yields `[{}]` (the join survives
  unchanged), `(lessThan 1995 1970)` yields `[]` (the join dies, correctly), and
  `(evaluate ?sum (+ 1 2))` yields `[{?sum 3}]` — the extension case falls out of the
  same call.
- **It carries into the justification whatever its answer was read from, and no
  more.** For the arithmetic literals that is nothing, and nothing is the complete
  list: `(lessThan ?a ?b)` is a function of the bindings, those bindings came from
  the fact handles that **are** listed, and dropping any contributing fact still
  withdraws the conclusion — so a firing whose antecedents are all arithmetic lists the
  rule handle alone. Inventing a placeholder there would be worse than omitting it:
  `retract!` withdraws a conclusion by walking its justifications' antecedents, so a
  handle naming nothing retractable is support that can never be taken away. For a
  prover whose answer moves with the store it is *not* nothing — see "What a computed
  answer rests on" below.
- **It contributes context in exactly the same measure.** An arithmetic literal holds
  wherever its inputs do, so it constrains `maximal-common-descendant-contexts` not at
  all and the conclusion is placed by the real facts and the rule. A computed answer
  resting on stored declarations contributes their handles, so placement reads their
  contexts too and the conclusion may only live where they can be seen.
- **The two sides ask at different contexts, and for one prover that is a different
  answer.** `chain/solve-deferred` asks the registry at the wildcard `'?ctx` — nothing
  arithmetic could fail to be visible — while `res/solve-deferred` passes the caller's
  own context. For `evaluate` and the comparisons that is the same answer either way,
  since neither reads anything stored. It is not the same answer for the deferred
  provers that *do* read the KB. `QuantityProver` reads `dimensionOf` /
  `conversionFactor` at the wildcard, so a forward join sees every context's unit table
  rather than one ancestor set's — but the rows it read are then in the firing's antecedents, so
  placement refuses a conclusion no context can see them all from, and the reading
  cannot outrun the placement ([quantity.md](quantity.md)). `DifferentProver` reads the
  equality partition and reports no support, so the forward join withholds a `different`
  antecedent (`chain/join-order`) and `chain/refusal-reason` asks it in the placement
  context. A reader below the placement that sees a merge joining the arguments, or a
  membership making one indeterminate, reads a guard defeat of the conclusion resting on
  those handles (`chain/different-guard-placements`), so the forward firing reads the
  partition each reader sees, as a backward proof does ([equality.md](equality.md)).
- **Its inputs must be bound when the join reaches it.** `sentex/canonicalize-rule`
  holds deferred literals to the end of the canonical antecedent order, which
  guarantees it for any rule whose deferred variables some generator binds. A rule where
  no generator can — `?b` occurring *only* inside `(lessThan ?a ?b)`, say — is refused
  at assert (`:naf-not-closed`, naming the unbound variables), and a literal that reaches
  the join unbound anyway **throws** an `ex-info` naming the goal and the unbound
  variables. The throw keeps a comparison that was never run distinct from one that failed
  ([why](defenses.md#a-deferred-literal-with-an-unbound-input-throws-not-joins-empty)).
  (`evaluate`'s
  first argument is its *output*, so it is exempt; every other argument is an input.)

A deferred literal at the *trigger* position is computed like any other and the
trigger handle is dropped. That position is reachable — nothing stops a caller
asserting `(lessThan 1 2)` as a fact, and the rule index keys the antecedent by its
functor — but a computed literal must not draw support from a stored twin, or one
conclusion would carry two justifications disagreeing about what supports it.

**The starter's `olderThan` rule is not an example of this**, despite joining
`birthYearOf` with `(lessThan ?bx ?by)`: it is wrapped `set/backwardRule` on
purpose, so that the O(n²) ordered pairs are never materialized. It derives nothing
forward, and correctly so — `query` at a depth answers it by backward chaining.
Restating the same antecedents as a forward rule is what shows the deferred join at
work, and is what `deferred_forward_test` does.

## What a computed answer rests on

A prover that answers out of *stored facts* poses the question a deferred literal does
not: the answer moves when the KB moves, and no antecedent of the rule names the facts it
moved with. Six ship in this state, and the last two are in the default registry:

| prover | answers | reads |
|---|---|---|
| `stp/TemporalDistanceProver` | `temporalDistance` | every `temporalDistance` in the network, and the unit table |
| `duration/DurationProver` | `totalDuration`, `overlapDuration` | `length`, the Allen relations, `startOf`/`endOf`, the metric constraints, the unit table |
| `calendar/CalendarProver` | `startOf`, `endOf`, the instant orderings and the interval relations | the `(transitive instantBefore)` declaration, and a named interval's `startOf`/`endOf` |
| `sign/SignProver` | `signOf`, `trendOf` | `signOf`, `trendOf`, `qualitativeSum` / `Difference` / `Product`, `derivativeOf`, `greaterInMagnitudeThan` |
| `provers/QuantityProver` | the five measure comparisons | `dimensionOf`, `conversionFactor` |
| `provers/TransitivePredicateProver` | every `(transitive P)` predicate this KB declares | the believed `P` edges its walk crosses — sub-predicate spellings and `inverse` partners included |

A forward firing that named none of those would keep its conclusion after the row behind
it was retracted — belief resting on a reason nothing can take away, which is the failure
[nmtms.md](nmtms.md) rules out everywhere else.

**`prover-types/SupportingProver` is the protocol that closes it.** A prover implements it beside
`Prover` and gains three methods: `support-functors` (what it answers with support),
`support-sources` (what it reads), and `solve-with-support`, which answers exactly what
`solve` answers with each solution paired with the handles it was read from. An
out-of-tree prover gets the same treatment: `core/prover` builds one from plain fns, and a
spec giving `:solve-with-support`, `:support-functors` and `:support-sources` implements
this protocol, with `solve` answering the bindings of `:solve-with-support` in its order
and each support element checked to be a handle as the answer is read. A prover that does
not implement it answers with an empty support, which is complete for a prover that reads
nothing stored (`EvaluableProver`, `EvaluateProver`). `FactProver`, `SymmetricProver` and
`InverseProver` read stored facts and name none of them (`provers/answers-with-support`),
so the forward join asks a computed antecedent of the `SupportingProver`s alone
(`chain/solve-computed`). A sole complete prover that does not implement
`SupportingProver` leaves the antecedent unanswered there.

Four things follow. The first three are the ones the qualitative and the inherited
antecedents already get ([qcn.md](qcn.md), [inherit.md](inherit.md)):

- **The firing carries the handles**, so the ordinary relabel withdraws the conclusion
  when any of them goes, `why` names the real reasons, and the conclusion is capped by the
  weakest of them like any other antecedent.
- **The answer is local.** A metric bound rests on the constraints of the shortest chain
  between the two instants, not on the whole network — so retracting a constraint the
  chain never travelled withdraws nothing. (Where a chain cannot be walked, the whole
  network's supporters stand in: a sound superset, at the cost of locality in the one case
  a local answer is not available.)
- **A change to a source re-joins the rule.** `conversionFactor` is not connected to
  `quantityGreaterThan` by any predicate walk, and the facts that would have triggered the
  rule have already arrived — so `chain/fire-rules-for` puts a datum on a
  `support-sources` predicate in front of the rules carrying an antecedent in the
  `support-functors` of a prover that reads that predicate, and re-joins them, as it does
  for a `(symmetric P)` declaration. That is what makes the firing independent of whether
  the table or the facts came first. Inside a chaining run the re-join is queued behind
  the datum rather than run, and the datums a run delivers owe each rule one queued
  re-join (`chain/*computed-rejoins*`). That re-join keeps, past the last computed
  antecedent in join order, only the rows whose handles hold one of those datums, which
  the prover's obligation to report every fact its answer moved with makes sound: a row
  resting on none of them reads an answer they did not move, and the join a predecessor
  owed placed it. A negated datum, a datum on an edge-installing functor and a relation
  membership keep every row (`provers/support-delta-source?`), and outside a run the
  rules re-join in full at once. Inside a `with-deferred-settle` batch the datums collect
  in `chain/*batch-rejoins*`, and the closing settle re-joins each rule once
  (`chain/run-batch-rejoins`). The `computed-reader-load` perf check holds the per-datum
  cost of a one-settle load flat.
- **A change to a source re-checks every firing of those rules.** A tightest bound narrows
  when a source arrives and widens when one leaves, while every handle the firing names
  stays believed. A datum on a `support-sources` predicate, arriving or leaving, therefore
  queues the same rules for the next settle (`special/computed-reading-rules`). A rule
  whose computed antecedents only provers not reading the datum's predicate answer is
  neither re-joined nor re-checked: a `length` fact moves no `quantityGreaterThan` answer.
  The settle solves each computed antecedent's open literal again in the firing's
  context and compares the answer the firing bound against that literal's answer set.
  `chain/computed-withdrawn?` withdraws a firing whose answer is not among them and no
  believed stored fact states. The answer set is read once per settle pass
  (`chain/*computed-answer-memo*`), so a pass costs the literal's extent once rather than
  once per firing. The settle then re-joins the rule, which derives the wider answer a
  departed source had narrowed.

**`ExpressionKindProver` reads two sources no functor names.** Under a quoted
application's symbol head R it reads a membership `(T R)`, T any type at or below
`relation`, and R's length. `provers/support-answers-reading` takes a membership of such a
type as a source datum, by a lookup in `relation`'s subtypes, so a fact of any other type
costs that lookup. A membership that passes it then reads the term index for the stored
sentexes holding a quoting function and R, and the records of those, for a quoted
application headed by R; it re-joins nothing without one. A length moves with a binding, a
`genl` edge or a relabel, none of them a datum on a source, so a settle pass whose arity
refresh moved R's length (`arity/drain!`), with a quoted application headed by R stored,
queues the rules over a kind a length moves for a re-check of every firing and a re-join
(`special/recheck-on-lengths`). The join asks a kind goal at the contexts of R's
memberships beside those of the sources (`provers/stated-kind-handles`), so a membership
stated in a context of its own classifies the form for that context's readers.

**A block of open kind literals is joined once per lead.** A rule such as the unary
intersection rule `(implies (and (closed_expression ?x) (predication ?x)) (C ?x))` has
two kind antecedents on one variable and nothing else to bind it. A join runs one of them
first with `?x` open, where `ExpressionKindProver` answers nothing, so that literal reads
only its stored memberships, and a member it holds only by the form's spelling is lost
to that join. When every literal of a block is such an open kind literal
(`provers/open-kind-goal?`), `chain/planned-join` runs one join led by each literal
(`chain/computed-leads`). It unions the rows on their bindings, handles, pairing and
reading. The firings are then the same whichever literal a plan would run first. A lead
reads its stored rows alone. Another `SupportingProver` can answer a literal of the block
while `?x` is open, at the source contexts (`provers/open-kind-unanswered?` fails). The
join then runs in plan order as well and unions those rows too. Under the constraint-only
reading, `ArgTypeProver` answers `(closed_expression ?x)` from `(arg means 1
closed_expression)`.

**`NonemptyProver` reads every membership.** It answers `(nonempty C)`, C a type, when a
membership of C, or of a type S below C, is believed in a context the asking context
sees. The support is the content-least such membership and, for a member of S, one
believed supporter per edge of a `genl` path from S to C, so `why` names the member and
the edges, and the conclusion withdraws when one goes. Its `support-sources` is empty,
since any type is a source. A membership, a `genl`, `covering`, `separating` or
`partition` sentence and a `genlCx` edge, arriving or leaving, queue every rule the
re-check index posts under `nonempty` for the next settle
(`special/recheck-nonempty-readers`). A membership `(T x)` queues them with `T` and its
supertypes, the types whose answer it moves. The settle re-joins the rule once per type
with the `nonempty` antecedent's argument bound to it (`chain/fire-rule-over-types`). The
settle re-decides no firing, since a firing rests on that support and the JTMS relabels
the firing when the support moves. A membership costs the types it moves rather than the
readers' joins or firings: `perf`'s `nonempty-reader-beside-unrelated-membership`
measures one membership beside n reader bindings. An edge re-checks every firing and
re-joins every reader. That test runs only when the re-check index watches a rule, so a
KB holding no `nonempty` reader reads nothing more per write; inside
`with-deferred-settle` the re-joins run once, at the batch's settle. The join asks the
goal at the contexts holding a member of C or of a type below it
(`provers/nonempty-contexts`). An open `(nonempty ?c)` is not enumerated: `est-bindings`
defers the goal until an earlier antecedent binds `?c`. A stored `(empty C)` beside a
computed `(nonempty C)` is no clash, since the computed answer is not stored and the
`partition` check reads stored memberships.

**The transitive one carries no functor list.**
`support-functors` and `support-sources` are constants on a prover, and which predicates
`TransitivePredicateProver` answers is whatever a KB declared `(transitive P)` of — a
taxonomy read. So both its sets are empty and the two questions a functor list would settle are
asked of the taxonomy instead: `chain/transitive-antecedent?` for which antecedent the
join solves by walking, `chain/transitive-rejoin-rules` for which rules an arriving edge
owes a re-join. `solve-with-support` is reached through `satisfies?` and needs no functor list
at all, so the protocol carries the part that matters.

What its answer rests on is **one chain of edges**, found by a breadth-first pass with
parent pointers out from the bound end — so the support is a shortest path's worth rather
than a whole reach's, and a hop the walk never crossed withdraws nothing. Every spelling
of a hop it *did* cross is named: an edge written both as `(P x y)` and as an inverse
`(Q y x)` contributes both handles, since choosing one would decide the justification by
which arrived first. The closure's answers are unioned with the matcher's, so a stated
pair is still a stated pair; both routes name the same one handle for a direct edge, and
the TMS set-dedups the duplicate justification.

A chain of more than one hop rests on the **declaration** too, since only `(transitive P)`
makes two hops a pair. The walk answers the pair once per statement of it the reading
context sees and believes, each statement a support of its own
(`res/declaration-supports`). Retracting, defeating or excepting one of two statements
therefore leaves the other's justification. A statement that arrives or returns to belief
re-joins the rule. The walk is asked at the contexts holding a hop or a declaration and
where two or more of those meet (`chain/transitive-contexts`), and placement reads the
support's contexts: hops stated in one context and the declaration in another make the
pair below both, and the hops' own context, which sees no declaration, walks nothing.

Only the **bounded** arms answer here, exactly as they do for a plain ask: an antecedent
with both ends open contributes nothing from the walk (the closure is quadratic in a
chain's length — [taxonomy.md](taxonomy.md)), so a rule that wants the closure binds one
end with an earlier antecedent. And a rule that **concludes** on the predicate it would
walk takes the matcher alone (`chain/walks-its-own-conclusion?`): its conclusions land
inside the fixpoint, so which chain is shortest would depend on firing order, and such a
rule is the closure written out anyway. Only that direction suppresses the walk: a rule concluding a *super*-predicate of the walked one states no fact about it, so the walk and the firing cannot disagree about its chains, and suppressing the walk there would drop sound two-hop derivations. A plain `ask` is unchanged — a forward-derived edge
is a hop there as it always was.

Two datums re-join such a rule rather than triggering it: an **edge**, whose licensed pairs
the trigger index cannot offer, and the `(transitive P)` **declaration** itself, which is
what makes the antecedent a walk and arrives after the edges it walks.

Such an antecedent is joined **per reader context** rather than at the wildcard, since a
metric network is what one reader sees up its `genlCx` ancestor set and a wildcard read would
close one network out of every context's constraints at once — and a hop is visible or not
from where it is read, so the same argument holds a transitive walk. And it is **union, not
replacement**: a `temporalDistance` is a stored fact as well as a derived bound, so the
ordinary matcher still runs and nothing that matched before stops matching. An answer with
*empty* support joins: the metric diagonal `(temporalDistance P P ?d)` is zero by
arithmetic and licensed by no constraint, and it holds of every instant. The firing still
needs a handle, so `planned-join` drops a firing of such a rule whose combined handles are
empty, and a rule over the diagonal alone concludes nothing.

### An answer no record holds

`argue` explains a side that no stored, believed record holds by its derivation's leaves.
A `:via :leaf` node whose ground goal a `SupportingProver` answers carries `:supports`:
one vector per reading, each entry a `{:handle :sentence :context}` naming a sentex
`solve-with-support` paired with the answer (`core/answer-supports`). Below a positive
depth the derivation is that one leaf. The provers read belief at the query context, so a
defeated edge or an unbelieved claim names no reading. Entries and readings sort on
sentence and context, never on handle. `TransitiveInArgProver` reports
`inherit/answer-readings`: for a positive goal the claim, each declaration that permits a
move and the edges the move crossed (`inherit/supports-for`), and for a denial the stated
denial with its strongest reading. A calculus answer names its pair's support
([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on)). `why` reads a handle, and
such an answer has none.

A prover that does not implement the protocol names nothing, so these retrieval-time
answers carry a leaf without `:supports`: a membership the `genl` closure answers from a
sub-type's fact, the `symmetric` mirror, an `inverse` partner, a `negates` or
disjointness denial, a covering, a closed extent, a `defnSufficient` membership, an
equality rewrite and the diagonal `ReflexiveProver` gives a term outside every network. An evaluable comparison reads nothing stored, and a backward rule's
answer is a rule node.

The over-approximation is deliberate and is in one direction: a reading taken over a *set*
of declarations names all of them, so retracting one of two agreeing rows withdraws a
conclusion the survivor would still license. Naming only the survivor would make belief
depend on which row arrived first, which is the worse of the two.
`computed_support_test` asserts all of it, and `transitive_chain_test` asserts the walk's half —
two hops fired across, `why` naming the edges, the middle hop's retraction and its defeat
taking the far conclusion and leaving the near one, and both arrival orders.

## Resolution reads: mechanism notes (`vaelii.impl.resolution`)

- **`substitute` is eager.** It sits on every join, rule expansion and proof hop, and its result
  goes to `sentex/canon`, which flattens any sequential to a `PersistentList`. `mapv` fills one
  transient vector and `PersistentList/create` conses it in reverse, so a substituted literal costs
  two eager passes and no `LazySeq` or `Cons` per element.
- **`project-answer` projects by name.** A derivation path accumulates one flat binding map, and
  each rule instance adds its own renamed variables (`freshen-rule`), so a six-rule proof of a
  two-variable query resolves fourteen names. Projecting to the query's variables makes a solution
  a map over the question, so two engines reaching one answer by different derivations return one
  value. A query that writes `?var0` itself gets `?var0`.
- **`*arg-intersect*`** takes `:two` (default: the two lowest-`count-with-arg` ground columns),
  `:all`, `:above-floor` (`:two`, only when the leading column's agnostic count exceeds
  `*arg-intersect-floor*`) or `:off` (the single leading column). Each result is a subset of the
  leading column and a superset of the matches, so only cost moves. A symmetric literal and a
  literal with fewer than two ground columns keep the single-column lead: intersecting a
  symmetric literal's forward columns would drop the mirror-stored matches. `:above-floor`
  intersects only past the floor because below it one `unify` sweep costs less than allocating
  an intersection set. `lein bench-argindex join` chose the default.
- **`slot-cut`** cuts a wide predicate fan to the members whose slot predicate sets hold every
  indexable ground argument. A member read costs a pattern build and an index probe even when
  nothing is stored under it; a ground `(different A B)` under 3,054 sub-predicates took 54 ms
  uncut. The slot sets over-approximate (a set outlives a disbelieved fact) and never drop a match.
- **`fanned-match`** is the one fan-out all matchers share, so a new matcher cannot fan a negation
  the wrong way or skip the singleton short-circuit (`f` itself is the whole closure, counted
  rather than compared with a built `#{f}`).
- **`concludes?`** reads the variable-consequent bucket first, then each spec's bucket until one
  holds a rule, in every context. `concluding-rule-handles` costs one probe per spec (364 for a type
  with 364 subtypes), sized by the taxonomy and not the rule count, and for a goal with argument
  heads one more per spec and head ([indexing.md](indexing.md#3-the-rule-index)). A ground `(different A B)` under
  3,054 sub-predicates took 12 ms built as a whole set.
- **`matches-visible` cache key.** The key holds the literal (alpha-renamed), the change clock,
  all three retrieval-strategy vars, `*belief-blind*`, `tax/*search*` and `tax/*network-belief*`.
  Each var selects a path that must agree with the others, or reads a different belief, so omitting
  it would serve one path's answers to the other. `cached?` false skips the cache for a closure walk
  (`provers/cached-reach`), which asks each neighbour once and would push the cache past its bound. It is
  an argument and not a rebinding of `literal-cache/*enabled*`, which would cover every read under
  the walk and leave the var thread-bound for the life of the process.
  `*belief-blind*` is in the key because a `CxEverything` read and an ordinary read ask one literal
  at one context: whichever ran first would fill the entry the other is served, hiding a defeated
  default from the blind read or reporting one to the ordinary read. A sentex an `except` hides from
  the view context is filtered out; forward chaining's join runs at `'?ctx`, where the hidden set is
  empty, and applies the block per placement (`chain/antecedent-hidden?`, `justification-excepted?`).
- **`prove` stack fields.** The answer variables and the term base ride the stack, which is the
  continuation, so a `resume` projects and measures growth from what its own frames met.
  `planned-antecedents` substitutes before planning so the planner costs `count-at [parentOf Tom]`
  exactly; the reorder changes cost only.
- **`prove-seq`** runs `prove-from` capped at one result and resumes from `:stack`. Over a
  120-answer recursive chain, realizing every answer costs 40.3 ms against 40.4 ms for `prove`,
  and taking one costs 19.0 ms against 35.0 ms. `prove` remains the call for a vector.

## Dotted rest patterns

`unify` and `substitute` support a Prolog-style rest pattern. A dotted tail
`(?pred . ?args)` unifies with `(parentOf Tom Bob)` binding `?pred=parentOf` and
`?args=(Tom Bob)`; `substitute` splices the tail back, so the same pattern with
those bindings rebuilds `(parentOf Tom Bob)`. Ordinary sentences (no `.`) are
unaffected — plain Clojure lists, no Java interop. This lets a rule quantify over an
arbitrary predicate and its whole argument list: the argument-type rules in `core.txt`
read `(?relation . ?args)`, and the structure relations take one (`(listOf ?list .
?items)`). `decontextualized_predicate`'s lift, which ranges over every argument list,
is implemented in code rather than as a rule (see [contexts.md](contexts.md)).

The rest pattern has one shape, `sx/dotted?`: a list ending in `.` and one variable.
Every reader of a dotted form (`unify`, `substitute`, the planner, the Rete alpha
lookup, the canonicalizer, `StructureProver`) tests that predicate. Two rest patterns at
the same point unify rest with rest, `(p . ?a)` with `(p . ?b)` giving `?a=?b`. The `.` is
syntax and names no term. `assert`, `assert-inert`, `check`, an import and every read
entry point refuse a `.` outside the shape as `:shape` (`sx/dot-problem`) under every
`:naming` policy, so `(unary_predicate .)`, `(p . A)` and `(p ?x . ?a ?b)` reach no
reader. A rest pattern stated as a fact is open, and `assert` refuses it as `:not-ground`.
The marker keys no term index entry ([indexing.md](indexing.md#5-the-inverted-term-index)).
`dot_test` asserts each of these.

## Quoted forms in unification

`unify` reads a `(Quote X)` form (`sx/quote-form?`) as a constant, the reading `sx/closed?`
gives it ([argtypes.md](argtypes.md#what-a-quoted-form-is)). A quoted form unifies with a
variable or with an equal form, and a variable inside it binds nothing. A stored
`(awesome_rule (Quote (implies (poodle ?x) (dog ?x))))` answers that spelling only: the
canonical form stores the `?y` spelling and the `Muffet` instance as two other sentexes,
and neither query matches it. `substitute` returns a quoted form whole, the occurs check
does not look inside one, and the literal cache's renaming leaves one as written. A query
variable that shares a name with a quoted variable is therefore never bound to it.
`unify-args` unifies two argument lists, in which the list `(Quote X)` is the symbol
`Quote` followed by X; a caller holding `(rest literal)` calls it instead of `unify`.

`Quasiquote` is not read as a constant, because a firing binds its `Unquote` holes
(`vaelii.impl.quasiquote`). Reduction of a ground `(Quasiquote T)` strips its `Unquote`
holes to the expression `E` and reifies `(Quote E)`; `Quote` is a reifiable quoting
function, so `E` reifies to an opaque constant that mention-opacity holds apart from its
referents' merges. `E` is the content, so `nat/reify-or-mint-nat` dedups two firings on
one binding to one constant. An open template — the one that lives in a rule consequent
until the antecedent binds its holes — stays structural and is never minted, and range
restriction already refuses a hole no antecedent binds. The reducer is a no-op unless the
KB declares `(unreifiable_function Quasiquote)`; `ensure-quasiquote-functions` asserts
that mark beside `(reifiable_function Quote)`, and reduction mints through the reify
pass, so the marks precede the constructions they reduce. A stored rule's `?var0 ?var1 …`
numbering (`sx/canonicalize-rule`) renames the variables inside a quoted form as well as
outside it, so a quoted variable in a rule matches under its `?varN` spelling and not
under the author's.

`quote_test/a-quoted-variable-matches-only-the-same-quoted-variable` and
`resolution_test/a-quoted-form-is-a-constant-to-unify-and-substitute` assert these.

## The pluggable prover engine (`vaelii.impl.provers`, `ask`)

`ask` answers a goal through a registry of **provers**. Each prover declares:

| method | meaning |
|--------|---------|
| `applicable?` | can it answer this goal? |
| `est-bindings` | ~how many solution bindings |
| `cost` | a qualitative first-answer cost **tier** (see below) |
| `completeness` | 0..100; **100 = my answers subsume every prover reading the same sources** |
| `solve` | the solutions (raw binding maps) |

The engine filters to applicable provers; if one may run *alone* it runs it, and
otherwise it unions the applicable provers cheapest first by `cost` tier and dedups.
`ask` projects solutions onto the goal's variables.

**Running alone takes two conditions, asked of different parties** (`provers/sole-prover`).
The prover claims `completeness` ≥ 100 — *for this goal shape my answers subsume every
prover whose sources I read* — which is a claim it is competent to make about itself. The
engine then asks the question no single prover can: is there a source that **none** of
them reads (`provers/shadowing-channels`)? If the channel set is non-empty, nobody runs
alone whatever they claimed, and the cheapest claimant is chosen by `est-bindings` only
once it is empty — each claimant's estimate taken **once** and carried, since a `sort-by`
keyfn is re-evaluated on every comparison. The guard can move a goal from one prover to
the union and never the reverse, and the union includes the claimant. Why the guard lives
in the engine rather than in each prover is
[defenses.md](defenses.md#completeness-is-a-claim-about-a-provers-sources-not-about-a-predicate).

### Backed predicates

A prover that answers from a source the KB does not store implements
`vaelii.impl.types.prover/BackingProver` beside `Prover`.  Its `backs?` method answers
whether it backs a predicate at a context, from its own configuration and with no network
call.  `provers/backed-predicate?` asks every registered backing prover, and
`provers/shadowing-channels` opens the `:backed` channel for the goal's predicate, or the
literal a negation wraps, when one answers true.  No prover claiming completeness 100
then runs alone, so a goal a federated source could reach is unioned with the complete
claimants' answers.

A federated prover implements `solve` only.  It is not a `SupportingProver`, so it
answers a query at level 6 or 7 and is not an antecedent of a forward firing:
`chain/solve-computed` asks `solve-goal-reporting-support`, which consults
`SupportingProver`s alone.  Its answer has no record, handle or premise mark, so it has
no `why` and no `retract!`, and nothing stored rests on it.  A closed-extent grant
(`closed_extent_predicate`, `closedExtentForArg` or its binary spellings) over a backed
predicate is refused as `:backed-closed-world` at `assert`, `check` and `try-assert`.  A
grant stored before the prover was registered stops answering, because `ClosedExtentProver`
asks `backed-predicate?` first.  `unknown` over a body that names a backed predicate
refuses the same way, so an empty answer from the source is not negation.

A backing prover that also implements `vaelii.impl.types.prover/BackingContexts` names
its contexts in `backed-contexts`.  `provers/backing-contexts` asks each such prover which
of its contexts backs the goal's predicate, and `provers/ingredient-contexts` adds those
contexts to the joint read (`vantage/readers`).  A context named only in a prover's
configuration is in no `genlCx` edge and holds no stored fact.  The joint read asks it
only through this protocol: `ask` at a variable context and `CxInference` answer from it,
and `ask` at an explicit context answers where that context sees the source's context.

A `:max-cost` ceiling below the tier of a `BackingProver` that would answer the goal is
refused as `:backed-excluded` (`cost-capped-provers`); the answer is not returned from the
stored facts alone.  `vaelii.core/remaining-ms` returns the milliseconds left on the bound
read's deadline, or nil outside a budget, so a prover that makes a blocking call sets its
timeout from it.

`cost` is a tier keyword, not a millisecond count — one question, is the answer something
you **look up**, **compute**, or **search for**: `:lookup` < `:compute` < `:search`
(`provers/cost-tiers`), naming the *shape* of the work rather than a duration no
per-prover constant could have supplied without a measurement. The tier orders the union
path and is the ceiling `budget`'s `:max-cost` applies — see [anytime.md](anytime.md).
`:search` is unoccupied, since no registry member expands a rule; it stays for an
application prover that does.

Built-in provers (`default-provers`, held per-KB in an atom):

- **TransitivityProver** — `genl` / `genlCx` goals, answered directly from the
  cached closures (`genls`/`specs`, `context-up`/`context-down`). **Complete (100)** — the
  closure is authoritative, so `(genl dog ?y)` returns the full transitive set,
  and the engine skips facts/rules for it.
- **GenlMonadProver** — `genlMonad` goals with at least one side ground, answered from
  the `genlCx` closure between the two contexts' monads (a `CxTimeFn` slice's monad is its
  first argument). **Complete (100)**: `genlMonad` is `not_assertible`, so no stored fact
  answers it ([time.md](time.md)).
- **ContextPartsProver** — `cxMonadOf` and `cxTimeOf` goals with the context ground,
  answered from the `natFormula` map of a slice's `cx/` constant and the believed
  `(cxTimeOf c ?t)` facts the reader sees. A context that is not a slice is its own monad.
  It answers the stated time and the slice time beside one another, or no time when
  neither is known. Two differing times are a contradiction. **Complete (100)**: it reads
  the believed `cxTimeOf` facts itself, and `cxMonadOf`
  is `not_assertible` ([time.md](time.md#a-context-at-a-time-cxtimefn-and-the-monad)).
- **SliceOrderProver** — `subtimeOf` and `subintervalOf` goals with at least one side
  ground, answered from the `genlCx` closure between two slices of one monad: the time of
  a slice that sees another lies within the other's. Each answered time takes the
  relation's type, `time` or `time_interval`, at level 6. `:compute`, partial (50): stored facts, the
  calendar and the interval calculus answer beside it.
- **ForeverProver** — `(subintervalOf ?i Forever)` of each `time_interval` and
  `(includesInstant Forever ?p)` of each `time_point`, solved at level 6, with an open
  `Forever` side bound to `Forever`. Partial (50): a stored fact naming `Forever` answers
  beside it, and the `:forever` channel keeps a calculus prover claiming the predicate from
  answering such a goal alone.
- **DisjointnessProver** — `disjoint` goals. `taxonomy/disjoint?` decides a ground one.
  An **open** one is enumerated from the declarations rather than from the vocabulary:
  a `(disjoint x y)` separates two subtrees and convicts `specs(x)` against `specs(y)`,
  and inheritance through `genl` is the only way a candidate is reached at all — so
  every answer is a subtype of a type some *visible* declaration names.
  `taxonomy/separating-partners` is that set for one ground argument and
  `taxonomy/separating-pairs` is it for none, which bounds the two-variable goal
  (a shape a user types by accident) by the declaration count instead of by the square
  of the type count. `est-bindings` is sized the same way — the convicted closures
  summed, an upper bound on the answer that costs a cached closure read per partner.
  **Complete (100)**: the caches are built from the stored declarations and follow
  belief, so they hold what a fact or a forward rule could say.
- **CommonGenlProver** — `(minCommonGenl ?x t1 t2 …)` and `(maxCommonSpec ?x t1 t2 …)`,
  every input type ground. An open first argument binds each member of
  `taxonomy/min-common-genls` (or `max-common-specs`) of the inputs, read through the
  edges the asking context sees. A ground first argument holds when it is a member, and
  `(not (minCommonGenl x t1 …))` holds when it is not, so `argue` answers `:false` for a
  type outside the set rather than `:unknown`. Both predicates are refused as stored
  facts. `:lookup`, 100.
- **Generic relation provers** — from predicate metadata: `TransitivePredicateProver`
  (transitive closure over facts for a declared-`transitive` predicate; `:compute`, **70**
  — it reads the stored facts and the rule conclusions already among them, but not a rule
  that would conclude a further edge), and `SymmetricProver` / `InverseProver` /
  `ReflexiveProver` (swapped/derived matches; 50, they augment facts). `ReflexiveProver`
  answers `(P a a)` only for a term `P`'s `arg` and `argAndRest` declarations admit at
  both positions. A ground reifiable application is read through its function's visible
  `result` types, so an application whose result type is disjoint from the declared one is
  refused. The symmetric mirror **delegates** rather than reading storage:
  `(pred b a)` goes back through the registry minus `SymmetricProver` itself, so the
  mirror of a claim that is preserved, inherited or computed is an answer. `InverseProver`
  does the same with a partner spelling, and the two compose; `*mirror-depth*` bounds the
  re-entry at two levels. The step relation and the closure cache are
  [taxonomy.md](taxonomy.md), "The step relation" and "What is cached".
- **TransitiveInArgProver** — `(transitiveInArg P n R)` / `transitiveInArgInverse` goals,
  answered by walking the `R`-reachability from a ground argument. `:compute`, **60**.
  Its declaration is also the `:preserving` shadowing channel, since it licenses a claim
  about a tuple that appears in no stored fact, no rule conclusion and no constraint
  network. See [inherit.md](inherit.md).
- **The algebraic predicate types are not a prover.** Each mark — `symmetric`,
  `transitive`, `asymmetric`, `reflexive`, `functional` — maintains its taxonomy property
  **and**, through `(genl symmetric binary_predicate)` in `core.txt`, is a queryable
  `binary_predicate` type; there is no derived `…Predicate` twin. `(symmetric ?p)` is
  ordinary retrieval of the stored mark, scoped to the asking vantage. Where the marks are
  read from is
  [contexts.md](contexts.md#where-a-relation-property-is-read-from), and `genl` / `genlCx`
  are the `closure-relations` exception ([taxonomy.md](taxonomy.md)).
- **EvaluateProver** — `(evaluate ?result <expr>)` binds `?result` to the value of a
  symbolic arithmetic expression, computed by a safe whitelist evaluator
  (`+ - * / mod quot rem inc dec min max abs expt`), **not** `eval`. Nested
  expressions work; an unbound variable or unknown operator yields no solution; a
  ground `?result` slot is checked rather than bound. Complete (100).
- **EvaluableProver** — `lessThan` / `greaterThan` **computed** from ground numeric
  arguments rather than looked up (nothing is stored). Both are **unbounded arity**: a
  ground chain `(lessThan 1 2 3)` is checked end to end — every adjacent pair must
  hold — not just as a binary comparison. Complete for a ground comparison, so a rule
  antecedent like `(lessThan ?bx ?by)` is discharged by computation once its variables
  are bound (e.g. the `olderThan` rule over birth years). It also answers the
  value-kind checks: `integer` for any ground argument, and `string`, `number`,
  `boolean`, `keyword` and `character` for a literal argument, so `(string "foo")` and
  `(not (number "foo"))` are both proved. A symbol or compound argument is left to the
  other provers, since a constant or a function application can denote a number. This
  is the extension point for arithmetic / CLP / any calculated relation.
- **ExpressionKindProver** — `(k (Quote X))`, `k` an expression kind, answered from X's
  spelling and, under a symbol head R, from R's stored membership in `predicate` or
  `function` and R's length, cited to the `natFormula` statement, those statements and the
  `genl` path it read ([argtypes.md](argtypes.md#what-a-quoted-form-is)). Not complete
  (50): a stored membership answers beside it.
- **NonemptyProver** — `(nonempty C)`, C a type, answered when a membership of C or of a
  type below it is believed in a context the asking context sees, cited to that
  membership and one `genl` path from its type to C
  ([above](#what-a-computed-answer-rests-on)). Not complete (50): a stored `(nonempty C)`
  answers beside it.
- **ResultTypeProver** — `(T (F a…))` over a ground application, answered when a type
  `F`'s `result` declares, or a `resultArg` position of the application names, reaches
  `T` through the `genl` edges visible from the context
  ([nat.md](nat.md#typing-an-application-that-is-never-minted)). Not complete (50): a
  function that declares no result is open-world.
- **ArgPositionProver** — `(argN term n formula)`, read off how `formula` is written:
  each position binds `term` to the element there and `n` to the position, 0 being the
  operator. A quoted `formula` answers the positions of the form it names: `(Quote
  (parentOf Tom Bob))` and the constant it reifies to both answer those of `(parentOf Tom
  Bob)`. A
  variable at a position names no term and answers nothing, so an open formula answers
  the positions of the pattern as written. The answer rests on the reified constant's
  `natFormula` statement, or on no statement, and a forward firing over it also rests on
  the antecedent that bound the formula. A backward rule or a conjunction runs an `argN`
  literal after the literal binding its formula, since `est-goal` reports `deferred-est`
  for an open formula. Complete (100): `argN` is `not_assertible`, so no stored fact
  answers beside it.
- **AggregateProver** — the five reductions over a query's solutions:
  `(agg/count ?n ?v Body)` binds `?n` to how many **distinct** `?v` satisfy
  `Body`, `Sum` / `Min` / `Max` / `Avg` to the arithmetic ones. `?v` is projected out,
  so `?n` is the only binding produced, and there is exactly one answer or none.
  `:compute` — a reduction must exhaust the body before it has any answer, so a
  `{:max-cost :lookup}` budget drops it. Complete (100): an aggregate is not
  assertible, so nothing else can hold a claim about one. Bind or check, like
  `EvaluateProver`. See [aggregate.md](aggregate.md).
- **DifferentProver** — `(different A B …)` holds when no two arguments name the same
  thing under the equality closure read from the asking context, so a merge a
  context cannot see leaves the two names different there. **Ground only** — an
  open `(different ?x Y)` is a search of the whole domain's complement, and
  `applicable?` refuses it rather than answering it explosively. `:lookup`, 100. See
  [equality.md](equality.md).
- **ProxyTermProver** — `(proxy_term T)`, T ground: whether T is a placeholder or an
  indeterminate term, read by `provers/proxy-term?` from a stored membership of
  `proxy_term` or a subkind and from the reified constants that are built-in members
  (`determinateness` reads the same predicate). A rule reads it as a guard on a
  functional collision: a proxy filler merges onto the slot's one determinate constant
  instead of forming a nogood. `:lookup`, 100. See [equality.md](equality.md).
- **EqualityProver** — `(sameAs A B)` and `(equals A B)` read as the closure's relation:
  a ground goal holds when both sides reach one normal form in the asking context, so
  the stated, symmetric, reflexive and chained forms all answer, and a goal binding a
  symbol on one side enumerates that symbol's scoped class. A goal open on both sides, or
  one binding a compound beside a variable, is inapplicable and left to the stored
  equations. `rewriteOf` is not read here: it is directional and is answered by its
  stored edge. `:lookup`, 100. See [equality.md](equality.md#answering-an-equation).
- **QuantityProver** — the five measure comparisons (`sameQuantity`,
  `quantityLessThan` / `GreaterThan` / `LessThanOrEqual` / `GreaterThanOrEqual`)
  computed from two ground measure terms through the unit table. The interval reading
  is the *necessary* one — the comparison holds only when it holds of every point of
  each interval — and a dimension mismatch is never comparable, so the goal fails
  rather than throwing. `:lookup`, 100. See [quantity.md](quantity.md).
- **UnknownProver** — `(unknown S)` is closed-world negation: it holds exactly when a
  level-6 query for `S` through this same registry finds nothing. Since no registry
  member expands a rule, that reads what the KB derives *without* an unbounded proof
  search — a forward-derived fact counts, something reachable only by backward chaining
  does not. Ground/closed only. `:compute`, 100. See [naf.md](naf.md).
- **ThereExistsProver** — `(thereExists ?x S)` closes `?x` off and asks whether any
  binding satisfies `S`, which is what lets `(unknown (thereExists ?x S))` say "there
  is no `x` such that S". One answer or none, ground/closed only. `:compute`, 100. See
  [naf.md](naf.md).
- **ForallProver** — `(forall ?y (implies B H))`, desugared to the nested NAF
  `(unknown (thereExists ?y (and B (unknown H))))` and handed **back** to the registry,
  so the goal and the rule antecedent are answered by one mechanism. Closed only.
  `:compute`, 100. See [naf.md](naf.md).
- **ClosedExtentProver** — a ground `(not (P …))` where `P`'s extent is declared complete
  from the asking context, by `closed_extent_predicate` or by a `closedExtentForArg`
  whose argument value the goal holds: the positive goal runs through the registry and no answer
  *is* the negative answer. Ground only, for `unknown`'s reason. `:compute`, partial
  (50) — it augments the stored `(not (P a))` `FactProver` answers. See
  [naf.md](naf.md).
- **StoredSentenceProver** — `(stored S)` answers from the sentexes stored for `S`'s own
  predicate (`res/matches-visible`), with no closure, separation, computed or rule answer.
  `:lookup`, authoritative (100). See [A `stored` antecedent](#a-stored-antecedent-reads-the-stored-sentexes).
- **MonotonicReadProver** — `(monotonic (genl x y))` answers from
  `tax/contrapositive-closure` at the asking context, so a `:default` edge on the path
  places nothing. `:compute`, complete (100). See [A `monotonic`
  antecedent](#a-monotonic-antecedent-reads-the-routes-held-at-monotonic).
- **DefnSufficientProver** — a ground unary membership goal `(Coll a)` answered by
  *evaluating* a definitional condition rather than matching a stored one: the member is
  substituted into every `defnSufficient` condition in `Coll`'s **spec** ancestor set and the
  condition is asked of this same registry, so a condition built from computed predicates
  (`integer`, `lessThan`, an `add-evaluatable` check) — which the companion forward rule
  can never fire on, nothing having stored it — answers. A failing `defnNecessary` on a
  **strict** `genl` fast-fails first, most-general-first. Ground only, for `unknown`'s
  reason: a computed condition tests a member and cannot enumerate one. `:compute`,
  partial (50) — it augments `FactProver` and the companion rule. See
  [defns.md](defns.md).
- **DefnNecessaryNegationProver** — the converse: a ground `(not (Coll a))` proved by the
  first `defnNecessary` that positively **fails** for `a` anywhere in `Coll`'s reflexive
  `genl` ancestor set, a member satisfying every necessary at or above it. Not negation as
  failure — it fires on an evaluably false condition, never on an unprovable membership,
  and a `Coll` with no necessary in its ancestor set leaves it inapplicable. Ground only.
  `:compute`, partial (50) — it augments the stored `(not (Coll a))` and
  `ClosedExtentProver`. See [defns.md](defns.md).
- **DisjointnessNegationProver** — a ground `(not (T a))` proved by a believed
  membership `(S a)` visible from the asking context whose type `S` a visible separation
  keeps apart from `T`, with every `genl` edge the separation climbs on either side
  holding at `:monotonic` (`res/separation-denials`). Open-world: it fires on a stated
  membership, never on an unprovable one, and a `T` no separation reaches
  (`tax/separable?`) leaves it inapplicable. Ground only. `:lookup`, partial (50). See
  [taxonomy.md](taxonomy.md#disjointness).
- **NegatesProver** — a ground `(not (Q a …))` for a `Q` at or below a side of a
  `negates` declaration the asking context sees, proved by a believed `(R a …)` of a
  predicate the declaration sets against it, or by `Q` lying at or below both sides.
  Open-world: it fires on a stated tuple, never on an unprovable one. Ground only.
  `:lookup`, partial (50). See [taxonomy.md](taxonomy.md#predicate-metadata).
- **StructureProver** — the four structure relations (`elementOf`, `cardinalityOf`,
  `multiplicityOf`, `valueAt`) over a ground structure, and the five corresponding
  predicates (`listOf`, `multisetOf`, `setOf`, `mapOf`, `entryOf`) in both directions.
  Reads no stored fact: elements compare in the asking context's normal form. `:lookup`,
  complete (100). See [nat.md](nat.md#a-data-structure-is-a-structural-term).
- **CoveringProver** — a ground unary membership goal `(Part a)` for a `Part` some visible
  `(covering W …)` names: with `(W a)` believed and every other part believed **not** to
  hold of `a`, the remaining part holds. Explicit negation only, never an unprovable part.
  `:compute`, partial (50). See [taxonomy.md](taxonomy.md).
- **ArgTypeProver** — infers an individual's type from *how it is used*: if a
  believed relation puts `x` in a position that `(arg P n T')` constrains, then
  `x` is a `T'` (and, by genl, every supertype). So `arg` reads two ways — a
  **constraint** when asserting, and an **inference** when querying (Muffet eats
  Bone1 and eat's 2nd argument is food ⇒ Bone1 is food). On-demand, never
  materialized. The usage is read from the asking context: a reader that cannot see
  `(eats Muffet Bone1)` does not learn from it that `Bone1` is food, so a sibling theory's
  facts type no term for a context that was never told them. Partial (50). An open
  `(T ?x)` is answered only from a declaration no stored membership covers ([argtypes.md](argtypes.md#the-open-membership-goal)).
- **BeliefProjectionProver** — a registered `(modal_predicate P)` of arity 2 with a ground
  agent: `(believes A P)` is answered by running `P` through the registry in the agent's
  own context rather than the asker's. `:compute`, partial (50) — `believes` stays an
  ordinary assertible relation, so a stored belief and a projected one are unioned. See
  [belief.md](belief.md).
- **MetaConstraintProver** — the argument-type meta-predicates read up the `genl`
  closure, so `(arg petMammal 1 animal)` succeeds off a stored
  `(arg petMammal 1 mammal)`. All four of the family, `quotedArg` included: the entry point
  reads a super-predicate's declaration against a sub's tuple, so the query surface
  descends with it or one declaration means two things. A bounded closure walk rather than a preservation
  declaration, which would route every `arg` lookup in the KB through the general
  machinery and its chaining sweeps, a per-query cost the subsystem's presence check exists to
  avoid because almost no predicate is preserved (a stored `(transitiveInArgInverse arg …)`
  would turn that check true for the most-queried predicates there are). `:compute`, partial (50) — it augments the stored declaration `FactProver`
  already answers. See [argtypes.md](argtypes.md).
- **AdmitsArgnumProver** — `(admitsArgnum P n)`, whether a well-formed application of `P`
  has a positive position `n`, computed from `P`'s length, inherited through `genl`
  included (`arity/relation-length`, [taxonomy.md](taxonomy.md#arity)), and its
  `unbounded_arity` release (`arity/released?`), both read the same at every context
  (`admits-position?`)
  rather than read from a stored fact. Ground relation and position only. `:lookup`,
  complete (100). core.txt states the same definition as eight backward rules, so the
  prover runs in the union beside the rules. A goal with the relation or the position
  open is answered by the rules, and each answer's proof cites its rule.
- **StoredLengthProver** — `(storedTupleLength P n)`, P a constant: whether the index
  stores a positive fact of `P` with `n` arguments, in any context and believed or not
  (`reads/as-stored-shape-lengths`). `:lookup`, complete (100). A fact that is its length's
  first or last names the predicate in `support-answers-reading`, which re-joins the rules
  reading it.
- **FactProver** — index matches (`matches-visible`). Partial (50).

Forty-one in all (`provers/default-provers`), and `provers/registry` is the live list — an application's own
provers sit beside them in the same atom.

**No prover expands a rule.** Rule search is `core/query`'s, at a depth the caller
names, and the registry is what a backward search uses as its *leaf* — so the recursion
divides between the two rather than being nested inside one of them.  What draws the
candidate rules is `provers/candidate-rules`, which lives here beside the registry
because both chainers read it: `specs ∩ rules-by-consequent`, so a rule concluding a
subtype answers a supertype goal, unified against the consequent by subsumption.

`add-prover kb prover` registers a custom prover, a record or a value `core/prover` builds
from plain fns; `query-plan kb goal context`
returns the applicable provers with their `est-bindings`, `cost` tier, and
`completeness`. This is where a specialized solver (arithmetic, a temporal
reasoner, an external service) plugs in.

### Conjunctive provers

A prover that answers two or more literals of a conjunction in one read implements
`vaelii.impl.types.prover/ConjunctiveProver` beside `Prover`.  `claim-conjunction` returns
the literals it answers together and any comparison literals over their variables that
that read applies, or nil.  `provers/registry-bounds` adds `:group-solver` when a
registered prover implements the protocol, and `res/prove-from` consults it before its
ordered join.  A claim removes the claimed literals and comparison filters from the
frame's goals, computes the variables the rest of the frame and the query's `answer-vars`
need, and calls `solve-claimed` once for the group.  The remaining goals join the group's
bindings.

The engine uses a claim only when each claimed literal is applicable to the prover and no
other prover answers a claimed literal or a comparison filter at the context.  A stored
fact matching either makes `FactProver` an answerer, so the ordered join runs instead.
Any other applicable prover makes the engine decline the claim, and so does a candidate
rule for a claimed literal or filter when rules can fire at the frame's depth.  A claimed
literal with a candidate rule that the depth cut refuses sets the search's `:truncated?`
flag, as the leaf branch does, so `prove-within` reports the cut and `prove` with
`:refuse-depth-cut?` refuses `:depth-cut`.
The `:backed` channel and `sole-prover` are
unchanged: a complete prover still does not run alone on a backed goal, and the hook
never overrides its answer.  A `BackingContexts` prover's source-only context is asked
through the fan (`vantage/placing-provers` excludes it from post-hoc placement), and the
hook runs in each reader context where `backs?` holds.  The node engine
(`inference/solve-inline`) answers per literal.

### Wrapping a plain fn: `add-evaluatable`

`EvaluableProver` and `EvaluateProver` are each a hand-written record for one built-in
functor. **`add-evaluatable kb pred f opts`** is the same two shapes made generic — the
one-liner for a *computed* relation, so a calculated predicate need not be a five-method
`prover-types/Prover`. `f` is a plain Clojure fn the caller supplies as a **value** (never
`clojure.core/eval` of KB data), in one of two shapes chosen by `opts`:

- a **check** predicate (no `:result`) — `(add-evaluatable kb 'evenSum (fn [a b] (even?
  (+ a b))))` makes `(evenSum 2 4)` hold and `(evenSum 1 2)` fail, like `lessThan`. Every
  argument must be ground.
- a **result-binding** function (`:result` names an output slot — `:first`, `:last`, or a
  0-based index) — `(add-evaluatable kb 'sumOf + {:result :first})` binds `(sumOf ?r 2 3)`
  to `?r = 5`, like `evaluate`; a ground output slot is checked against the value instead
  of bound.

The defaults suit a purely computed relation — `:lookup`, completeness **100** (the
authoritative-computation claim, still guarded by `sole-prover`/`shadowing-channels` so an
added rule or inverse over the same predicate moves it to the union), and an
`est-bindings` of one. `:arity` sets the fn's input count when reflection cannot read it
(a variadic fn); `:cost` and `:completeness` override the defaults — drop completeness to
50 for a predicate a KB also stores facts under, so the computed answers augment the
stored ones. `add-evaluatable` composes with `add-prover` and returns `kb`.

A wrapped fn is an ordinary registry member, so it reaches further than a direct answer.
Its `est-bindings` reports the goal as maximally unselective while its inputs are unbound,
which is what lets the join planner (`vaelii.impl.plan`) run a generator that binds those
inputs first: so a computed literal **joins** in a conjunctive `query`, and **discharges a
rule antecedent** inside a `query` with a `:max-depth` — the node engine's leaf being the
registry — where it appears as a `:leaf` of a `{:proof? true}` derivation and the derived
conclusion follows the belief of the facts that fed it. **Forward materialization reaches
it too**: `chain/deferred-antecedent?` reads the KB's registered evaluatable functors
(`provers/evaluatable-preds`, cached per run in `chain/*evaluatable-preds*`) and computes
such an antecedent through the registry exactly as it computes a built-in
`vaelii.impl.sentex/deferred-predicates` literal, with `provers/evaluatable-est-override`
placing it after its binders — so a wrapped fn does hold a stored JTMS justification, and
`ask` agrees with `query` on a forward rule with an evaluatable antecedent. `prove`
reaches it too: `core/prove` passes the same registry leaf (`registry-leaf`) to the DFS,
so the antecedent is answered by the wrapped fn.

**The RCC-8 prover** (`vaelii.impl.space/spatial-prover`) is the worked example of that
extension point: qualitative spatial reasoning over the generic constraint-network engine in
`vaelii.impl.qcn`. It reads every believed spatial fact visible from a context into a
network, tightens it by composition to a fixpoint, and answers a region goal by
entailment — `:compute`, complete (100), and opt-in via `add-prover` rather than
shipped in `default-provers`. The cardinal-direction prover
(`vaelii.impl.orientation/orientation-prover`) and the interval-time one
(`vaelii.impl.interval/allen-prover`) are the same shape over the same engine — literally
the same record, `qcn-kb/CalculusProver`, carrying a different calculus — which is the
point of the split: another qualitative calculus costs a relation algebra and a table,
not another reasoner. `core/add-reasoner` names them. See [qcn.md](qcn.md),
[space.md](space.md) and [time.md](time.md).

## Resource-bounded / anytime inference (`vaelii.impl.budget`)

`ask-within` and `prove-within` realize a lazy answer stream under a budget and return a
partial result whose `:resume` continues it.  The budget keys, the partial-result
contract, the work meter and where each read binds the collector are
[anytime.md](anytime.md).

## JTMS → NMTMS

Belief is a **relabelling** computed from the current justifications, so it is
order-independent.  A contradiction places a `defeat` at the loser's vantage, and
retraction is dependency-directed relabel-then-sweep.  The defeat classes, the
soft-contradiction layer and the full mechanism are [nmtms.md](nmtms.md).

## Negation and defeasible defaults

`(not S)` is an ordinary sentex, and asserting `S` beside a believed `(not S)` is a soft
contradiction resolved at settle time rather than a refusal.  `(set/defaultRule
<implies>)` marks a rule a default: it forward-chains from the same agenda as every other
rule and confers `:default` strength, and whether its conclusion survives is decided by
the non-monotonic layer afterwards.  The forward agenda is
[Forward chaining](#forward-chaining); the settle, the defeat classes and the reporting
reads are [nmtms.md](nmtms.md).

## Where the machinery stops

- **A justification has no OUT-list.** Its record is `[id informant antecedents
  consequence bindings strength]`, and `jtms/valid?` asks only that every antecedent and
  the rule be IN and the justification not be blocked.  A firing a blocker of either
  class blocks is stored with a guard `defeat` resting on the blocker, and carries no
  OUT antecedent.  See [naf.md](naf.md).
- **A relabel is scoped to the affected region, and that region is the full forward
  closure.** Inside it the fixpoints are semi-naive worklists, so only nodes whose
  inputs move are retouched; the region itself is not narrowed below the closure.
- **There is no beta network** over the alpha memories, so a repeated multi-way join is
  re-joined per firing (see "Incremental rule matching").
- **A forward rule on a super-predicate does not read a declaring sub-predicate's row
  through a mention probe.** `ask` of the super-predicate probes the sub-predicate's
  spellings (`res/fan-mention-probes`); the forward trigger and join probe the
  antecedent's own functor alone (`res/mention-probes`), as does the placement's check
  (`chain/mention-unread?`)
  ([canonicalization.md](canonicalization.md#compounds-below-the-literal-sorted)).
