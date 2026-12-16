# Vaelii docs

One file per subsystem, read alongside the code. This page is the map, and between them
these files document the whole engine. A subsystem is described in exactly one place; the
model the pages assume is the [README](../README.md), and the vocabulary is
[glossary.md](glossary.md).

Sentexes live in a **record store**, keyed by integer handle, and are found through an
**index store** — derived from the records and rebuildable from them — that holds nine
indexes over the same sentexes. The positional **trie**, secondary **roots** (context /
functor / argument), the **rule index**, the **exception re-check index**, the inverted
**term index**, the **term-name set** beside it, and the taxonomy's **supporter families**
are seven of them. An eighth, the **mint family**, indexes the stored justifications of
argument declarations. A ninth, the **base-summary family**, is the base's record
bookkeeping: the content end, the record count and the sum of each 1,024-handle block's
record digests, kept as the base writes. A durable fork's mount compares it
([indexing.md](indexing.md)).

What ships is schema: `vaelii.host.starter` loads the upper and middle contexts from
`resources/kb/`, and nothing contingent — no cast, no facts of a story — comes with it.
Two worked KBs below that schema exercise all this (no doc of their own), and they are
test-world data under `test/vaelii/`: `vaelii.world-fables` (children's stories as
contexts, each moral *derived* by a rule rather than stored as a string) and
`vaelii.world-narrative` (a story-understanding ontology layered over the fables —
causal / temporal / goal reasoning via predicate metadata and a goal-achievement rule).

## Start from what you are trying to do

| I want to… | Start at | Then |
|---|---|---|
| load a KB and look at it | [kbs.md](kbs.md) | [web.md](web.md), [catalog.md](catalog.md) |
| assert facts and query them from Clojure | [api.md](api.md) | [naming.md](naming.md), [levels.md](levels.md) |
| find out why my query answers nothing | [troubleshooting.md](troubleshooting.md) | [contexts.md](contexts.md) |
| make a rule fire, and see what it concluded | [inference.md](inference.md) | [levels.md](levels.md), [contexts.md](contexts.md) |
| say "usually, but not when…" | [exceptions.md](exceptions.md) | [nmtms.md](nmtms.md), [inherit.md](inherit.md) |
| understand why the KB believes something | [nmtms.md](nmtms.md) | [preview.md](preview.md), [feed.md](feed.md) |
| check that the settle computed the right belief | [reference.md](reference.md) | [nmtms.md](nmtms.md), [defenses.md](defenses.md) |
| understand why a subsystem is designed the way it is | [defenses.md](defenses.md) | [nmtms.md](nmtms.md) |
| add vocabulary or knowledge to a KB | [oe-principles.md](oe-principles.md) | [oe-defenses.md](oe-defenses.md) |
| understand why the ontology is shaped the way it is | [oe-defenses.md](oe-defenses.md) | [taxonomy.md](taxonomy.md) |
| resolve a contradiction | [nmtms.md](nmtms.md) | [solving.md](solving.md), [asp.md](asp.md), [labeling.md](labeling.md) |
| keep a KB across restarts | [storage.md](storage.md) | [overlay.md](overlay.md) |
| know what a word in these docs means | [glossary.md](glossary.md) | |
| build a type hierarchy that behaves | [taxonomy.md](taxonomy.md) | [argtypes.md](argtypes.md), [inherit.md](inherit.md) |
| reason about time, space or distance | [qcn.md](qcn.md) | [time.md](time.md), [space.md](space.md), [stp.md](stp.md) |
| drive a KB from a shell or over a network | [operations.md](operations.md) | [api.md](api.md) |
| coordinate several agents over one KB | [koinii.md](koinii.md) | [feed.md](feed.md), [belief.md](belief.md) |
| judge whether a KB's knowledge is any good | [quality.md](quality.md) | [taxonomy.md](taxonomy.md), [inference.md](inference.md) |
| read another system's KB in | [foreign.md](foreign.md) | [kbs.md](kbs.md) |
| write for this engine when I already think in another one | [arriving.md](arriving.md) | [from-cyc.md](from-cyc.md), [from-asp.md](from-asp.md), [from-defeasible-logic.md](from-defeasible-logic.md), [from-prolog.md](from-prolog.md), [from-production-rules.md](from-production-rules.md) |
| find the code behind a subsystem | [namespaces.md](namespaces.md) | [dependencies.md](dependencies.md) |
| add a predicate the engine itself reads | [predicates.md](predicates.md) | [namespaces.md](namespaces.md), [naming.md](naming.md) |
| understand what a query costs | [indexing.md](indexing.md) | [density.md](density.md), [anytime.md](anytime.md) |
| find out what shape of question my KB is asked | [profile.md](profile.md) | [indexing.md](indexing.md) |
| know what a change cost the index, per assert | [profile.md](profile.md) | [indexing.md](indexing.md) |
| see what the process caches, and how big | [caches.md](caches.md) | [catalog.md](catalog.md) |
| see what this KB is *for* | [commonsense.md](commonsense.md) | |

Every page opens with three bullets — **Covers**, **Not here**, **Assumes** — so a wrong
page costs a sentence rather than a section.

## Start here

- [kbs.md](kbs.md) — the four knowledge bases you can load and the route to each: what ships here, what the plugin ships, what you supply, and where a KB has to sit to be found.
- [api.md](api.md) — the public API: every fn on `vaelii.core`, with what it takes and returns, and the five thin entry-point namespaces beside it.
- [troubleshooting.md](troubleshooting.md) — indexed by symptom rather than subsystem: an empty query, a rule that will not fire, a refused `assert`, a KB holding facts nobody asserted.
- [glossary.md](glossary.md) — every term used across these docs and the code, tagged by subsystem.
- [commonsense.md](commonsense.md) — the questions this KB is asked, one per reasoning subsystem, and what the schema had to grow to answer them.
- [integrity.md](integrity.md) — the bounded read-only checkpoint sweep: declared-population gaps and query-only definition clashes over a caller-owned finite ground term set.
- [arriving.md](arriving.md) — the way in for a reader with a prior: which orientation page belongs to which background, and the facts that hold whatever you arrived from.

## Arriving from another system

[arriving.md](arriving.md) routes; these five are the mappings, each one-way orientation
rather than a compatibility claim.

- [from-cyc.md](from-cyc.md) — the OpenCyc and ResearchCyc vocabulary: `Mt` to context, collections as unary predicates, the four privileged contexts you already have names for, and the argument-type check that refuses on the way in.
- [from-asp.md](from-asp.md) — answer set programming: choice rules, integrity and weak constraints, the three negations, and the two structural differences — no grounding step, and belief is one labeling rather than a set of models.
- [from-defeasible-logic.md](from-defeasible-logic.md) — defeasible logic as SPINdle implements it: facts, strict and defeasible rules, defeaters, superiority compiled into `exceptWhen`, and the tie between two defaults that is believed on both sides rather than withheld.
- [from-prolog.md](from-prolog.md) — Prolog and Datalog: the capitalization that means nearly the opposite here, clause order that is not control, the cut that does not exist, and retraction that reaches what rested on the premise.
- [from-production-rules.md](from-production-rules.md) — CLIPS, Jess and Drools: a consequent that concludes rather than acts, the conflict resolution that is absent on purpose, and the alpha network that is opt-in with no beta network behind it.

## Core model & storage

- [namespaces.md](namespaces.md) — the file map: what lives in each namespace under `src/`.
- [predicates.md](predicates.md) — the engine's own grammar as one declaration per term: the eleven fields and five closed vocabularies an interpreted predicate is written from, the contract each facet commits it to, the arms it is joined to, the tables that derive from it rather than repeat it, the fifteen refusals that fire at namespace load, the sequence for adding one and what adding one comes to, and the three things the declaration deliberately leaves outside itself — the prover registry, the structural connectives, and the two joins stated by hand.
- [canonicalization.md](canonicalization.md) — the canonical form: how sentences and rules identical up to variable names, literal order, symmetric arguments or comparison direction dedup to one handle, and how a conjunctive consequent or a disjunctive antecedent unfolds into several.
- [naming.md](naming.md) — the KB naming invariants (predicates, individuals, types, contexts).
- [storage.md](storage.md) — record + index stores, the protocols, nippy serialization, the single-writer contract.
- [indexing.md](indexing.md) — the count-aware trie, the secondary roots and retrieval from them, the rule index, the inverted term index.
- [density.md](density.md) — the dense backends behind those protocols: tiered int postings, the columnar int-token trie, int-keyed roots, and the record-side codec — what each is measured to buy, and what the measurements refuted.
- [overlay.md](overlay.md) — forks: a private writable overlay over a shared read-only base, so any number of forks in one JVM share one frozen KB while each keeps its own divergent copy.
- [contexts.md](contexts.md) — contexts, the `genlCx` topology (CxUniverse, the middle contexts, CxWell) and the lock sync holds CxUniverse to, `ist` reification, justification placement.
- [taxonomy.md](taxonomy.md) — the `genl` type hierarchy, `isa?`, `disjoint` / `disjoint_metatype`.
- [inherit.md](inherit.md) — argument-position preservation: `(transitiveInArg P n R)` / `(transitiveInArgInverse P n R)`, whether a claim about two kinds reaches their subkinds, the specificity that lets a stated claim undercut an inherited default, the `(asymmetric P)` that lets a strict one conflict instead, and how a forward rule fires on an inherited claim by naming what the claim was read from.
- [argtypes.md](argtypes.md) — `arg` / `genlArg` read as **entailments** as well as constraints: the type an argument declaration says a term has, minted as a derived justified sentex, both arrival directions, and why only a locally-written declaration entails. On by default.
- [predall.md](predall.md) — the `predAll` quantifier family: eight relations that quantify one argument position of a binary predicate and fix the other, in three classes — the *Instance* pair that generates a rule per declaration, the *Exists* four that derive nothing beside a sanctioned placeholder functor, and the *Specified* pair that audits for a determinate filler; plus the extensible `indeterminate_term` category, the identity exemption it carries, and the stratification refusal that comes with it.
- [defns.md](defns.md) — `defnNecessary` / `defnSufficient` / `defnIff`: tying a collection's membership to a defining condition on the member `?x`, expanded into ordinary forward rules justified by the `defn*` fact so retraction and belief follow it, the two registry provers that evaluate a condition at query time, and the open-world boundary that draws no non-membership from the condition's absence.

## Inference & belief

- [inference.md](inference.md) — rules as sentexes, rule direction, forward/backward chaining, predicate subsumption, incremental matching, the prover engine.
- [generators.md](generators.md) — a rule whose consequent is a rule: the hole/own-variable split that needs no declaring, what a firing generates, why a mint retracts like any conclusion, and the nesting that lets a level further out fill a functor.
- [anytime.md](anytime.md) — resource-bounded / anytime inference: the budget, the resumable partial-result contract, the qualitative `cost` tier.
- [levels.md](levels.md) — the lookup-to-query stack: eight named levels from a raw index read to full backchaining.
- [abduction.md](abduction.md) — `abduce`: what would have to be true for a goal to be provable, minted as a defeasible hypothesis in a scratch context — the dead-end observer, the grant the abducibility check requires, and the isolation that makes an ignored call free.
- [exceptions.md](exceptions.md) — `exceptWhen`: how a rule states its own exception, and why the exception is never stored.
- [naf.md](naf.md) — negation as failure: `unknown` / `thereExists`, evaluated at level 6, storing nothing (and why a justification has no out-list).
- [aggregate.md](aggregate.md) — aggregation as a query operator: the five reductions over a query's solutions, where GROUP BY comes from, and how a firing that rests on a count is maintained.
- [reference.md](reference.md) — what belief *is*: `believed?(W, S, C)` as a function of the writes offered and a context, computed when asked and local, with no region, memo, budget or pass; the fragment the brute-force reference in `vaelii.ref.*` covers; the nine invariants it states and the seventeen decisions behind them; the harness that holds the engine to it.
- [belief.md](belief.md) — modal belief projection: `(believes Agent P)` answered by proving `P` in the agent's own context, `modal_predicate` / `register-modal-predicate` to open the same machinery to `knows` (not `desires` or `intends`), why contradictory agents coexist without a contradiction, and the opacity of the proposition — whose merges may rewrite a term inside a belief.
- [nmtms.md](nmtms.md) — the non-monotonic TMS: assumption strengths, soft prioritized contradictions, the `Solver` protocol.
- [defenses.md](defenses.md) — the design defenses: why a non-obvious decision across the engine is shaped the way it is and why the alternative to avoid is worse, collected out of the subsystem docs so each states the mechanism and links the argument.
- [oe-principles.md](oe-principles.md) — the ontological engineering principles: working rules, each with an audit step, for adding vocabulary and knowledge to a KB.
- [oe-defenses.md](oe-defenses.md) — the ontology defenses: why a piece of the shipped ontology is shaped the way it is, and why the representation a reader would reach for instead is worse.
- [oe-review/README.md](oe-review/README.md) — oe-review: a review of an ontology-engineering change through nine lenses, each lens one reviewer holding one group of principles, with its questions, finding format and regression cases.
- [preview.md](preview.md) — `preview`: the belief a batch would add and take away, read off and then rolled back at the same handles.
- [equality.md](equality.md) — `rewriteOf` / `sameAs` / `equals` over one belief-following partition, and the `different` that keeps the unique-name assumption.
- [equational.md](equational.md) — symbolic (schematic) equational reasoning: oriented term rewriting by a Knuth-Bendix order, normalizing store and query to one belief-following normal form.
- [nat.md](nat.md) — non-atomic terms: reifiable functions reified to opaque constants before the index, unreifiable applications kept structural.
- [context-nat.md](context-nat.md) — reified-NAT contexts: a `Cx*Fn` reifies to a `cx/` context, and a declared argument ordering computes the `genlCx` edge between sibling contexts (a month context a spec of its year).
- [quantity.md](quantity.md) — the measure-evaluating quantity prover: measure comparison over a `dimensionOf` / `conversionFactor` table, with an epsilon float policy.
- [skolem.md](skolem.md) — head existentials `(exists ?y C)` skolemized to deterministic NAT constants on forward firing.

## Qualitative reasoning

- [qcn.md](qcn.md) — the generic qualitative-constraint-network engine behind all six relation algebras: an algebra as a parameter, a network as a value, arc-queue path consistency, entailment *and* refutation, the support a derived relation carries, and the prover shape every calculus over it shares.
- [space.md](space.md) — the four spatial algebras over it: RCC-8 topology, cardinal direction, relative direction (whose frame of reference is the context) and qualitative distance (whose composition is the triangle inequality over the class bounds).
- [time.md](time.md) — the two temporal algebras over it: Allen's thirteen interval relations, with the composition table written twice so a transcription error is a test failure, and the three-relation point algebra over instants. Also the calendar constructors that name an interval, the clock that reads a calendar term's two bounding instants out of its fields, and the shipped event calculus whose inertia says what holds when.
- [duration.md](duration.md) — the quantitative half of interval reasoning: `totalDuration` / `overlapDuration` computed over stored lengths and the unit table, on `[lo hi]` bounds so an over-approximation renders as an interval and says so.
- [stp.md](stp.md) — metric time over the same instants: bounds on the gap between two timepoints, closed by all-pairs shortest paths, with `startOf` / `endOf` bridging the numbers back onto Allen's intervals and sharpening an overlap into a figure.
- [sign.md](sign.md) — sign arithmetic over quantities nobody has put a figure on: three values, three declared relations, the one ambiguous entry in the addition table and the magnitude comparison that resolves it, and the `derivativeOf` edge that makes a trend the sign of a rate.
- [scenario.md](scenario.md) — scenario extraction over any constraint network: one consistent base relation per pair, by fewest-possibilities-first backtracking — lazy, because the count is exponential, and deterministic, because every tie breaks on content.

## Contradiction solving (ASP)

- [asp.md](asp.md) — the ASP backend behind the `Solver` protocol: the ASPIF encoding, clingo/clasp, determinism.
- [solving.md](solving.md) — `assumptionRules` and persistent, inert labeling contexts.
- [labeling.md](labeling.md) — `do/` imperatives and brave/cautious solve.

## Interface

- [feed.md](feed.md) — `watch`: an application told that belief moved instead of asking again, off the settle that already computed it — one settle one event, standing queries as a filter over the moved region rather than a re-run, and what is refused because the region cannot answer it.
- [operations.md](operations.md) — the operational surface: the `cli` driver, the headless EDN-over-HTTP daemon that is the single writer, and the zero-dep client threading an explicit connection.
- [koinii.md](koinii.md) — multi-agent coordination over one KB: agents as contexts, moves as sentexes, the change feed as medium; the single-writer deployment shape, identity and the write boundary, speech acts, disputes and the split-by-policy adjudication, belief projection, CDC catch-up, and the content-addressed independent-seat topology.
- [quality.md](quality.md) — `kb-quality`: seven readings about the knowledge rather than the engine — which rules never fire, how skewed the predicate extents are, how deep the rule graph's chains reach, how much of the taxonomy reaches a root, which argument declarations name a position their predicate does not have, which rules another rule already covers, which rule pairs would contradict each other if both fired — each off state that already exists, and none of them fails a build.
- [profile.md](profile.md) — the workload instrument: which shapes of question a KB is asked, which index families answer them, what a trie walk costs in node probes, and what one assert or one retraction costs each family — off by default and a deref when off. Also the counted test built on it, which fails the suite when a change adds an index operation to either write path, the class `lein perf`'s ratios cannot see.
- [web.md](web.md) — the reitit-ring browser for terms, sentexes, and justifications;
  a term page opens with its shape drawn, server-side and inside a read budget.
- [catalog.md](catalog.md) — the KB catalog: what a process can load (shipped, generated, corpus, dump, on-disk store), loading one in the background with progress and cancellation, and switching which one every page reads.
- [caches.md](caches.md) — the cache register: the derived, droppable structures a process holds beside the stores, each self-declared with its scope, unit and bound; the two bound policies, wholesale clear and cold-end eviction; and `caches` / `clear-caches`.
- [foreign.md](foreign.md) — the formats we read and do not write: no reader ships here, and a bridge is a plugin that declares itself in one edn resource on the classpath.

## Generated

- [dependencies.md](dependencies.md) — which `project.clj` dependencies `lein antq` last reported as outdated, written by `scripts/update-badges.sh --deps`.
