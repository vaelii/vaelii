# Design defenses

- **Covers:** why a belief-and-contradiction decision is shaped the way it is, and why
  the alternative a reader would reach for is worse. The argument a how-to doc points at
  rather than restates.
- **Not here:** how any of it works — each entry names the subsystem doc that describes
  the mechanism, and assumes you have read it. The vocabulary → [glossary.md](glossary.md).
- **Assumes:** the mechanism you came for the rationale of. This doc argues about a
  design; it does not teach it.

A subsystem doc says **how** the engine works. A few of its decisions are non-obvious, or
have a tempting alternative that fails for a reason recorded here once — and left in
the how-to doc that argument grows until the mechanism is hard to find under it, and the
same argument gets re-derived in three sections because it bears on all of them. So the
argument lives here, under a stable heading, and the how-to doc states the rule and links
to it. Where one argument bears on several places, those places link to **one** entry
rather than each carrying a copy.

Each entry names the doc it defends, and the sections below follow the grouping the
[doc map](README.md) uses.

Many of the entries defend a **refusal**, and none of them indexes one. The `:type`
keyword a refusal carries is looked up in
[troubleshooting.md](troubleshooting.md#i-have-a-type-and-do-not-know-what-it-means),
which holds the whole vocabulary and the page that owns each; come here for why the entry point
refuses, go there for what a keyword you caught means.

## Integrity

Defends [integrity.md](integrity.md).

### The shipped ontology states `acknowledgedFinding`, not `declined_rule_macro`

The shipped ontology writes each declined rule-macro suggestion as an `acknowledgedFinding`
record ([integrity.md](integrity.md#what-a-rule-macro-finding-means)). One
`declined_rule_macro` fact in `CxBiology` took a starter load from 924 computed goals to
4,956 and from 14.6 to 21.8 s of CPU, measured in paired runs on 2026-11-01. The load solved
`(wff_expression D)` for that fact's one `D` 116 times in each reader context. No perf case
holds these figures.

## Belief and truth maintenance

Defends [nmtms.md](nmtms.md).

### Two strength classes, not three

There are exactly two assumption strengths, `:monotonic` and `:default`, and derivation
adds none. A third is tempting: something between them would let `penguin ⇒ ¬flies`
outrank the default `bird ⇒ flies` without the penguin fact having to be known-true.

Do not add it. That one problem is [`exceptWhen`](exceptions.md)'s, and it needs no rank:
a rule states its own exception and does not fire, so nothing has to out-rank anything. A
class between the two buys that single case and costs the total order **monotonic >
default** everywhere else — and the total order is what lets `decide/verdict` resolve a
clash by defeating the strictly-weaker member with no solver. An intermediate class turns
every unequal pair into a question of which of three ranks each side holds, for a case
already handled structurally.

### A bare re-assert never downgrades the class

A re-assert takes the stronger of the two classes (`strength/max`), never the weaker. The
mark is resolved from *content*, the way a re-asserted rule's slots are
([canonicalization.md](canonicalization.md)).

The alternative — last-writer-wins, the mark taking whatever the latest assertion carried
— reads a re-assert's silence as a claim. A re-assert carrying no `:strength` states
nothing about the class; the `:default` it falls back to is the entry point's fallback, not the
caller's claim. Treat that silence as a downgrade and arrival order decides belief: assert
`S` known-true, re-assert it bare, then assert the known-true `¬S`, and a last-writer-wins
mark leaves `S` **defeated**, while the same three sentences in the other order leave the
pair an irreducible clash. `strength/max` is commutative and idempotent, so every order
agrees and a third assertion changes nothing. Narrowing a class is deliberately not a
re-assert but `retract!` and re-assert — the retraction takes the mark with it, so nothing
is inherited across one.

### A firing is capped by its weakest ground

A justification confers `min(its own strength, the weakest of its antecedents' classes)`,
and the taxonomy edges a firing names — a `genl` edge a subsumed match climbed, a `genlCx`
edge the conclusion's context reads the rule or facts over — are grounds like the facts and
cap it the same way.

Without the cap, a bare rule over a merely-default premise would conclude `:monotonic`,
and a rule would **launder** a default into something a directly-asserted default cannot
contradict: a conclusion carrying more authority than any of its grounds. Read across a
merely-default context edge, known-true facts under a bare rule conclude `:default` for the
same reason — the sighting is as defeasible as the edge that carries it, and a conclusion
stronger than the wiring it was read over is the same laundering.

A **premise informant is not in the cap**, though a justification is valid only while its
rule is believed. That condition is what makes retracting the rule withdraw everything it
licensed — a *validity* role, not a ground. A rule takes `:default` unless its own
assertion says otherwise, exactly as a fact does, so capping on a premise rule too would
drop every datum an ordinary rule licensed to `:default`. This is why a rule's own class
(`:strength`, what `defeat-class` answers for its handle) and its defeasibility
(`:defeasible`, which `set/defaultRule` spells and `chain/rule-fields-of` reads to decide
what its firings confer) are two slots: for a premise rule only the second moves belief,
and nothing in the engine defeats a premise rule, so the first takes part in no contest.

A **derived informant is in the cap.** A generator's mint has no assertion strength: its
class is computed from the firing that minted it, so it is the class of the fill. Without
the cap, a generator over a `:default` fill mints a rule whose firings over known-true
facts conclude `:monotonic`, and the rule launders the fill as a bare rule would launder a
`:default` antecedent. The read walk takes a `:monotonic` handle at its label, so a
laundered conclusion would stay believed after a defeat hid the fill and the mint.

### The subsumption path is the widest bottleneck, not the shortest route

A `genl` edge can itself be defeasible, so when a fact reaches a rule antecedent of a
different functor across the closure, the edges the match climbed become antecedents of
the firing and the cap above floors the conclusion at their weakest class. Which *route*
through the taxonomy the walk names therefore decides how strongly the conclusion holds,
and the obvious walk names the **shortest** one — the fewest supports the reachability can
be made to depend on.

Do not keep the shortest route here. Fewest supports is a reasonable thing to optimize and
it is not the same thing as strongest: on a hierarchy offering a one-hop `:default` edge
beside a two-hop all-`:monotonic` chain, the short route floors the conclusion at
`:default` while a `:monotonic` derivation of the identical conclusion exists and the
engine merely declined to find it. "Fewest edges" never asked how strongly each edge
holds, so the class a conclusion is reported at would be an accident of how many hops its
cheapest witness happened to take — arrival order wearing another hat, since the cheapest
witness is the one that happened to be asserted.

The walk takes the **widest bottleneck** instead: the route whose floor — the `min` defeat
class along it — is highest, tie-broken by depth then by the name order every closure read
uses, so the choice is a function of the hierarchy and never of a handle. It adds no third
class and invents no second lattice — a path's rank is the `min` over its edges' classes,
the same fold `strength` folds over a justification's antecedents, so the two compose
rather than competing. `kb/reach-strength` reads that floor off the same chosen path, so
the reported class and the witness that justifies it never disagree ([taxonomy.md](taxonomy.md),
*Strength of a subsumption path*).

Only the `genl` subsumption a firing rests on asks for the widest route, because only there
does a supporter's *class* change an answer the engine gives. The `genlCx` visibility a
placement is recorded over still takes the shortest path — most general supporter per edge
— because placement asks whether an edge is *seen*, not how strongly it holds; routing it
to the widest bottleneck would make where a firing is filed depend on a defeat class that
can move under it.

### The class fixpoint is a least fixpoint, not a single pass

`jtms/region-classes` solves the recursive class equation — a node's class depends on its
antecedents' — as a least fixpoint inside the region relabel, every in-region IN node
starting at `:default` and a semi-naive worklist iterating to stability.

A single pass would be wrong in a way that looks fine. Visited one way it reads a
not-yet-computed antecedent as bottom and under-rates the conclusion; visited the other it
reads a stale value and over-rates it — so the answer would depend on visit order, which is
arrival order wearing a different hat. The operator is monotone and the iteration starts at
bottom, so the least fixpoint is unique and therefore independent of the worklist's visit
order and of the order the knowledge arrived in. Uniqueness is also why locality costs no
order independence: a least fixpoint over the region with boundary labels fixed has the
same unique solution a global fixpoint would produce, so there is nothing for a visit order
to influence.

### Locality is a claim about every representation

The locality guarantee — no operation recomputes the whole graph — is a claim about every
representation of the network, and a perf table over the reference network tests only one.

The reference network's persistent maps are region-local by construction. The dense network
([density.md](density.md), Phase 3) holds belief in `RoaringBitmap`s, where any operation
that rebuilds a bitmap costs one pass over all of its 65,536-value containers — so it
satisfies locality up to 65,536 nodes, where there is exactly one container, and silently
violates it above. At the largest graph a reference-network table measures, nothing could
show it; it takes a rebuild over three million premises, where the copying shape costs
14.9× per premise and the reference stays flat. So whatever else a second
representation is proven to match, **cost shape is part of it** — an oracle test that
compares only answers passes a representation whose answers were never wrong and whose cost
grew with the KB.

So the guarantee is carried in three pieces, and they are secured three different ways.
**Equivalence** — a region relabel reaches the same labels a global one would — is
semantic, and `jtms_dense_oracle_test` holds it by comparing the whole network after every
step. **Containment** — the flips sit inside the published set and the touched set inside
the region — is what says a small region was *asked for*; the oracle checks it on both
networks after every step, and `jtms_locality_test` measures the published set across
graph sizes on both, since a widened region answers identically and would pass a
comparison of labels alone.

**Cost shape** is the third, and it is really two claims. That no work is paid *per
boundary node* is structural: the `Tms` protocol passes the network plus integers and
plain values and nothing else, so no implementation of it can turn a boundary read into a
lock and a slot decode, or into a round trip. That is why the strength cache is resident,
and it is what makes this a claim about representations rather than about the reference's
happens-to-be-free reads. The cost of the in-region work itself is what is left, and that
is where the bitmap-rebuild shape hides — it satisfies equivalence, satisfies containment,
pays nothing per boundary node, and still grows with the KB. Nothing structural rules it
out and no unit test reaches the scale that shows it, so it is held by `lein bench-jtms`
and by review. Which is why it is written into [nmtms.md](nmtms.md#what-a-second-network-owes) beside the
obligations that a test does enforce: an implementation that is never told about a claim cannot
be held to it.

### Where the five properties stop

The README states five properties that hold everywhere. The places below are where a
subsystem holds one of them short, each for a reason its own page states. A reader who
holds a subsystem to the README checks it against this list first. A place that departs
from a property and is not listed here is a defect, and so is a row whose reason is
missing. The last column names the test that asserts the departure, or `none`.

| property | where | what stops, and why | tested by |
|---|---|---|---|
| order | a capped read ([anytime.md](anytime.md#the-one-idea-bound-a-lazy-stream-keep-the-tail)) | A `:max-results` cap, or `take` over `ask` or `query`, keeps *k* answers in the order the index holds their handles. Sorting the matches by content first would realize the whole extent the cap bounds. | `order_independence_test/a-capped-answer-is-one-of-the-answers-whichever-fact-arrived-first` |
| order | a merge sweep past `tax/*exposure-instance-budget*` ([taxonomy.md](taxonomy.md#what-a-declaration-reaches-back-over), [equality.md](equality.md#functional-infers-equality-instead-of-throwing)) | The sweep reads a prefix of its extent in posting order, so which instances a cut sweep examines depends on arrival. Content order would force the extent the budget bounds: sorting the context ancestor set took `retract-context-cycle-scaling` from 0.08 to 0.28 ms/op at 2048 contexts (3.4x growth against a 2x bound), since a context cycle makes the ancestor set the whole graph. Each cut files a `…-truncated` violation (`core/violations`, "Bounded"). | `order_independence_test/a-revived-genl-edge-merges-up-to-the-budget-and-names-the-cut` |
| order | the justification set ([nmtms.md](nmtms.md#where-the-layer-stops)) | Belief and `why` agree in every order, and the stored routes do not in three cases: an edge defeated in the network and then revived leaves two routes, a descended `functional` or `anti_symmetric` equality keeps the route it first named, and the covering test leaves a firing placed below another in a lattice that splits one route across sibling contexts. Each keeps a justification a reader still reads, or has no second route to replace. | `none` |
| order | a symmetric fold of two bare rows ([canonicalization.md](canonicalization.md#a-mark-arriving-after-the-facts-migrates-them)) | The lower handle survives. The two rows state one proposition, so no belief reads which one stays. | `none` |
| order | the browser's listings ([web.md](web.md#a-cap-is-not-an-answer-rank-first-then-cap)) | A listing is in handle order, because paging re-slices one sequence at an offset and a content order moves under every write. | `web_test/a-term-with-thousands-of-sentexes-is-walkable-to-the-end` |
| order | an ASP solve at the time limit ([asp.md](asp.md#the-time-limit)) | Under an installed `:asp` solver, a solve the wall clock stops decides nothing that round, and which solves it stops depends on the machine's speed and load. `VAELII_ASP_SOLVE_LIMIT` stops a search by its conflict count instead, by default at 100,000, at the same point on every machine ([asp.md](asp.md#the-solve-limit)). The time limit stays as the backstop against a process that does not stop, and is the only limit when the solve limit is set to 0. | `asp_aspif_test/a-solve-past-the-time-limit-is-interrupted-not-answered` |
| order | a goal a `BackingProver` answers ([inference.md](inference.md#backed-predicates)) | The source answers at query time, so the same KB and goal can answer differently at two times with no write. The answer is not stored or relabelled, and no `why` names it. | `none` |
| locality | an aggregate over a transitive relation ([aggregate.md](aggregate.md#what-it-costs)) | Every arriving `(ancestorOf a b)` re-joins the rule over every node, and each grouping re-reads its ancestor set. | `none` (`lein bench-aggchain` measures it) |
| locality | the supersession reconcile ([equality.md](equality.md#what-a-merge-does)) | A `genlCx` edge removed, or a schematic rewrite rule removed, re-examines every superseded datum while any is superseded, since either can retire an entry no class move names (`special/reconcile-removed-supersession!`). A `genlCx` edge stored re-examines the superseded datums stored in a context below its `sub` (`special/reconcile-move`). | `none` |
| locality | the structural `genlCx` producer ([context-nat.md](context-nat.md#the-structural-genlcx-producer)) | The reconcile re-runs over every context of a declared function, and pairing one sibling group is O(k²) in it. It runs once per edge, on the transition into belief. | `none` |
| locality | a `conversionFactor` arriving ([quantity.md](quantity.md#what-a-comparison-rests-on)) | The datum re-joins every forward rule with a comparison antecedent, since nothing connects the unit table to a comparison by predicate. | `computed_support_test/the-unit-table-may-arrive-last` |
| locality | a metric bound's support ([stp.md](stp.md#what-a-derived-bound-rests-on)) | Past the walk bound, a bound rests on every supporter in its network, a sound superset. The walk is bounded because a successor chain can go round a zero-weight cycle without end. | `none` |
| locality | the derived-value caches ([caches.md](caches.md#the-bound-a-counted-cache-is-cleared-wholesale)) | A counted cache clears wholesale at its bound or on any state change, never by entry. | `literal_cache_engine_test/an-unrelated-assertion-retires-every-entry` |
| scoping | the checks a shared structure needs ([contexts.md](contexts.md#where-a-relation-property-is-read-from), [taxonomy.md](taxonomy.md)) | The `genlCx` cycle check, the `genlCx` closure and argument sorting read every context, because each decides a structure every reader shares: a context cycle, the visibility relation, and a sentex's one storage key. The stratification graph fans over the global spec closure, since a narrowed fan would admit an unstratified rule set. Lint E17 holds the allowlist of global closure callers. | `wff_edge_test/genlCx-rejects-a-cycle-through-another-context`, `context_scoping_test/the-genlCx-closure-is-global-on-purpose`, `/argument-sorting-is-a-storage-key-and-so-is-global` |
| scoping | a relation property ([contexts.md](contexts.md#where-a-relation-property-is-read-from)) | A `decontextualized_predicate` declaration is lifted into `CxUniverse`, so every context reads it. A relation's algebra is a claim about the relation, not about a subject matter. | `context_scoping_test/predicate-metadata-is-a-licence-the-whole-kb-holds` |
| scoping | a NAT's mint ([nat.md](nat.md#typing-an-application-that-is-never-minted)) | The mint reads its result declarations globally and materializes into `CxUniverse`, because what a term denotes does not vary by reader. The check on an application stays scoped. | `arggenl_test/a-result-declaration-a-context-cannot-see-does-not-refuse-it` |
| scoping | the browser's term graph ([web.md](web.md#a-terms-shape-drawn)) | One edge in two contexts is drawn once, and the graph labels no edge with a context. | `none` |
| belief | levels 0 and 1 ([levels.md](levels.md#operators)) | The two levels answer about storage, so a defeated sentex keeps its handle there. The floor defaults to level 2. | `property_cells_test/levels-read-no-defeated-fact` |
| belief | `CxEverything` ([contexts.md](contexts.md#cxeverything-syntactic-and-a-named-opt-out-of-belief-filtering)) | The named opt-out reads the store with no belief and no context filter. The as-stored reads (`reads/as-stored-…`, lint E16) and a profile's counts read storage the same way, under names that say so. | `query_context_test/cxeverything-sees-a-defeated-default` |
| state | the refusal record ([exceptions.md](exceptions.md), [nmtms.md](nmtms.md#3-separated-state)) | Firings a closed extent or a separation refuses are sentences no store holds, so `recover` re-derives them. A firing an argument conviction convicts is stored and held OUT by the argument hold. | `lein lint`'s `derived` check, `HOLDS_CONTENT` |
| state | the rete matcher's alpha memories ([nmtms.md](nmtms.md#3-separated-state)) | Under `VAELII_RETE=1` or `rete/track!`, the matcher keeps stored facts by functor and argument in its own index beside the IndexStore. | `lein lint`'s `derived` check, `OUTSIDE_INDEX` |
| belief | a reader thread beside the writer ([storage.md](storage.md#the-single-writer-contract)) | A read takes the postings and then belief per candidate, so a match stored or withdrawn between the two reads is missing. Beside a settle, belief is held but the taxonomy closures are read as the settle moves them. One state per read needs a realized answer and a retry, or a versioned store. | `none` |

A quantity comparison in a forward rule reads the unit table at `'?ctx` and is not a row:
placement puts the conclusion only where the table is visible, so a sibling of the table
derives nothing ([quantity.md](quantity.md#the-table)).

### Two TMS implementations, not one

The network sits behind a `Tms` protocol with a `:reference` and a `:dense` implementation
rather than one adaptable structure, and two properties are why — both easy to assume and
both wrong. (What a *third* one would owe is not restated per implementation:
[nmtms.md](nmtms.md#what-a-second-network-owes) lists the four obligations with the test that enforces each.)

A dense network cannot simply replace the reference. `RoaringBitmap` is mutable, and
`jtms_atomicity_test` asserts that a mutation applies all-or-nothing; a mutable bitmap inside
a persistent value would break `swap!`'s retry and let a reader observe a half-applied
relabel. So the dense one serializes its writers on the write lock of a `StampedLock`
and validates its readers against them (below), while the reference one gets its consistent
snapshot from a single deref.

Order independence rests on the backward dependency and the forward propagation being the
**same** edge set. The class fixpoint re-examines a node when something it derives from
moves, reached through `:consequences`; if a justification id were ever rebound to a
different justification, a node's `:supports` would name a justification that now concludes
elsewhere, and its class would depend on a value the propagation can never carry to it — at
which point the answer depends on visit order, in either implementation. `p/next-id` is
monotonic, so the engine cannot construct that state.

### Tie-breaks and orderings key on content, not the handle

Every place the engine linearizes a set of beliefs — the tie-break in a dilemma, the stored
antecedent vector, a report's two sides, the list of reports, a list of justifications —
orders on **content**, never on the integer handle. This is one rule, and it is the subtle
half of order independence, so it has one home.

The handle is allocated in assertion order, so a lower handle marks a belief typed into the
KB earlier — "typed first" throughout this section means exactly that. Key any of those orderings on it and arrival
order is smuggled back in: the Nixon diamond elects the pacifist or the non-pacifist by who
was typed first; `(first (:sides c))` on a clash report means "which side was typed first"
on a report whose `:sentence` reads the same either way; `(first (contradictions kb))`
answers which pair was typed first on a call whose every other reading is
order-independent; a firing seeded by whichever antecedent triggered it would store `[h_b2
h_b1 rule]` one way round and `[h_b1 h_b2 rule]` the other. What a sentex *says* is the same
whenever it is asserted, so every one of those keys reads content: `solve/content-key` and
`kb/antecedent-order` take the sentence and then the context, and
`kb/justification-content-key` takes the informant's own sentence, its antecedents'
sentences, the firing's bindings and the conclusion's sentence and context — enough to
separate one firing placed into two contexts, which the sentence alone leaves tied. The two
`kb` keys are **structural** — `nm/compare-form` walks the two forms in place, so
nothing is printed and no ambient `*print-length*` can elide two long sentences to one
prefix, collapse the key and drop the tie back onto arrival. `solve/content-key` is the
one printed key of the three, with the print vars bound off, and it alone appends the
handle — only for a pair a reader cannot otherwise tell apart, since the solver needs a
*total* order to name atoms stably across runs. That last step does not undo the
rule: two beliefs with an identical content key *say the same thing*, so which one sorts
first is unobservable, and the handle separates only beliefs that are interchangeable —
never two that differ. Content decides between different beliefs; the handle only sequences
duplicates. The choice a dilemma's tie-break
makes stays arbitrary; arbitrary and stable is the contract, arbitrary and order-dependent
is the bug.

The informant enters a content key as its *sentence*, never as its handle: two
justifications for one conclusion usually differ in their rule before anything else, so a
handle there would decide the whole comparison on which rule was typed first. Ordering the
antecedent vector once, where it is built, is what makes `why`'s `:because`, `why-not`'s
`:missing` and `preview`'s `:antecedents` functions of the knowledge rather than of the
write.

The rule reaches one more shape, which is a read rather than an ordering: taking **one**
member out of a set. `matches-visible` promises the set of matches and the three extent
readers (`sentexes-in-context`, `sentexes-with-functor`, `sentexes-with-arg`) answer
everything under one index key — none of them promises which comes first, so a `first` on
one is a question about what the postings enumerate, and that is arrival order again. A
caller wanting a single answer orders on content before it takes one, bounds the read and
counts (read 64 of a functor's facts and answer the arity most of them carry), or states
why there can be only one — a `functional` predicate leaves one
value in the slot, a second symbol merging into the first through the `(equals V1 V2)` the
KB derives from the pair and a second non-symbol forming a nogood the settle decides, and resting on that is a
claim recorded here.
`sort_by_content_key_test`'s positional-take scan reads `src/` for the ones that do
neither.

Each of those scans reads the ordering **key** as a *form*, from the call to the key's
own closing paren, rather than as the rest of the call's line. Reading it as the rest of
the line misses a key written on the next line, and the scan then passes a call it should
have flagged. A guard that narrows what it checks without turning red is the failure mode
this page collects. The same reading
carries a fourth scan that is about cost rather than order: `sort-by` runs its key fn
inside the comparator, so a key that reads the KB is a taxonomy closure re-read
~2·n·log₂n times where `nm/sort-by-content-key` reads it n times.

### The touched set is a superset, not the flip set

`settle` publishes the region it moved so three readers — a consequence preview, a
consequence report, a change feed ([preview.md](preview.md), [feed.md](feed.md)) — get one
answer instead of each diffing the believed set at O(KB) per write. A preview built on
that diff measured 4.4 ms / 41.6 ms / 401 ms at 2.7k / 23k / 224k stored sentexes, against
0.72 / 0.65 / 0.63 ms over the region (corpora from `vaelii.host.io.generate`, 40
predicates and 200 types, one rule, a one-fact batch that fires it; median of fifteen
after a warm-up). The touched set deliberately means *what I published about this datum may be
out of date*, which is a shade larger than *whose belief flipped*.

That extra shade is required. A **redundant justification** — a second derivation of an
already-believed conclusion, conferring no stronger a class — is the write the JTMS declines
to relabel for, and that fast path is what collapses a recursive forward load from
O(derived²) to O(derived). Belief does not move, so no label does; but in a dilemma the
engine declines to decide, and the *reason* it hands back is the whole answer — so the
consequence's handle is noted as touched even on the fast path, O(1) at the write. Polling
every standing pair for its support count at report time would be O(standing) per settle
instead. Every consumer reads the touched set as a superset, so an extra handle costs a
re-derivation and never a wrong answer.

### The settle memoizes standing clashes

`settle` runs after every mutation, and the inherited clashes carry forward the answer for
any claim whose inputs did not move, while the negation, tuple-mark and membership nogoods
it places come off a write-time index and are never re-derived: a membership nogood is
kept per term, read again only when the term's memberships or the separations move. This
is a memo on the recomputation, not an optimization to taste.

One check per standing pair per settle is quadratic in the clashes a load creates: measured
at roughly 35 ms an assert with 300 standing definitional clashes against under 10 ms with
50; `lein perf`'s `clash-arbitration` and `negation-arbitration` hold the per-assert cost
flat in the standing set. The index is sound because it reads as **values** every input a
separation reads — the separating and covering part lists and the disjoint metatypes'
membership (`tax/separation-inputs`) — and the lower end of
every `genl` edge that moved (`tax/moves-since`), and reads the separations again over the
type pairs a move can reach.

The rule the whole scheme rests on: **a nogood whose detection reads a belief-following
cache its own member supports is not stable.** That is why an arity binding is a ground of
its nogood and never a member: the binding is forced-monotonic, so no defeat
removes the premise the conviction reads, and the nogood is the offending tuple alone.

### A removal suspends before it deletes only under a bound

A bounded `retract!` or `edit!` suspends the removed premises and settles before deleting
them, so the caller's bound reaches the re-chain the removal releases
([inference.md](inference.md#stopping-a-run)). An unbounded removal deletes and settles
once. Suspending before every removal measured `lein perf-ab`'s `retract-reask` probe at
115.6 ms on the base and 240.6 ms with the suspend (2.00x, five of five pairs slower, at
6847b71c9). The suspended removal settles twice: once with the premise out of belief, and
once after the deletion, because a deletion moves the count-trie counts an aggregate rule
reads ([aggregate.md](aggregate.md)). Belief after the call is the same on both paths. A
conclusion the release re-derives keeps its record under a bound and comes back at a new
handle without one.

### An un-merge re-seeds through a second channel

A datum displaced by an equality merge is superseded while its twin joins in its place, so a
partner arriving during the merge concludes at the twin's spelling. Stop believing the
equality and the twin is swept while the displaced spelling comes back — and the conclusion
has to be made again at the surviving spelling, or the KB believes both antecedents of a
forward rule and holds neither spelling of what they conclude. `settle` re-seeds the
recovered spellings and settles again.

Two other designs lose to that one on what they cost elsewhere. **Moving the reconcile into
the settle loop** keeps a single fixpoint, the better property in the abstract — but the
reconcile runs on the write path, and `settle-finish` publishes the flips it recorded
there (`special/take-supersession-moves!`), so a reconcile inside the loop would have to
thread its own flips forward or a merge would stop being reported as `:believed-removed`
at all: a change to what every preview and feed event says, to save a re-derivation. A **re-enter signal** from `settle-finish` is this same
second-settle loop with the bound further from what it bounds. What the shipped shape costs
is that a KB whose settle un-merges something settles twice; one that does not pays a deref
of an unbound var.

### A nogood must survive being acted on

A nogood is not merely a set of incompatible sentexes: it is a set the settle may resolve
by **defeating a member**, which makes admission a stronger question than incompatibility.
The criterion ([nmtms.md](nmtms.md), *What qualifies as a nogood*) is that a nogood stays
derivable exactly as long as what it convicts stands.

`arity` is the case that makes it concrete, and the alternative to avoid is to file the
binding as a member and let the class decide — it names a second believed sentex, it ranks
like a definitional clash, and the machinery is already there. The binding answers from a
cache that follows belief, so a defeat aimed at the `(arity P n)` declaration removes the
conviction's own premise: the offending sentex goes on standing, nothing can look at the
pair again, and the KB is left holding exactly what the check exists to catch — silently,
because the report is derived from the pair too. So the binding is a ground on the
forced-monotonic set, and the nogood is the tuple alone
([taxonomy.md](taxonomy.md#arity)).

The line is **not** "a member the detection reads through". That wording indicts
`preserving-nogoods`, which is sound: its members deliberately include the reasons the
claim was inherited — the general claim, the declaration permitting the move, the relation
edges the reach travelled. Defeating one of those does dissolve the detection, and there it
is the answer rather than the bug, because an inherited claim has no sentex of its own for a
defeat to reach instead of its reasons; withdrawing the reach withdraws the claim, and the
reason stays defeated so it stays withdrawn. The two are separated by what stands
afterwards, not what the detection touched. `nogood_admissibility_test` asserts the
member sets of all three shipped sources against the criterion.

### Discovery does not read argument preservation downward

Discovery never enumerates the tuples an arriving claim reaches below it. A stored claim
the arriving one denies is re-asked from the predicate's stored extent
(`preserving-nogoods`), and an `anti_transitive` step only preservation reaches is not
enumerated at all ([nmtms.md](nmtms.md#where-conviction-is-one-sided)). Enumerating them
would take a candidate rule that reads the **spec-side product**, the tuples strictly
below the arriving claim: `specs(a) × specs(b)` per moved fact of a preserved predicate.

Do not add it. On a 4-way, 3-deep hierarchy under each of two roots, with 85 types below
each, that is 85 × 85 = 7,225 candidate tuples for one claim, against the 2 postings the
visibility question reads off an argument root. The product grows as the square of the
hierarchy below the claim, and the root read does not grow at all.

`anti_transitive` does not enumerate a step that only preservation reaches, for a second
reason. Reading one would add a one-sided conviction inside a nogood whose members have to
convict each other symmetrically, where the steps `matches-visible` finds convict
symmetrically as they stand.

### There is no second axis

Defeat-class alone cannot separate "birds fly" from "penguins do not" — both are defaults,
and since strength propagates, the exception cannot buy rank from its rule either. The
tempting second axis is a **specificity heuristic**: score a type by the size of its
reflexive-transitive `genl` up-closure, a rule by the greatest such score among its
antecedent predicates, a datum by the greatest among its valid justifications, and on a tie
in class let the more specific member win.

Do not build it. `exceptWhen` makes the relation such a heuristic can only reconstruct
explicit: the exception is stated *on* the rule it excepts, so the general rule does not
fire and there is no tie to break. Deriving an ordering from the `genl` hierarchy is
inference *about* the knowledge rather than *from* it — it works when the exception happens
to be keyed on a narrower type and silently ties when it is not, so whether it applies
depends on how the ontology was written rather than on what it says. There is a single axis,
defeat-class, and a default/default clash it cannot separate is reported as a dilemma rather
than decided.

### The transitivity a declaration names is checked by `wff`, not by `arg`

`wff/arg-preserving-problems` refuses `(transitiveInArg P n R)` when no context holds
`(transitive R)` and `R` is neither `genl` nor `genlCx` ([inherit.md](inherit.md#the-transitivity-has-to-have-been-declared)).
Do not replace it with `(arg transitiveInArg 3 transitive)`. `arg` is open-world: an
argument with no type violates nothing, so the declaration would convict a relation that
carries some other type and admit one that carries none. Naming a relation before typing
it is the common authoring order, so the admitted case is the common one.

### A both-open transitive goal is answered from the extent, not the closure

`TransitivePredicateProver` answers `(P ?x ?y)` with nothing, and the registry answers the
goal from `P`'s stored extent ([taxonomy.md](taxonomy.md#predicate-metadata), "The other
direction: a forward join reads the walk"). Do not enumerate the closure for it. A
transitive closure is quadratic in a chain's length, so the closure of a 1M-node chain
holds about 5 × 10^11 pairs. A lazy sequence does not bound the work: `reach` is a
fixpoint, so the first pair costs a whole node's closure. A bound end bounds both the work
and the answer by one node's reach, and a caller that wants the closure binds one end per
source term.

### A composite mark derives its parts by rule, not by a `genl` edge

Three `core.txt` forward rules derive `(symmetric P)`, `(transitive P)` and `(reflexive P)`
from `(equivalence_relation P)`, and the function marks derive `(functional P)` and
`(functionalInArg P 1)` the same way ([taxonomy.md](taxonomy.md#predicate-metadata)). Do
not replace the rules with `(genl equivalence_relation symmetric)` and its siblings. A
`genl` edge answers the query `(symmetric P)`, but a membership inherited through `genl` is
not a stored `(symmetric P)` sentex, and only a stored one reaches the mark ingestion that
sets the `:symmetric` property the enforcement reads. `core.txt` states the edges as well,
and they classify while the rules enforce.

### The arity classes are separated by name, not by `sibling_disjoint`

One `(separating fixed_arity unary binary ternary quaternary quinary)` declaration in
`core.txt` separates the five arity classes
([taxonomy.md](taxonomy.md#the-predicate-meta-ontology)). Do not replace it with
`(sibling_disjoint predicate)`. `predicate`'s specializations are every classification of a
relation, and one predicate belongs to several at once: `arity` is a `binary_predicate` and
an `instance_relation_predicate`. The mark would separate pairs that hold together.

### `TransitiveInArgProver` answers no goal open at a preserved position

The prover answers a goal whose preserved positions are bound, and leaves a goal open at
a preserved position to the fact and rule provers ([inherit.md](inherit.md#reading-it-back)).
Do not enumerate that case: the reach from an unbound term is the whole relation, so the
answer set is the inverse reach of every stored claim of the predicate, which reads the
whole extent and each claim's reach to answer a question a bound position answers from
one reach. The
forward join does enumerate, since a conclusion is drawn per tuple whether or not a goal
asks for it ([inherit.md](inherit.md#forward-chaining-on-a-claim-nobody-stored)).

### A clash reading is sorted at the read, not on the settle path

`clashes/read-clashes` builds the conflicts and the dilemmas in the order the
`contradicts` extent answers in, and `clashes/ranked` orders a reading when a caller asks for one
([nmtms.md](nmtms.md#the-clash-reports)). Sorting on the settle path puts
O(standing log standing) comparisons on the path every mutation runs, for a reading nobody
may ask for: 1.60 ms per assert against 1.07 ms with the sort at the read, on `lein
perf`'s `negation-arbitration` at 800 standing dilemmas. The cost of the shipped shape is a
rule: every reader of `conflicts-of`, `contradictions-of` or `contradictions-at` owes the
`ranked` call.

### A settle hands no nogood to a solver

Only `:default` content is ever decided; `:monotonic` is the fixed background a solve
reasons *from*. `decide/verdict` answers every nogood with a defeat, a dilemma or a hard
clash, and the settle places that answer, so a settle builds no `Program`, and a
solver-side guard in `settle` would guard a path no settle takes. Labeling holds the
split by construction: its `Program` offers only
the dilemmas' tied, defeasible members as assumptions, and `local-labeling` reads the
solver's `:defeat` only as a subtraction from those assumptions.

`set-solver` takes any implementation, so a third-party solver's `:defeat` naming a
known-true handle would withdraw content the engine knows to be true if it were read as a
defeat list. `asp_label_test` covers the surface: a plain rebuttal reaches no solver at
all, and a monotonic handle is never given an atom.

### The ASPIF emitter encodes only what a program uses

`vaelii.impl.asp.aspif` writes the rule line (facts, choice atoms, normal rules,
integrity constraints, weight bodies), minimize and output, and `vaelii.impl.asp.atoms`
interns two kinds of value: a sentex id and a contradiction descriptor
([asp.md](asp.md#the-encoding)). Do not add encoders for projection, externals,
assumptions, heuristics, acyclicity edges or disjunctive heads. No program the engine
builds emits one, so no test would execute it, and an encoder no run executes is
unverified text generation. A third interning kind is refused for the same reason: every
atom in a program is a contested assumption or a violation.

### A solve's grounding is not stored

`do/label` grounds its choice heads in memory, keys them by program-local ids, and returns
the menu as `:choices` ([solving.md](solving.md#dolabel-base-into-mode)). Do not persist
the grounding. It is recomputable from the `assumptionRule`s and the base's belief, and a
stored copy carries no justification linking it to either, so nothing retracts it when
the base changes.

### A labeling's copies are `:monotonic` in an inheriting context

`do/labeling` writes `(genlCx Ctx Base)` and a `:monotonic` copy in `Ctx` of each kept
assumption ([labeling.md](labeling.md#ctx-inherits-and-the-labeling-is-recorded-by-strengthening)).
Two alternatives fail:

* **A copy at `:default`** ties with the side it is meant to defeat, so it reports a
  second dilemma instead of deciding the first: `contradictions` goes from 1 to 2, and a
  second labeling reports the dilemma three times.
* **A detached `Ctx`** leaves `contradictions` at 1 and the base untouched, but holds only
  the labeled literals and inherits no background, so a query in it answers from the
  labeling alone.

The `:monotonic` copy in an inheriting context leaves `contradictions` at 1, and `Ctx`
answers from the background with the dilemma decided.

### A labeling's solve ignores the installed solver when a backend is reachable

`label/labeling-solver` returns `edge/edge-solver` whenever a backend is reachable, and
the installed solver only otherwise ([labeling.md](labeling.md#the-labeling-and-its-classification-must-agree)).
Do not solve with `(:solver kb)` while a backend classifies: `classify-program`
enumerates optima, which only ASP does, and a labeling from the greedy stub answers from
a different search. On two nogoods sharing a member the two diverge:

```
stub  defeats {1,3} -> labels {2}     classification: {:true {1,3} :false {2}}
ASP   defeats {2}   -> labels {1,3}
```

The stub's labeling keeps an assumption that holds in no optimum and drops two that hold
in every one, and committing it would defeat inside `Ctx` the atoms the classification
calls forced. With no backend the two degrade together: `classify-program` reports every
contested assumption `:supportable`, which any labeling satisfies.

## Namespaces and layering

Defends [namespaces.md](namespaces.md).

### The recursion calls live in wiring.clj, not at the call sites

The engine's requires run one way, from `kb` up through `checks`, `special`,
`integrate`, `chain` and `settle` to `vaelii.core`, and the compiler checks every edge.
Four recursion targets break that order, and all four live in `impl/wiring.clj` instead
of at the call site that needs them.

None is a misplaced function waiting to be moved somewhere that restores the one-way
order — each is genuine mutual recursion. `assert-sentence` is called back from
`impl/nat.clj`, `impl/skolem.clj` and `impl/quasiquote.clj` because storing is a whole
assert — naming, the definitional checks, the index, chaining, settle — so the write path
itself runs chaining, and chaining mints a constant by calling back into that same write
path. The cycle is in the behaviour a NAT, a skolem witness or a quasiquotation mark
needs, not in how the code happens to be arranged, so no rearrangement removes it.
`solve-goal` is the prover registry that `impl/resolution.clj` calls to discharge a
deferred antecedent, and `unknown` runs that same registry back over its own argument —
negation-as-failure is mutually recursive with the chainer that asked for it, not merely
calling down into it. `impl/except.clj` asks `impl/inherit.clj`'s claim walk for a second
route, and the claim walk matches facts through `res/matches-visible`, which reads the
excepts back through `except`; moving the walks out of `inherit` leaves that loop intact.
`impl/oplog.clj` replays a sealed store's logged frames through `vaelii.core`'s write entry
points during the `open-kb` that loads it.

A layering *inversion* — a namespace above `vaelii.core` that consumes its public API — is
a different case, and none is written here: a call that can point downward is made to point
downward. `impl/io/import.clj` recovers a loaded dump through `impl/recovery.clj`, below
`vaelii.core`, and both `vaelii.core/recover` and the importer call it downward.
`impl/predall.clj` runs its audit through `impl/provers.clj` with each goal prepared by
`quasiquote/prepare-goal-for-read`, and the `genlCx` ancestor scoping it depends on is
applied in the matching layer below anyway ([predall.md](predall.md)). Both are below
`vaelii.core`, which requires them, so the public audit and import entry points are
ordinary downward delegations.

Gathering the two in one file beats leaving each as a `requiring-resolve` at its own
call site. Scattered, a `requiring-resolve` is invisible: nothing counts it, nothing
stops the next one, and the set of places the layering is broken can only be recovered
by grepping for it. Gathered, they are an inventory — each entry owing the reason it
cannot be an ordinary require — and `lein lint`'s E8 fails a written-out
`requiring-resolve` anywhere else under `src/`, excepting the optional dependencies it
names by target. Only the written-out form breaks the one-way order: a symbol computed off
a keyword-dispatch registry names no edge at read time, so E8 never sees one. An atom a
higher namespace fills at load is the same edge with no `requiring-resolve` at all, and
E20 fails that form: a lower namespace that answers wrongly until a higher one has loaded
depends on load order, which a `requiring-resolve` does not. A call with a
real downward fix takes the fix; one that lands in the inventory argues for itself in
writing first.

### What a term says lives below what the engine does about it

Everything the engine interprets about a functor is two things: what the term *says* —
its sentence shape, the table it caches into, the lanes that read it — and what the
engine *does* about it, the integrate / disintegrate / rebuild arms and the
well-formedness check. They are written in two namespaces, `vaelii.impl.predicates` and
`vaelii.impl.special`, and joined at load. Keeping them adjacent is the obvious
alternative and it is not available.

The arms need functions from four layers — `taxonomy` to install a mark, `wff` to check a
shape, `checks` to convict, `settle` to sweep — so a namespace holding arms sits at the
**top** of the require order by construction. Put the data there with them and `taxonomy`
cannot read it, which is precisely the namespace that most needs to know which relations
it closes. So the data goes to the bottom, requiring nothing but `clojure.*`, and every
layer above reads it: [predicates.md](predicates.md) lists the seven projections that result.

Splitting them buys a check that adjacency cannot give. Two halves written side by side
agree because whoever wrote them agreed; the agreement is maintained by review, and review
is what the defects here get past. Written apart and *joined*, the agreement is arithmetic
over two enumerations, and the join is a function that can refuse: `:cached` with no cache
triple, `:checked` with no `:wff` arm, a functor armed and never declared. Each is a defect
neither half can see alone, and each reports nothing at runtime — a mark installed by one
arm and not removed by another leaks silently rather than throwing.

Where a field seems to want a *function* it holds a keyword naming one, resolved by the
layer that owns the function. That is the whole cost of the split, and it buys the
direction of the requires.

### The spelling convention is a biconditional on arity, not a one-way rule

`assert` refuses a snake_case functor at any arity but 1 and a camelCase functor at arity 1
([naming.md](naming.md#the-spelling-is-a-biconditional-on-arity)). A one-place predicate
denotes a set, not a set of tuples, and `genl` orders sets; OWL's classes and properties
and Cyc's collections and predicates mark the same split. A rule enforced in one direction
only would leave `(warmBlooded Muffet)` legal, and an author could not read a role off a
camelCase name.

### A naming refusal skips `ex-info`

`naming/check!` builds its `ExceptionInfo` with the constructor. `clojure.core/ex-info`
(1.12) passes every exception to `elide-top-frames`, which materializes the stack trace
into a `StackTraceElement[]` to drop its own two frames, so its cost grows with the depth
of the throwing call. A loader that asserts a corpus sentence by sentence and counts the
refusals throws once per refused sentence. Building one refusal took 6.3 µs through
`ex-info` against 0.8 µs through the constructor at the top of a stack, and 23.7 µs against
4.4 µs forty frames down. On a profile of a converted OpenCyc load, `check!` was all of
`assert`'s time for a refused sentence, and `ex-info` was three quarters of `check!`. No
`lein perf` case measures this. The elided frames are `ex-info`'s own, so the
constructor's trace loses nothing.

## Storage and the single writer

Defends [storage.md](storage.md).

### An as-stored read is named, never implied

Every `IndexStore` posting is storage rather than belief — a defeated default, a
withdrawn conclusion and a retired spelling all stay in it, because all three are
revivable and the JTMS is where belief lives. Both readings of a posting are therefore
legitimate, and a great deal of the engine wants the stored one: a stratification refusal
is about what is written, a re-check trigger has to over-approximate, a report on rules
that never fired must include the rules that never fired.

What is not legitimate is leaving which one unsaid. Read straight off the protocol, a
caller that meant to filter belief and forgot looks exactly like one that meant not to —
the difference is invisible in the code, invisible in review, and shows up as a wrong
answer on the first KB that defeats something. Comments do not close it: the two reads are
the same call, so there is nothing for a comment to attach to that a copy-paste will not
carry along with it.

So both readings get a name — `reads/as-stored-…` and `reads/in-…` — and the raw
protocol read is refused outside the implementers (`lein lint`'s E16). The as-stored entry point
is the one that had to be named rather than left as the default, because it is the one
whose omission is silent: a missing belief filter answers *more* than it should, and more
is what an unfiltered read looks like whether or not anybody chose it. Naming it also
forces the docstring, which is where the actual argument lives — the allowlist in the lint
check records that a caller has a reason, and the docstring says what it is.

The same argument, one relation over, produces `tax/genls-global` beside `tax/genls`
(E17): a scoped closure and a global one return the *same object* on a KB where no edge is
context-restricted, so the caller that meant to scope and did not is right on every KB but
the one it is wrong on.

### Records and the index are separate stores

The record store and the index store sit behind separate protocols rather than
one, and the split follows directly from an asymmetry between what each holds. The
records are what has to survive: lose one and the knowledge behind it is gone, so
durability is the record store's problem. The index is a cache over the records —
every entry is recomputable from them, which is what lets `reindex` throw the whole
index away and rebuild it from scratch. Merging the two into one store would force
a single durability answer onto both, either persisting index structure that adds
nothing (since it is always rederivable) or leaving records exposed to whatever
cheaper guarantee suits the index. Keeping them separate lets each answer to what it
actually is: the record store to durability, the index store to representation.

### RAM records under a durable index is refused

The `:disk-log` index needs durable records, and RAM records under it is the
pairing `open-kb` refuses. The index is derived from the records, so persisting it
over a record store that empties at JVM exit would leave index files on disk
describing records that no longer exist once the process ends. The next open of
that directory would find a populated-looking index and answer every query out of
stale index state rather than out of any record actually present, with no signal
that anything is wrong. Refusing the pairing outright is cheaper and safer than
trying to detect or repair that mismatch after the fact, so the axis combination is
rejected before a KB is ever built from it.

### The two records are named for the sentence's shape, not for its role

Defends [storage.md](storage.md#the-sentex-records--literalsentex-and-rulesentex).

The record holding a non-rule sentex is `LiteralSentex`. The tempting pair is
`FactSentex` / `RuleSentex`, which looks like the obvious split and is wrong: that record
holds a fact, a metadata declaration **or** a query pattern, and only the first of those
is a fact. `literal` is the one word covering all three, because it names the sentence's
*shape* — one signed predicate application — rather than the role a caller puts it to.

Shape is also what the split is for. The discriminant every consumer uses is
`(some? (:antecedent sx))`, a question about structure, and the reason the two records
exist at all is that a literal must not carry the six rule-only slots at 100M+ facts.
A name taken from the role would have to be re-read against the structure at every use.

### Frames are positional, not tagged

A frame holds its record's fields positionally rather than as a self-describing
map, because nippy's default encoding writes the record's type tag and every field
name into every frame it serializes. Measured on a corpus of ordinary ground facts,
that per-frame tagging costs **over half** the store's size — more durable bytes go to
field names and type tags repeated once per record than to payload. A positional frame
carries only the values, in a fixed field order the decoder already knows from the
frame's shape, so the redundant tag and name bytes are never written at all.

### The index WAL logs the operation, not the value

The index's write-ahead log records the write operation itself — `[:add-to-set k
m]`, `[:increment k]`, and so on — rather than the value the key holds after the
write. Logging the resulting value instead would mean re-serializing the whole set
on every add: the i-th add to a set of size i would write a value of size i, so N
adds to one key would cost O(N²) total WAL bytes rather than O(N). A few roots take
this hit hardest — `[:predicate-extent :handles [p ctx]]` and the common contexts — since they are
exactly the keys a bulk load adds to thousands of times each. Logging the operation
keeps every write O(1) in the size of what changed, independent of how large the
set it is changing has already grown.

### Torn tail recovery reads lengths, not frames

Finding where a log's readable tail ends is answered by reading each frame's
length and skipping ahead, never by decoding the frame's payload. The question
being answered is only how long the log is, not what it contains. Answering it by
thawing every frame ties the length-finding walk to the frame decoder's own ability
to read that data — and that coupling is exactly what makes a record class rename
dangerous: thawing every frame to find the tail would read the decoder's failure on
old data as a torn or unreadable log, and delete the store it could not decode
rather than the store it could not read. Reading only lengths keeps the walk
independent of the frame decoder, so a decoder that cannot read old data has no
power to make the recovery path erase it.

Three logs are decoded whole on open because their frames are the state the open
rebuilds: the token dictionary, the index's `kv.log` and the operation log. Their scan
follows the same length chain, and a frame that fails to decode ends the log only when
it is the chain's last frame. A failure with frames after it is refused as
`:damaged-frame`, naming the file and the offset. Stopping there instead would read one
bad frame, or one `OutOfMemoryError` inside a thaw, as the end of the log. A token
dictionary cut short that way made the open tombstone every record citing a later token.
[storage.md](storage.md), "Durability + crash-safety", has what each log does with the
refusal.

### The columnar and dense backends use unsynchronized fields

The `:columnar` and `:dense` index backends hold their mutable state in
`^:unsynchronized-mutable` fields — and, for the token dictionary the columnar trie
labels its edges from (`vaelii.impl.tokens`), in a bare `HashMap` and `ArrayList` —
rather than behind a lock or an atom, unlike the
rest of the engine's single-writer contract. Making them synchronized would buy a
consistent snapshot for an incidental reader thread — one who reads the index
concurrently with the writer, such as a browser thread beside a REPL's KB — but the
engine's own single writer never needs that guarantee, since it is always the
thread doing the writing. The walk reads these fields at every frontier node, which
is the index's hottest loop, so paying for a volatile read or a lock acquisition
there would tax every lookup to protect a case that does not occur under the
contract the engine actually requires. The cost is pushed onto whoever keeps an
incidental reader off the writer's thread or behind a synchronizer of their own,
rather than paid by the writer on every read the walk makes.

The **dense truth-maintenance network** (`:tms :dense`) makes the opposite call, and
the difference is that it is the *default* — an opt-in index backend can push the
synchronization cost onto whoever selected it, but a default cannot ask that of every
KB, so it must honour the incidental-reader guarantee itself. It does, through a
`StampedLock`: point reads run optimistically and validate, so the steady-state read
stays lock-free like the index walk, while a reader that races a relabel is validated
into a consistent retry rather than left to tear. What the steady-state `in?` pays for
that is an optimistic read and a validate, and no allocation — the torn case is marked
with an interned keyword, measured at 0 extra bytes against the unlocked read. The dense
probe is still an order of magnitude faster than the reference network's hash-set lookup
it stands in for as the default ([density.md](density.md)), so unlike the index there is
no hot-loop tax to weigh against the guarantee. Iterating reads take a shared read lock
outright; they already allocate O(nodes), so the acquisition is lost in the walk.

### A reasoning image is installed whole or not at all

A label is a fixpoint over the justification graph, and one assert can move an unbounded
region of it, so the network cannot be a write-ahead log
([why the index persists and these two do not](storage.md#why-the-index-persists-and-these-two-do-not)).
A reasoning image is a snapshot instead: the whole network and the state around it, written
between operations and installed on the next open in place of a recover
([storage.md](storage.md#the-reasoning-image)).

An image is installed only against the exact records, source identity and policies it was
written under, and any mismatch discards all of it. Nothing reconciles an image against
records that moved. A partial reconciliation would label a node with a value no derivation
over the current records produced, and a label nobody computed is the failure
[order independence](nmtms.md) rules out. Installed whole, an image is the state of the KB
that wrote it: an image written after a recover is that recover, and one written at close
by a KB built assert by assert carries that KB's labels, which equal a recover's because
belief is order independent.

The manifest covers the source as well as the records because a label is a function of both:
the same records under a changed settle rule label differently. The source identity hashes
the engine definitions recovery and the belief-deriving write entry points can run, read
as forms with comments and docstrings removed. A write whose whole effect is records, an
import among them, is outside it, since the records fingerprint covers what it wrote, and
so is any entry point a registry names only by keyword (`vaelii.core`'s `write-ops` and
`read-ops`). A prose edit keeps an image, and so does an edit to a
definition recover never reaches; an edit to a definition it reaches discards the image.
The walk over definitions reads no local scope, so a local that shares a var's name reaches
the var, and the digest covers more forms than recover runs rather than fewer. A KB running a prover or evaluatable registered from outside the engine takes no image,
because that code is outside the digest. Every mismatch class costs a recover, which is the
path an open without an image runs, so the worst a declined image does is make an open as
slow as it is with no image at all.

### The bulk-load protocol is a sink, not a batched put

A store that can write many records at once — `COPY` on a server, one packed append on the
disk log — needs the engine to hand it many records, and the obvious protocol is a `put-many`
taking a batch. It does not fit what the loader does. `import!` indexes each record from
the copy it holds and needs that record's **handle now**, before the next one is read: a
batched put decides the handles inside the store and answers them afterwards, so the loader
would have to hold the whole batch's frames a second time and re-walk them to index. So the
handle is decided caller-side and the sink is told, which is also what preserves a dump's
own numbering through a load. What that costs is one restriction stated rather than
discovered: a record written to a sink is not readable until the sink closes, since a store
buffering a copy stream has nothing to answer a `get-sentex` with. A loader reads its own
input, not the store it is filling, so nothing in the engine asks.

### The enumerations promise a Set, not a Clojure set

`sentex-ids`, `justification-ids` and `premise-ids` say a caller may `contains?`, `count`,
`seq`, `sort` and `=` the answer — the `java.util.Set` contract — rather than that it is an
`IPersistentSet`. The narrower promise is the point: the shape is what costs at scale. A
`PersistentHashSet<Long>` retains 48–75 bytes a handle — 9.47 GB at 100M records, which is
what `lein bench-budget` carries that shape to ([storage.md](storage.md)) — held while
`recover` walks the premises and the justifications on top of it; the same handles as a
`Roaring64Bitmap` behind a `java.util.Set` measure 33.0 MB over the strided run
`next-id` mints, and answer
`contains?` faster than the hash set rather than slower. Promising `IPersistentSet` would
make that substitution a breaking change for every store rather than a choice each one
makes. A caller wanting `conj` / `disj` / `clojure.set` converts with `(set …)` at the site
that wants them, which is the site that can afford it.

The disk store takes the substitution one layer in rather than at the boundary: it *holds* the
bitmap and still *answers* a Clojure set
([storage.md](storage.md#the-enumerations-and-what-a-handle-set-costs)). Residency and a
caller's peak allocation are separate arguments, and keeping them apart is what let the
first be won without touching the second.

### A frame naming a class is refused, never resolved

Every nippy thaw the engine runs over a file goes through one entry point
(`vaelii.impl.io.thaw`), and that entry point's allowlist of class names is **empty**: a frame
that names a class is refused (`:disallowed-class`) before the name is resolved.

The reason it has to be an entry point rather than a trust is what a class name costs on the way
in. nippy's frozen form can name a class in three of its type ids, and reading one
resolves the name and *builds from it* — a record frame loads the class and invokes its
static `create`, a deftype frame invokes the first public constructor over the fields
that follow, and a `Serializable` frame opens an `ObjectInputStream` over the bytes that
follow. A store directory and a dump are whatever an operator copied, so all three are
reachable from a file the engine is handed, and only the third is allowlisted by the
library at all — behind a dynamic var an embedding application is invited to widen.

Empty is the right allowlist because it is what the formats already promise. A dump
frame is a field map and carries no class name by the format's own rule
([storage.md](storage.md)); a log frame is a positional vector for a size reason; and
every leaf a sentence may carry is a type nippy has an id for. So a name in a file is a
name this engine did not write, whatever it turns out to be.

An **expected-version check** holds the wrap to the nippy release it was written against. Only the
`Serializable` allowlist is a published hook; the other two readers are restricted by wrapping
nippy's own vars, and nippy's call to `serializable-allowed?` is an implementation detail
of the same release. A bump that renamed any of the three would fail the namespace at
load, which is visible enough — but one that kept the names and stopped routing a class name
through them would install cleanly and cover less, which on a deserialization boundary is
the worst available outcome. So `thaw/expected-nippy-version` states the release the wrap
was written against, the resolved dependency is read off its own Maven descriptor, and a
mismatch refuses to load. The cost is one line per upgrade; what it provides is that the three
attachment points are re-read by a person each time the dependency moves.

One alternative to avoid is to allowlist the classes a *value* may be — nippy's own
curated set, which admits `java.time.LocalDate` and the throwables. It reads as
generous and is the wrong shape twice over: it is an allowlist of what is safe to
*deserialize* rather than of what this engine *writes*, so it grows whenever the library's
does; and it blesses leaves whose only durable form is Java serialization, which makes
every later read of that store open an `ObjectInputStream` to answer a query. The front
entry point refuses such a leaf instead — `check-encodable` probes a class through this same
thaw — so what a store can contain and what its readers accept are one decision rather
than two that agree today.

### An EDN manifest is read under a bound, and a torn one is not a rewrite

`meta.edn`, `format.edn`, `layout.edn`, `records.edn`, `report.edn`, `index.edn`, a
belief image's `manifest.edn` and a machine's `catalog.edn` are read through one bounded
reader (`dfiles/read-edn-manifest`, `manifest-bytes`), and past
the bound is a refusal naming the file. The bound is on the **read** rather than on the
file's stated length, because `File.length` answers 0 for a FIFO and a symlink to one is
a `slurp` that never ends.

The reason a manifest needs a bound at all, where a data stream does not, is *when* it is
read: it is the **first** thing read about a directory, before anything about that
directory has been established. Discovery probes every entry of the KB search path this
way, so a file that merely has the right name decides how much goes into the heap. A
data stream is read after its manifest has said what it is.

The store sentinel gets the other half of the same argument. A `format.edn` cut mid-write
is refused (`:unreadable-store`) rather than rewritten with today's version — the absent
sentinel's treatment — because a directory whose sentinel was being written is a directory
whose *records* were being written at the same moment, and adopting whatever is beside it
as today's layout is the one reading that is certainly wrong. An index's `layout.edn`
reads the same damage the opposite way, as `:stale`: it answers "can I prove these entries
are keyed the way this build keys them", a torn sentinel proves nothing, and the answer to
an unprovable sentinel is a rebuild from the records. An index is a cache and records are
not, and that difference is the whole of why one refuses and the other rebuilds.

### A bulk load installs by compare-and-set, not by overwrite

A bulk index load accumulates on a transient taken off the in-memory backend's state map
and installs it in one step at the end ([storage.md](storage.md), the bulk-write path).
The step could be a `reset!`, and one reading of the single-writer contract says it may
be: one thread mutates a KB, so nothing else can have touched the atom.

That reading is one step short. The atom is held per **space**, and every index store
over that space shares it — so what the single-writer contract rules out is a second
*thread*, not a second *batch*. A bulk load stacked inside another over the same space
installs its own map on the way out, and the enclosing batch, whose accumulator was
snapshotted before the inner one began, then writes straight over it. Nothing throws and
nothing logs; the inner load's entries are simply not in the index, and the first symptom
is a query that answers empty a long way downstream.

So the install compares against the value the batch snapshotted and refuses
(`:stacked-batch`) when it has moved. The alternative — merging the two maps — is worse
than the refusal, because the merge has no way to tell an entry the batch added from one
it inherited, so it would silently pick a winner per key on a KB that had already left
the contract. And the check costs one compare-and-set per batch, not per record, which is
why an argument that it can never fire is not a reason to leave it out.

The accumulator is closed as it installs, for the same reason one step out. It lives in a
dynamic binding, and a binding is conveyed — to a future, to a lazy seq realized after the
load — so a body that leaks one would otherwise reach a `persistent!`-ed transient and
throw from wherever it happened to be realized. Cleared, `txn-for` answers nil and the
write takes the atom, which is where a write outside the batch belongs.

## Canonicalization

Defends [canonicalization.md](canonicalization.md).

### A late mark rewrites the stored rows, not an alias table

A `(symmetric P)` or commuting mark arriving after `P`'s facts re-spells and folds the stored
rows. An alias recording that two records mean one proposition would have to be rebuilt on
every `recover`, from records that still spell the fact two ways. Matching, retraction, the
TMS and every handle entry point would then consult it on every read.

### A shape check walks the sentence directly, not through `tree-seq`

A check for a form a sentence almost never holds (a `do/` imperative, an `ist`, a quantifier,
a variable) walks the sentence with `sentex/some-symbol?`, `some-form` or `forms-where`, which
stop at the first hit and allocate nothing on a miss. A `tree-seq` builds a lazy seq of every
node before the predicate sees one. The walks were timed per call against the `tree-seq` form
each replaced, and gave the same answers over 90 predicate and shape pairs. The imperative
check went 3,933 → 153 ns per rule assert, the quantity shape check 1,398 → 163 ns,
`form-variables` 2,708 → 196 ns, and `ground?` 583 → 46 ns. With `check-naf-closed` counting occurrences only for a rule that
consumes bindings, a one-antecedent rule's checks went 5,731 → 731 ns and a six-antecedent
rule's 25,897 → 1,066 ns. No perf case holds these figures.

## Indexing and retrieval

Defends [indexing.md](indexing.md).

### Handles get a key separate from tokens

The trie is ragged: arity varies and one sentex's path can be a proper prefix of
another's, so a node is leaf and interior at the same time. If a handle shared the
child-set token with the trie's other tokens, it would be indistinguishable from an
ordinary token — a handle is an integer, and so is a stored numeric argument like
`1970` — so `lookup [bornIn Tom]` over a stored `(bornIn Tom 1970)` would return
`1970` as a phantom handle, and `get-sentex 1970` names a real, unrelated sentex.
Neither rejecting a non-leaf terminus nor discriminating by type fixes this: the node
genuinely is a leaf, and a handle and a token are both integers with no marker to
tell them apart at read time. The fix is structural rather than a check: handles
live under their own key, `[:trie :handles prefix]`, and tokens under
`[:trie :children prefix]`, so `lookup` reading only the leaf key at its terminus
never returns a token as a handle, and `p/children` reading only the child set is
correct at such a node with no phantom branch reaching the planner's distinct-value
count (`plan/prefix-summary`).

### Child count is its own read

`family-child-count` (`reads/stored-count-children`) answers a node's width off a
cardinality directly — the set's
own count in the KV family, an edge-array span or a map's size in the columnar trie
— rather than by materializing the child set and counting it. The query planner's
cost model asks this once per literal per plan, so the cost of answering it is paid
on every plan the engine builds. Building the children to answer it would make
planning one fixed conjunction scale with the size of the KB rather than staying
flat: measured, over a 32x larger corpus, building the children to answer this reads
32x the facts and costs 30x the planning time, on a conjunction that never changed.
`lein perf`'s `plan-scaling` check holds the cost flat instead, which is what a
direct cardinality read buys.

### Rule defeasibility is not indexed

Nothing indexes `:defeasible`, and nothing should. Defaults fire from the same
agenda as strict rules — found by predicate like any other candidate, and fired at
the strength their own record reports — so nothing ever needs to enumerate the
defeasible ones as a group. An index that could enumerate them is an index that has
to be kept in step with a field the record already carries: every assert or retract
touching `:defeasible` would have to maintain a second copy of a fact the sentex
record already answers, for a query nothing in the engine actually asks.

### The exception index stays coarse

The exception re-check index answers "which rules might need re-checking", at two
coarse granularities. The trigger is coarse in what it is *addressed by*:
a fact on a predicate arriving or leaving re-checks every rule whose exception mentions
that predicate, a `genl` edge every rule whose exception is keyed at or above the edge's
supertype (`special/recheck-genl-edge`, over `tax/genls-global` of it), and a `genlCx` edge
every excepted rule with a firing placed in the ancestor set the edge widened
(`special/recheck-genlCx-edge`) — never which cached closure entry a particular exception
query actually read. Exception-bearing rules are few, so a coarse address is cheaper than a
fine-grained one — and it cannot be subtly wrong the way a closure-tracking scheme could,
since it re-checks everything the change could possibly affect rather than trusting a
derived subset. Where a channel's own narrowing is blind, as for a `recover`, the answer is
the blanket `special/recheck-every-exception`, which is the same preference stated at its
limit: queue conservatively, never skip. The unit indexed is coarse
too: the rule, never the individual firing. A rule handle is already an antecedent
of every justification it licenses, so each conclusion it produced is reachable
through the consequence links that exist anyway. Indexing individual derivations
would buy nothing beyond what those links already answer, and it would grow the
store with entries for the exceptions that do not apply — against a rule index
whose scale is tens of entries, never millions.

### A variable functor rule is refused, not silently accepted

Where a variable functor sits decides whether the rule can be run, so the entry point splits
on it. In an **antecedent** — `(?p ?x ?y)` as a trigger — it names no predicate, and the
rule index is keyed by predicate (canonicalization numbers the functor to `?var0` like any
other variable), so no arriving fact can ever spell the key. Such a rule is **refused** at
`assert` with `:not-indexable`. Accepting it would leave it silently inert: reported as
asserted, never reachable by an antecedent lookup, so it would fire only when a concrete
antecedent beside it arrives — joining over whatever happened to be stored at that instant,
two arrival orders giving two answers. Refusing it surfaces the mistake where it is made.

In the **consequent** — `(implies (holds ?p ?x ?y) (?p ?x ?y))` — it is **allowed**. Range
restriction guarantees the functor is bound by an antecedent, so the rule fires forward with
the predicate ground, through its concrete antecedent's own index entry; and its consequent
is filed under one catch-all bucket (`protocols/var-consequent-key`) that
`resolution/concluding-rule-handles` unions into every backward answer, since a rule
concluding `(?p …)` could conclude any predicate once `?p` binds. So the half the engine can
key is kept and the half it cannot is refused, rather than refusing both. The workaround for
the refused half is the instantiated rule, one per predicate, or a generator that generates
them with the functor ground.

An **inert** rule (`set/inertRule`) is exempt from the antecedent refusal — it runs in
neither engine, so it promises nothing the index must answer for — and, concluding nothing,
its own variable consequent stays on the dead `?var0` key rather than the live catch-all,
so it never surfaces as a phantom concluder for every goal.

### A definitional clash is stored, not refused

A variable functor rule is refused because it is inert against **every** KB. A definitional
clash is not that case: the same sentence completes a clash in the orders where its partner
arrived first and in none of the others, so a refusal would be a claim about this KB at this
instant, and what is stored would follow the write order. Reading the classes of the
opposing sentex and of the grounds does not remove that: a pair every part of which is
`:monotonic` still depends on which member arrived last. So the entry point stores the
sentence, the settle places the nogood, and a clash of `:monotonic` members stands in
`conflicts` (decisions 8 and 15 of [reference.md](reference.md#decisions)).

The alternative was to record the refusal and re-offer it when the grounds went, the way
`chain.clj` re-offers a firing an exception blocked. It does not carry over. That ledger is
re-askable because a firing is a rule and bindings — re-evaluate the condition and the
conclusion is placed again — where an asserted sentence has no rule to re-fire, so the record
would have to hold the sentence itself, outside the records a `recover` replays. A KB that
re-offered live and not after a recover would disagree with itself over one store. Storing
the sentence puts it where `recover` already finds it, and the settle's own weighing is what
then decides it.

### The mints are an index family over the justifications

A mint is a fact about a stored justification: its informant is an argument declaration.
Three other homes were considered for the set of mints the settle's withdrawal reads
([indexing.md](indexing.md#10-the-mint-family)).

- **An atom on the `Reasoning` value**, refilled by `recover` from its justification walk
  and carried by the reasoning image.  It would index stored content outside the index
  store and be rebuilt at every recover; no belief-independent index is held that way.
- **A sentence stored beside the justification**, such as a `minted` meta-sentex.  It
  states one fact twice, once as the justification's informant and once as the sentence,
  and the two can disagree.
- **A scan of the context roots filtered by mint justification**, which needs no family.
  It reads every record stated in a context to find the mints there: 1.5 ms at 100 and 15
  ms at 1,600 authored memberships per context for 100 mints, against 0.02 ms for an atom
  read.  `lein perf`'s `mints-under-context-edge` reads it at 2.80x for 16x the
  memberships, against a 2x bound.

The family lives in the `IndexStore` rather than as an index over the `RecordStore`'s
justifications.  Every shipped index store keeps its count tries in one `KvIndexStore`, and
the overlay, the snapshot, a dump's index section and `reindex` carry its families
already; the record stores hold records by handle and keep no trie.  The cost is that the
index store's families are no longer all derived from the sentexes: `reindex` walks the
justifications too, and a records-only import, which stores none, leaves the family's
entries out of a replayed dump index.

### The mints-by-context read: a context-first leaf

The withdrawal a `genlCx` edge triggers reads the mints stated in the contexts under the
edge's `sub`.  The `:mint` trie ends in the context, so through it alone that read probes
each mint term's node for the contexts below `sub`: O(mint terms × min(contexts, |below|)),
growing with mints the edge never reaches.  Measured with one mint under `sub`, the read
alone cost 0.78 ms beside 1,000 mints in other contexts and 24.7 ms beside 16,000, against
0.008 and 0.002 ms through a context-first leaf; `lein perf`'s
`context-edge-beside-distant-mints` reads the whole edge at 8.30x for 16x the distant
mints through `:mint` alone, and at 0.58x through the leaf.  So the family keeps a second
count trie, `:mint-in`, whose node is `[]` and whose leaves are keyed by the context: one
more posting per mint, and the read is O(|below| + members).  Its node count also answers
whether any mint is stored.

### A set membership is a probe, not a fetch

`KvBackend` has a `kv-member?` op beside `kv-members`, and each backend answers it with the
probe its representation holds: a hash lookup, a binary search, a bitmap test.  On a
flat-map backend, fetching the set and testing the result reads the same, because the
backend hands the stored set back by reference.  A dense backend holds the set as an
`IntPostings`, so a fetch builds a Clojure set from it.  `reads/watched-rule?` runs once
per candidate rule per new datum, so a fetch there makes forward chaining a product of two
KB-sized quantities.  1e5 membership calls against a set of 1,000 rules cost 15,926 ms
built-then-tested against 87 ms on the flat map.  `lein perf --only
watched-rule-membership` is the perf check, and `kv_membership_test` checks that every
adapter's probe agrees with its own `kv-members`.


## Taxonomy and disjointness

Defends [taxonomy.md](taxonomy.md).

### An inert rule records transitivity, not a forward rule

A KB that computes transitivity in code rather than from a rule is a KB whose most
important rule is written nowhere. Asserting the transitivity rule bare would not be
documentation: it would be a forward rule materializing what the closure already
answers, one derived sentex per pair the closure already covers (see
[taxonomy.md](taxonomy.md) for the closure). The inert rule (`set/inertRule`) is the
spelling that writes a rule down without running it, so a claim can sit on the record with
no second engine computing it beside the closure.

Which leaves each account free to take the cheaper spelling. `core.txt` ships no inert
rule: `genl`'s transitivity and the decontextualized-predicate lift are both carried by the
`comment` on their predicate. Prose describing a closure is a smaller thing to keep true
than a rule sentence nothing runs, and the argument above only says the account must be
somewhere a reader finds it, never that it must be a rule. The lift cannot be written as a
rule at all, because its consequent would be an `(ist CxUniverse …)`, which a rule is
refused ([contexts.md](contexts.md#ist-find-or-create-in-a-context)).

### The closure is answered on demand, not materialized

Defends [taxonomy.md](taxonomy.md#the-closure-is-not-materialized--it-is-answered-on-demand).
A materialized closure is Θ(V²) for a deep hierarchy: a 10k-node `genl` chain holds ~50M
pairs. Building it incrementally makes a bulk load quadratic however each insert extends
it, since the representation is the cost. Loading a 4k-edge chain that way took ~13 s and
grew ~4× per doubling.

### A deferred insert lifts its own source rather than going loose

Defends [taxonomy.md](taxonomy.md#what-a-batch-does-to-the-depth-potential). A deferred
batch could mark the relation `:loose?` at its first edge and repair once at the settle.
A loose relation's `reachable?` walks the source's whole ancestor set where the potential
answers in O(1), measured at about 1,300× on an 8k-deep chain, and `wff` runs one per
taxonomy edge asserted. Marking the relation loose would move the quadratic rather than
remove it: child-first arrival would stop paying a descendant walk per edge, and
parent-first arrival, the order hierarchies are written in, would start paying an
unpruned walk per edge. `local-lift` keeps both orders linear, since a parent-first edge
never breaks an edge above its fresh source (`lein perf`'s
`genl-chain-child-first-in-one-batch`).

### The belief reconcile reads forward from the moved handles

Defends [taxonomy.md](taxonomy.md#the-belief-reconcile-is-scoped-to-the-moved-region).
Read backward off the relation, both halves of the reconcile are O(vocabulary): asking
whether anything moved walks every supporter, and answering which edges are active
evaluates belief for every edge. No test sees either, because both answer correctly and
slowly: ~180 ms per flip in a 64k-edge relation and ~8 ms to decide the relation was
untouched, against ~10 µs per flip read forward at any size. Across an 8× taxonomy
`taxonomy-belief-flip` measured the backward reading growing 6.9× and the forward one
0.6×. Over the flat caches the backward reading measured ~95 ms per flip over 32k
declarations and ~5 ms to decide nothing moved, against ~5 µs and ~1 µs forward; across
an 8× KB `flat-cache-belief-flip` measured 7.0× against 1.2×.

The reconcile also holds to its own contract, that `moved` is the handles whose belief
flipped, rather than to the width of the region its caller passes. `jtms/touched` passes a
superset wide enough that no engine path leaves a stale edge without `:dirty`: a
retraction's region names the edge's other supporters, over forty intervening settles as
well as none. Relying on that width would rest correctness on a property nothing states
and nothing tests, and a stale edge answers wrongly with no error. So a writer that
touches a shared edge names it in `:dirty`.

### Recording a disjoint clique beats asserting it

`(disjoint_metatype Metatype)` records that a metatype's members are pairwise disjoint
rather than asserting the pairs as `(disjoint …)` sentexes (see
[taxonomy.md](taxonomy.md)).

Asserting the clique instead would mean n(n-1)/2 stored premises for n members, and
premises rather than justifications is a teardown no retraction can reach. Recording
makes teardown exact: dropping the metatype releases every pair at once, and dropping
one `(M T)` releases exactly that member's pairs while the remaining members stay
separated.

### The answer is not found by testing every type

A goal with an open argument — `(disjoint a ?t)` — asks which types are separated
from `a`, not whether one candidate is. Testing every type in the KB would answer it,
but the cost is then a function of the vocabulary rather than of the goal: on an
imported ontology the vocabulary is six figures ([kbs.md](kbs.md)) where a term's own
declarations are three or four. The answer is read off `a`'s own declarations instead,
sized by what `a` actually declares rather than by everything the KB knows (see
[taxonomy.md](taxonomy.md) for `tax/separating-partners`).

### A separation's denial climbs only monotonic edges

With `(genl pa pb)`, `(disjoint pc pb)` and `(pc Xy)`, the obvious prover reads `(not (pa
Xy))` off `tax/disjoint?`: `pa` is below `pb`, `pb` is separated from `pc`, and `Xy` is a
`pc`. The read is modus tollens over the `genl` edge, and it is sound only when the edge is.

Do not read the denial through a `:default` edge. "A `pa` is typically a `pb`" leaves room
for an atypical `pa` outside `pb`, and `Xy` is exactly the term that would be one. A
default applies forward and does not contrapose. The same holds on the other side: the
membership `(pc Xy)` reaching its separated supertype through a `:default` edge is a
default that this term can defeat. The suite holds the witness. `core.txt` states `(genl
tangible uninterrupted)` at `:default` and partitions `temporal` into `uninterrupted` and
`intermittent`. A naive prover reads `made` separated from `intermittent`, and denies
`made` and `natural` of a monotonic `intermittent` watch that the default edge never
reached (`ontology_test/the-watch-of-theseus-is-intermittent`).

So `res/separation-denials` asks every edge on both sides to hold at `:monotonic`, read as
the widest-bottleneck floor, and a disjoint metatype's membership to hold at `:monotonic`
too. The separation itself answers at either strength while the reader believes it: a `:default` `(disjoint pc pb)` denies `(pb Xy)` from `(pc Xy)` by applying the
default forward, and no contrapositive of it is read. Capping the denial at `:default` and reading the believed inherited membership on the
denying side would answer more, and it would need a second strength on a read the cover
family names members off. The engine takes the smaller rule ([taxonomy.md](taxonomy.md),
*A separation answers a denial*).

The checks read the same rule. `membership/cover-deniers` is the one cover-denier
function: `membership/term-nogoods` reads it over the unscoped taxonomy, and
`checks/cover-problem` reads it at the asserting context under the same monotonic
soundness rule as `res/separation-denials`. A denial of a part through a separation names
the denying membership as a member, so a cover it refutes names an opposing handle, the
write is stored, and the settle places it. `provers/DisjointnessNegationProver` reads
`res/separation-denials` for `(not (T x))` at a query.

### An implied `genl` edge still seeds its subtree

Defends [taxonomy.md](taxonomy.md#what-a-batch-of-edges-costs-the-passes-that-read-it). A
`(genl sub super)` edge whose `super` the closure already reaches from `sub`, in a context
that sees the edge, adds no match, and skipping its seeds looks free. It is not: a firing
names the widest-bottleneck route as its witness, and re-chaining the subtree replaces the
witness with one through the new edge. Skipping would keep the old route's witness in one
arrival order and the new edge's in the other, so the stored justifications, and the class
a firing floors at when the new edge is the stronger route, would depend on arrival order.

### A NAT is reified before the index rather than indexed structurally

Defends [nat.md](nat.md#the-strategy-reify-before-the-index). A function term could be
supported by indexing nested compounds: the trie key and `sentex/index-terms` would change
so that `(color (FruitFn AppleTree) Red)` is found by its nested `FruitFn` occurrence.
That change reaches the trie key, the term index and every retrieval that reads them.
Reification replaces a reifiable application with an atomic constant on the write path,
so the index holds symbols only and none of those readers changes.

### A reified constant is named by its content, in base62

Defends [nat.md](nat.md#write-path). A process-local gensym gives one expression a second
name in every process that mints it, and after every orphan sweep that collected it. Two
dumps of one NAT would then hold two maps that the collision repair has to reconcile,
and a re-mint would not resolve to the constant a fact stated before the sweep named. A
name hashed from the expression is the same in every process and after every rebuild.

base64url spells the 96 bits in 16 digits against base62's 17, and its two extra
characters, `-` and `_`, are the two the argument naming convention
(`naming/argument-problem`) forbids. A `-` would also read as a `sense` separator. base62 keeps a `nat/` name inside
the camelCase rule, so a reified constant needs no exemption in the argument check.

### The mint's natFormula fact does not chain

Defends [nat.md](nat.md#write-path). `mint-nat!` asserts `(natFormula K E)` with chaining
off unless a `resultArg` of `E`'s function is declared, whatever the enclosing assert
asked. The map is what the dedup probe reads, and no rule fires on it except the
`resultArg` entailment. A mint is a step inside another assert, and a bulk load that turns
chaining off turns it off for the whole load. On an OpenCyc load, chaining the map and the
result types unconditionally ran 46,346 chain fixpoints, and most of their conclusions were
dropped for having no placement context.

### A placeholder is retired by rewriteOf, not equals

Defends [nat.md](nat.md#the-corresponding-predicate). When a `:monotonic` corresponding
fact names the value `V` of an application already minted as `K`, the engine derives
`(rewriteOf V K)`. The two sides are not interchangeable: `V` is a name somebody wrote and
`K` stands in for not knowing it. A `rewriteOf` deprecates `K` whatever `V` is. An
`equals` states no preference, so the class would elect by the constant-first rule
([equality.md](equality.md#choosing-the-representative)). That rule elects a `V` that is a
constant over `K`. A `V` that is another reified constant ties with `K`, the term that
sorts first wins, and that can be `K`. Every use of `V` would then migrate onto the
opaque constant.

### A `:default` value copies the placeholder's uses instead of merging

Defends [nat.md](nat.md#the-corresponding-predicate). A `:default` corresponding fact
gives each sentex and rule naming `K` a derived copy with `V` in `K`'s place, and stores
no `(rewriteOf V K)`. `rewriteOf` stays in the forced-monotonic set
([nmtms.md](nmtms.md#the-forced-monotonic-set)). Only a `:monotonic` value derives a
`rewriteOf`. The correspondence's `functionalInArg` mark derives no `equals` either: `K`
and a `:default` `V` are no collision
([equality.md](equality.md#functional-infers-equality-instead-of-throwing)), so one
mechanism carries the value.

A merge resting on a `:default` fact would be defeasible, and a merge supersedes `K`'s
spellings. A defeat of the fact would then withdraw the merge and bring `K`'s superseded
sentexes back IN: the defeat of one fact would add belief. A copy supersedes nothing, so
`K`'s own sentexes stay believed whatever the fact's label, and a defeat of the fact takes
only the copies OUT. A write in a context that reads only a `:default` value mints `K` for
the same reason: a stored sentence spelled `V` keeps that spelling after the fact loses,
with nothing left to say why it names `V`. The cost is one copy per use and per rule
naming `K` while the value is visible, and one extra lookup per goal naming the
application or `K` in a context reading the value.

### The collision merge reads the merged class, not the whole map

Defends [nat.md](nat.md#rename-and-remove--keeping-the-11-invariant). After an equality,
`nat/collision-merges` reads the collisions naming the merged class
(`formula-rows`), one term-index intersection per class member. Re-reading the whole
`natFormula` map on every equality makes a load that asserts equalities quadratic in the
NATs it has minted. The cost of the narrow read is a collision no merge caused, such as
one an import restored: the next unrelated equality does not repair it, and
`colliding-constant-groups` is the read that finds it.

### A functional merge rests on every declaration of the convicting mark

Defends [equality.md](equality.md#functional-infers-equality-instead-of-throwing). The
equality a functional clash derives takes one justification per declaring sentex of the
mark that convicted the pair, `via`, unfiltered by what the deriving context sees. A
predicate declared functional in two contexts holds two declaring sentexes. A
justification off one of them puts an assertion-ordered handle into the antecedents, so
retracting that declaration withdraws the merge while the other still stands. A filter to
the visible declarations makes the surviving merge depend on which declaration was
retracted first. A justification naming every marked predicate above the functor lets a
mark that never covered the pair hold the merge up: under `(functional guardianOf)`, with
only one of the two spellings a `guardianOf`, the merge survives retracting the one
declaration that reached both. Each justification also names the `genl` edges of both
members' descents, since a merge naming one side's descent stands after the other
filler's edge is retracted and that filler is no longer a tuple of the marked predicate.
`equality_test/a-merge-rests-on-every-functional-declaration-not-on-one-of-them` retracts
the first declaration of one predicate and the second of another, so no single choice
passes both.

### `different` is not chain-merged or clique-merged

Defends [equality.md](equality.md#the-unique-name-assumption-survives). `lessThan` merges
chains because it is transitive: `a<b` and `b<c` give `a<b<c`. `different` is not
transitive, since `A≠B` and `B≠C` say nothing about `A` and `C`, so a chain merge states a
claim nobody made. A clique merge, every pair present, is sound but needs a clique search
at each canonicalization. `different` is never stored, so canonical form, which makes
identical knowledge store once, has nothing to act on.

### There is no assertible `differentFrom`

Defends [equality.md](equality.md#the-unique-name-assumption-survives). OWL's
`differentFrom` is a positive commitment that two names are distinct, which makes a later
`sameAs` between them a contradiction. The unique-name assumption gives the same answer
for every pair no equality names, and `different` reads it from the closure. An assert of
`different` is refused (`wff/different-problems`).

### A supersession is not a forced OUT

Defends [equality.md](equality.md#what-a-merge-does). A superseded spelling is held in
`jtms`'s `:superseded` map, which subtracts reported belief (`in?`, `in-datums`) and
leaves the label alone. The twin is justified by `[the original, the equality]`, so a
forced OUT of the original inside the fixpoint invalidates the twin, and the KB believes
neither spelling. `exceptWhen` refuses the stored-but-not-believed state for its own
conclusions because the engine can recompute them. A superseded spelling is a caller's
premise, so the KB keeps it stored, and retracting the equality gives it back.

### A deferred-settle batch is not a transaction

Defends [api.md](api.md#batched-assertion).  A throw part-way through
`with-deferred-settle` or `assert-many` leaves what was already stored in place with
belief unsettled, rather than rolling it back.  An order-insensitive loader
(`seed/load-sentences`) asserts what it can, retries what a later sentence would have
admitted, and needs the sentences that did land to stay landed.  Rolling a bulk load back
would also cost an audit entry per premise mark, on the path that exists to be fast.  The
KB is consistent with the settle unrun, and re-running or settling by hand recovers it.

## Contexts and placement

Defends [contexts.md](contexts.md).

### A goal every literal of which is computed names no context

A variable context is the **joint** reading: the answer must hold from some one reader's
`genlCx` ancestor set, and that reader is unified into the variable. Reading the union instead is
unsound for the reason [the QCN prover fans](#a-variable-context-goal-fans-over-readers-rather-than-reading-one-unioned-network)
rather than unioning — a conjunctive read would join a fact in `CxA` to a fact in `CxB`
when no context sees both, which is an answer no reader of the KB has.

One shape is exempt, and it is exempt because the joint reading has nothing to say about
it. A goal whose every literal is *computed* rather than matched — `different`, `evaluate`,
`unknown` and the rest of `sentex/deferred-predicates` — rests on no stored fact, so there
is no witness to pick and no reader that
could be the one that answers. Fanning it over the readers would be existential over them,
and a fanned `(unknown X)` is then satisfied by the most ignorant reader in the KB: the
one context that happens to know nothing about `X` answers for all of them, which turns a
negation-as-failure question into a search for somebody who has not heard the news. Such a
goal is read whole-KB. A *mixed* goal needs no exception and gets none: its matched
literals decide which readers can answer, and the computed ones are evaluated at those.

### A firing placed over a lower route is not retired

Defends [inherit.md](inherit.md), "Placement follows the reasons".

A forward firing over a preserved claim that fires while only a specific route reaches is
placed in that route's context. When a general route arrives, the re-join places the same
sentence higher, and the lower firing stays stored. So the two arrival orders store
different sets: `sentexes-in-context` of the specific context and the handle count differ,
and `lein bench-witness` counts the lower firings that differ from a higher one only in
their route — 0 in the starter and the test world, one per chain in its short-first
corpora, one in `lattice-short-first`.

Retiring the lower firing at the settle that places the higher one would make the two
orders store one set, and only for as long as no scoped defeat or `except` touches the
general route. A clash in the specific context that denies an edge of the general route
withdraws the higher firing there, and the settle re-derives the conclusion over the
specific route for that context ([nmtms.md](nmtms.md#where-the-layer-stops)) — which stores
the lower firing in the long-first order too, and keeps it after the clash is gone. The
store is a function of history on that path whatever this one does, so retiring here buys a
sweep, a hazard (the lower firing may carry a justification the higher one does not) and
no invariant.

Retraction needs no retirement either. Retracting the general route withdraws the higher
firing and the re-join places the conclusion over the specific route; retracting the
specific route withdraws the lower firing. Either order then stores and answers what a KB
built with only the remaining route does
(`inherit_forward_test/retracting-either-route-leaves-what-a-kb-built-without-it-holds`).

Routes stated in sibling contexts are a different shape: neither firing is below the
other, and every order stores both
([below](#routes-in-sibling-contexts-each-carry-a-firing)).

A justification that records the reachability as a question answered per reader would
make both stores a function of current state; the next entry is why it does not.

### A justification names a path, and a withdrawn path is re-derived

Defends [nmtms.md](nmtms.md), "Where the layer stops".

A forward firing names one path per reachability it rests on — one firing per route that
no other route covers ([below](#routes-in-sibling-contexts-each-carry-a-firing)) — and a
placed `defeat` or an `except` of an edge on it hides the firing from readers that still
reach over a second route, unless the read walk finds that route. The alternative a reader reaches for is to make the antecedent the **question** —
`[rel sub super]`, answered per reader against its scoped closure — so no path is named
and no reader can lose one. Do not. What it costs, measured on the starter and the test
world (4,799 justifications, 2,615 of them naming a witness):

| | a handle antecedent | a question antecedent |
|---|---|---|
| validity test | 44 ns, a set lookup | 1,058 ns, a scoped reach (24×) |
| defeat class | a map read | 25 µs, a widest-bottleneck walk |
| antecedents | 14,505 handles | 12% fewer, plus a question table and an edge → question index kept on every edge write |
| the read walk (`jtms/region-in`) | one fixpoint | a question's validity depends on which edges the same fixpoint forces OUT, so it becomes an interleaved one |
| durable frame | unchanged | a new antecedent kind: a format change, a fuzz run, a belief-image re-key |

Every reader of a justification's antecedents changes with it — `valid?`, `conferred-class`,
the region walks, the dedup keys and fingerprint, the codec, recovery, the equality
rewrite, `why`, koinii's adjudication and the browser — and every KB that fires over the
taxonomy pays the per-test cost, to fix a case that exists only where a scoped defeat or an
`except` does. The read walk's second-route question (`exc/rerouted`) keeps a justification
a set of handles, is skipped in a KB that holds neither, and costs one backward claim
search per justification resting on a hidden handle at the reader.

### A write's report reads the KB before it off a record of what it moved

Defends [nmtms.md](nmtms.md#the-published-set).

A placed `defeat` moves belief with no relabel, so the belief before a write has to come
from somewhere. Two alternatives are rejected.

Deriving it after the write from the defeat moves alone takes every other input from the
network as it stands. A write that also lowers a member's class, removes a `genlCx` edge
under a standing defeat or moves an exemption then reads a before-state that was never
held: the 400-world sweep of `feed_test` reports a believed `contradicts` as added, and
misses a target a re-placed nogood stopped hiding.

A reading at the entry point, over the handles a write's sentences can move, is exact only
where the sentences classify the write. A write it cannot classify (a forward-rule trigger,
an interpreted functor, a deferred batch) falls back to reading every standing defeat's
reach, one read walk per consequence of each standing defeat.

The record keeps only what the write moves, so its size and the report's walk grow with the
write and not with the standing defeats.

### A later route replaces the firing's route rather than joining it

Defends [nmtms.md](nmtms.md), "Where the layer stops".

A route the witness rule names, arriving after a firing over a longer one, re-joins the
firing, and the justification it adds replaces the older one. Two alternatives keep the
justification set a function of content and are both rejected.

Recording **every** route makes the set order-free by construction, and costs one
justification per path through a hierarchy where paths multiply; the one named route,
re-derived through the survivors when it goes, is the design the entry above defends.
Keeping **whatever arrives** reads no supports, and leaves `why` and
`supporting-justifications` answering differently for one KB loaded in two orders: without
the replacement, `core.txt` in authored order holds 2,084 justifications against 2,015 for its
own text export reloaded, and the starter 4,550 against 4,481, the 69 extra a second route
each. The replacement reads a conclusion's supports only when a justification lands on a
sentex already stored (1,506 times on the authored `core.txt` load, 3,386 on the starter),
and drops 69 justifications on either.

### Routes in sibling contexts each carry a firing

Defends [inherit.md](inherit.md), "Placement follows the reasons", and
[contexts.md](contexts.md#the-consumers-and-what-each-of-them-may-reach).

The witness searches return every route no other route covers, and the join makes one
firing per route. A route covers another when each of its asserting contexts is seen from
one of the other's (`taxonomy/floor-covers?`), so a route through general contexts
covers a route through contexts below them and is the only one returned, and two routes
through sibling contexts are both returned.

A single witness chosen by content cannot serve two siblings. Each sibling reads the
conclusion only where its own route places it, and neither placement is above the other,
so any choice leaves one sibling without it. Arrival order then decides what that sibling
reads: a firing placed while only its route existed stays stored, and a firing made after
both routes exist names the chosen one. With the claim stated in CxA, a two-edge route in
CxA and a one-edge route in CxB, a single witness takes the shorter CxB route and places
the conclusion in CxD, and CxA reads it in 6 of the 24 arrival orders.

The covering test is sufficient rather than exact. A lattice can make every reader of one
route's contexts a reader of another's without either set of contexts being seen from the
other — a route split across the siblings CxSA and CxSB, whose only common descendant CxSD
also sees the CxX that states a second route whole — and the test then keeps both routes.
The extra firing is placed in CxSD below the CxX one and every reader of it also reads the
other, so it changes what is stored and not what is believed, and it is stored in every
arrival order alike. Measured with `lein bench-witness`, whose "same firing over another
route" count reads exactly this surplus: 0 of 4,154 sentexes on the starter and 0 of 4,668
on the test world, and 12 of 162 — one per chain — on `generated-siblings`, the corpus
built to this shape.

The exact test is cheaper than a reader enumeration. Every reader of a route's contexts is
below one of their *maximal* common descendants (`taxonomy/maximal-common-descendant-contexts`),
so the other route covers it exactly when each of those maxima sees every context the
other route asserts in. The floor comparison already answers exactly for a route asserted
in one context, since that context is its only maximum, so the maxima would be read only
for a route spanning two or more contexts neither of which sees the other, and only where
the floor comparison says no. Tried on the corpora above, it drops the 12 surplus firings
and their 12 justifications on `generated-siblings` and changes nothing on the starter or
the test world. It is not in the engine: on the shipped corpora there is nothing for it to
drop, and a route dropped by mistake would be an order-dependent belief, which is a worse
failure than a surplus row. The number of routes returned is bounded by the
number of distinct floors — the most specific asserting contexts of a route — that no
other floor covers, and where every edge is stated in contexts one reader sees it is one:
`lein perf`'s `witness-route-search` holds the single-context case linear in the number
of routes.

### Post-hoc placement is the default because it is bounded

`CxInference` and a variable context are answered either by fanning over the readers and
asking each the ordinary scoped question, or by asking once unscoped and placing each
answer by what it rested on. The two owe the same answers, so the choice is pure cost — and
the wrong move is to predict it: read the lattice, guess which will win, dispatch.

That does not work, and the measurement is what says so: which strategy wins is a fact
about the **data**, not about the lattice. A predictor fitted to lattice shape (reader
count, average ancestor set depth) called it right five times in fourteen. Post-hoc's edge is on
small joins, and it loses on large ones two different ways — a wide flat lattice discards
most of what the join builds, while a deep one discards nothing and still loses, because a
quadratic join costs less partitioned across readers than done whole. Only the first is
visible as waste, which is why the meter counts rows *built* rather than rows discarded:
size is the signal both failures share.

So post-hoc runs by default and is **measured out** rather than predicted out. It prunes a
partial solution whose ingredients already have no common descendant — a later literal only
adds contexts, so a dead row stays dead — and it abandons past a row budget sized off the
lattice, mid-stage rather than between literals, because the cost is in the rows. The fan
then answers whatever was abandoned. A strategy that wins 1.5× to 17× in
its regime and costs at most about 1.5× outside it, the extra being the bounded probe; on
a store where every join outgrows the budget it simply *is* the fan, reached after that
probe. The
budget is sized off the lattice rather than off the readers for the same reason the bail
exists: enumerating the readers costs O(the goal's match set), which would put that scan on
the one path that never needs it.

The first literal of a join is not metered. Its rows are the answer set's floor and
multiply nothing, so a budget on them abandons a single-literal read, the one shape on
which post-hoc always does less work than the fan.

### The visibility seeds are read off the rule index

Defends [contexts.md](contexts.md#the-consumers-and-what-each-of-them-may-reach).

A `genlCx` edge owes a re-join of the rules it shows facts to. Walking the ancestor set
and keeping the facts a rule could match costs a record fetch per sentex in the ancestor
set, so wiring N contexts under a CxUniverse holding K facts is O(N·K) against O(N+K), and
a chain D deep is O(D²), because each edge's ancestor set is the whole chain above.
Measured against the rule-index reads: 3.9× on the first shape, 5× and growing with depth
on the second, and 1.8× on the starter load.

The two conditions on where a rule is stated are the rest of the saving. Measured on the
starter load against the same load with no visibility seeding, seeding without the
conditions costs 4.7×, and with both conditions over `fresh` and `seen` 1.03–1.04×.
Wiring an empty context under a full one is the commonest edge, and without the
conditions it re-seeds the whole ontology above it and re-joins rules that have already
fired on every fact of it. A condition over `up` in place of `fresh` measured 2.5×,
because a context already under CxUniverse re-seeds its second parent's facts for the
rules stated in CxUniverse.

## Argument types

Defends [argtypes.md](argtypes.md).

### A value is typed by its kind, and the openness moves to the declared type

A type membership cannot be *asserted* of a value — there is no `(dog "Bob")` to store —
and the tempting conclusion is to exempt every non-symbol from the argument constraints,
since nothing could ever satisfy them. That reads a missing assertion as an unanswerable
question. It is answerable: a value's EDN kind is knowable from the value itself
(`checks/value-kind`), and those kinds sit in the `genl` lattice precisely so the
comparison can be made. A string is a `string`, a `string` is not a `dog`, and a
declaration that admits `(P "Bob")` constrains only the half of the position somebody
happened to spell with a name.

The openness does not disappear, it moves — to the **declared type**. A `t` the lattice
cannot place the kind against exempts, which is the imported-constraint case; a **symbol**
stays open-world, violating nothing until it holds a membership. That is what keeps the
check from turning an incomplete ontology into a wall of refusals: what is unknown is the
declaration's reach, not the value's kind.

A **compound** is the one leaf shape no *kind* answers for, and it is answered from the
other side. What `(QuantityFn 5 Meter)` denotes is its function's business, so no syntactic
answer would be the right one — `result` and `genlResult` are the declarations that say
it, and the checks read them from the asking context. A *reifiable* application never
reaches that arm: it is minted first, and its constant carries the same declarations
materialized as `(T K)`, which the symbol reading picks up. So one declaration gives one
verdict whichever kind of function wrote it, and the two paths differ only in where the
type is stored.

**Why a result declaration does not join the disjointness check.** `args-problem` and
`genls-problem` state a *demand* and convict on an absence, which is what a claim about a
function can answer. `disjoint-problems` is a different shape: it names an
`:opposing-handle` — the conflicting membership's own sentex — so `settle` can weigh the
two and defeat one. A structural application holds no membership sentex, so the only pair
available is *the fact and the function's declaration*, and letting one application's
assertion defeat that declaration would unbind every other application of the same
function. Naming no opposing handle instead would make it a hard entry point refusal, harsher
than the reifiable case it mirrors. So the demand-shaped checks read the result
declaration and the pair-shaped one does not.

### One vocabulary, not two

`string`, `number`, `integer`, `keyword`, `boolean`, `character` and `symbol` are the KB's
only names for the kinds a value can carry — one per leaf kind, and `arg` and
`quotedArg` both read the same seven, along with the four sign-refined integer types below
`integer` (`checks/value-kinds`). One alternative to avoid is a
parallel spelling per declaration, so that what an argument *denotes* and what is *written*
there never share a name.

It buys nothing and costs a trap. The use/mention distinction is already carried by which
predicate you write, so a second set of names restates it; and a declaration naming one of
them stores clean and convicts nothing, because `quotedArg` reads a type outside the
syntactic lattice open-world. A refusal would be a mistake a reader is told about. Silence
is one nothing reports.

**The sign refinements are the case that shows why the shared reader has to be shared all
the way down.** They were added denotation-only, on the reasoning that a sign is a fact
about a value and `quotedArg` asks about syntax. But they live *below* `integer` in the
lattice, so they are inside `quotedArg`'s domain and the open-world escape above does not
reach them: the mention check compared a value's bare kind upward against the declared
type and convicted every integer written in such a position. Half a vocabulary is worse
than two, because the half that is missing does not go quiet — it answers wrongly. A
value denotes itself, which is the whole reason the kinds are in the `genl` lattice, and
it is why both readings now go through one reader.

## Inference and chaining

Defends [inference.md](inference.md).

### A firing that restates an antecedent places nothing

A rule whose conclusion is one of the facts its own antecedents matched draws firings
that place nothing. `(implies (and (aspatial ?x) (atemporal ?x)) (nowhere_never ?x))`
matches a stored `(nowhere_never X)` at both antecedent positions, and a justification
holding its own conclusion among its antecedents never brings that conclusion IN and
confers no class above the fact's. `chain/derive-conclusion` drops the conclusion before
placement, and `chain/fire-rules-for` skips the join when the trigger binding alone fixes
the conclusion to the arriving datum.

The alternative is to store the justification and let the JTMS reject it. On the starter
and the test-world, with `(intersection nowhere_never aspatial atemporal)` and
`(intersection spatiotemporal spatial temporal)` asserted in `core.txt`, the load
(`tu/load-starter!` then `vaelii.world/load-into`) stores 5,261 justifications with the
drop. The same load stores 5,575 with `chain/restates-an-antecedent?` redefined to
`(constantly false)`, 292 of the 314 extra holding their own conclusion.
The sentexes and the belief are the same either way.
`starter_test/no-stored-justification-holds-its-own-conclusion-among-its-antecedents`
asserts the property.

### The literal cache's key is a canonical literal, not a goal key

The literal cache serves one answer to two spellings of one question, so its key is
blind to the caller's variable names and preserves repetition. `res/goal-key` collapses
every variable to `?`, which is sound for a loop guard that may over-prune and unsound
for a solution cache: `(P ?x ?x)` and `(P ?x ?y)` would share an entry, and the second
goal's answers include pairs the first excludes. `sentex/alpha-rename` builds an index
key in which each `_` is a fresh wildcard, but `unify` binds `_` and chases it, so
`(P _ _)` fails against `(P A B)` exactly as `(P ?x ?x)` does.
`literal-cache/canonicalize` renames to `?0 ?1 …` in first-occurrence order,
repetition-preserving, with a map back to the caller's names. `literal_cache_test`
asserts the convergence and the repetition.

### The literal cache caches visible matches, not solutions

`res/matches-visible` answers are cached; `provers/solve-goal` answers are not.
`solve-goal` is tier-dependent, because `ask-capped` drops provers above a cost tier. It
is scope-dependent too, because provers underneath it read the taxonomy closures and
resident networks through `observe/cached`. An answer cached there would have to carry
the tier and the scope that produced it. `matches-visible` carries neither and reads nothing
through `observe/cached`, so a held-values scope cannot hand it a reading the clock has
left. A per-query memo of retrieval would be redundant: a query performs no mutation, so
the change clock cannot move while one runs, and every repeat such a memo would catch the
cache already serves under an unmoved clock.

### A deferred literal with an unbound input throws, not joins empty

A deferred literal is computed from the bindings the other antecedents produced.
`sentex/canonicalize-rule` holds deferred literals after the generators in the canonical
antecedent order, and `chain/planned-join` holds them behind their binders, so a rule
whose deferred input no generator can bind is refused at assert (`:naf-not-closed`). A
literal that reaches the join unbound anyway throws `:unbound-deferred` naming the goal
and the unbound variables (`chain/solve-deferred`). Reporting it as an empty join would
present a comparison that was never run as one that failed, and a rule with an
unsatisfiable input would be indistinguishable from one whose input is false.
`deferred_forward_test` asserts both the assert-time refusal and the join's throw.

### A transitive closure seeds the partner triggers, not the links

A declared-transitive predicate's closure is answered, never stored, so a pair two hops
apart is no datum and no trigger. A rule joined to the closure reaches a pair only from
its other antecedent's trigger. When a link arrives, re-seeding the `pred` facts buys
nothing: their own trigger position joins the other antecedent at the term the link
already names. The seeds are the facts of the partner predicates, whose reach the new
link just grew. Without the re-seed, the three ingredients `(transitive causes)`,
`(does A1 E0)`, `(causes E0 E1)`, `(causes E1 E2)` and the rule `[(does ?a ?act) (causes
?act ?e)]` derive `(responsibleFor A1 E2)` in some arrival orders and not others.
`order_independence_test/a-rule-joined-to-a-growing-transitive-extent-is-order-independent`
asserts the conclusion in every linear extension of the three ingredients.

### There is no separate defaults phase

Defaults look like they need their own rounds: derive the strict consequences, then
the defeasible ones, then re-run the strict chainer over what that produced. A phase
built that way cannot use the agenda, because the datums it must revisit are the ones
already believed — it degenerates into re-solving *every* default rule as a full
unindexed join over all facts, per round. A single defeasible rule then makes every
assert a full KB scan, and loading N facts costs O(N²).

Do not add the phase. One agenda is semantically neutral against two phases, and the
reason is narrow enough to state exactly: a default conclusion is placed
unconditionally, and whether it survives is decided later by `settle` from
recomputed belief. Phase ordering therefore cannot affect *what* is derived, only how
expensively it is found — either scheme computes the least fixpoint of the same
monotone immediate-consequence operator. The one thing separate phases are reaching
for is that a strict consequence of a default conclusion still gets derived, and a
unified agenda gets that for free: the default conclusion lands on the agenda and
triggers strict rules like any other new datum.

### Why a sort and not a search

Costing a plan by searching over candidate whole orders — summing intermediate rows
per candidate order, minimized over subsets, using `est-matches` as the per-literal
cost — is refuted, and measurably: on randomized joins such a search ran a mean of roughly
2.3× the best permutation's actual rows, against cheapest-first's roughly 1.2×, losing 3
trials of 9 and winning none.

The reason is not that a search is the wrong shape but that it minimizes the wrong
quantity. `est-matches` is a *bound*, one-sided by contract, and a plan's cost is a sum of
expected intermediate sizes — maxima of products do not factor, so summing bounds across a
join adds numbers that answer a different question than the one being minimized.
`est-rows` fixes that by giving every literal an expected value that composes across a
join, and once the numbers compose the ordering does not need a search at all — the
transposition law (descending `s/(n-1)`) sorts blocks in O(k log k), no search.

### The loop guard's scope is the subtree, not the frame

A frame is not a path. `prove-from` expands a goal by pushing a single stack frame
that holds both the rule's antecedents and the conjuncts still queued behind the
goal, and those queued conjuncts are **siblings** of the expansion, not descendants
of it. Growing the guard to cover the whole frame would charge a later conjunct for a
goal key an earlier one claimed, and a conjunctive query would answer less than its
own conjuncts do: `[(anc Tom ?y) (anc Tom ?z)]` would come back empty where
`(anc Tom ?y)` alone answers twice, `provable?` would say false, and `prove-within`
would report `:status :complete` on a wrong answer.

This is also why the planner cannot be allowed to change an answer. Reordering
conjuncts moves which one claims a key first, so a guard scoped to the frame would
make `plan/*enabled*` semantic rather than a cost decision, and adding facts could
make a query stop answering. Scoping the guard to the subtree instead keeps it a
statement about descent — a claim about a path, not about a frame — so the order
conjuncts are tried in is free to change without changing what the query proves.

### A negated antecedent is keyed by its body's predicate, not under `not`

`rules/antecedent-key` files `(not (p ?x))` under `[:not p]`, not under the bare `not`.
Keyed under `not`, every negated antecedent of every rule shares one bucket, and each
arriving negation decodes and tries to match every one of them. Keyed by the body's
predicate, an arriving `(not (p a))` reaches the rules with a negated antecedent on `p`,
and, through `trigger-keys`' genl walk, those on a genl of `p`. That is the direction
subsumption runs under a negation. A vector key keeps the two apart from a predicate,
which is always a symbol. [indexing.md](indexing.md#3-the-rule-index)

### The leaf must never itself backchain

`prove-from` and the node engine both take a `:leaf-solver` — how a literal the
search will not rewrite gets answered — and the division between rewriting and the
leaf is required: a leaf that itself backchained would run the engine's rewriting
*plus* a nested search per binding under it, compounding the two costs instead of
paying one.

Measured on a converging rule graph — the structure that asks one subgoal from many branches
— a leaf that started its own backward search ran **24-73x slower** than the divided
arrangement on the same queries. Both shipped leaf solvers expand no rule: `nil` is
`matches-visible`, the stored facts, and `core/query` passes `provers/solve-goal`, whose
registry backchains nowhere. That is what keeps either one level with `ask`, and a leaf
that searches is the one leaf shape the design excludes.

### A defeated datum's other derivations are not a second chance

A rule expansion that reaches a defeated conclusion is dropped even when it reaches it
from **other believed premises** than the ones the defeat was decided over. The tempting
alternative is to let the second derivation stand: the defeat was about the first one, and
here is a route to the same sentence that does not use it.

It is not, and reading it that way confuses two things belief keeps apart. A defeat is a
claim about the **datum**, not about a derivation of it: `decide/verdict` resolves a clash
by naming the strictly-weaker *side*, and the side is a stored sentex with every
justification it has. Its other derivations are not evidence against the defeat — they are
already in the JTMS, and the placed `defeat` hides the side with every one of them
([nmtms.md](nmtms.md)). Only a guard's `defeat` removes a single firing, because a guard
blocks one rule and not the sentence ([naf.md](naf.md#evaluated-in-the-placement-context-not-the-join)). A chainer that answered on one of them would be re-litigating a
settled clash from inside a read, and answering it
differently from `ask`, `sentexes-matching` and `why` about the same KB.

The revival path is what makes that added no work. Retract the defeater and the datum is IN
again on those very derivations, with no cache to invalidate and nothing to re-derive — so
what the filter withholds is exactly what belief currently withholds, and for exactly as
long.

### A generator cycle is refused, not depth-capped

A rule that concludes a rule generates new rules as it fires, so two generators that feed
each other mint without end. The tempting bound is a depth cap: let the cycle run *n*
rounds and stop. That makes the KB's contents a function of how long the chainer ran — the
same knowledge loaded twice holds different rules, and reloading it from nothing does not
reproduce it, which is [order independence](nmtms.md) spent on a shape nobody asked for. A
cycle is refused where it is written instead, beside the five other shapes a generator
cannot have. A refusal is a fact about the rule, and it reads the same on every load.

### Completeness is a claim about a prover's sources, not about a predicate

A prover's `completeness` of 100 claims that, for its goal shape, its answers are a
superset of what every other prover reading the same sources would answer.  The
alternative — *nothing else can answer this goal* — is a claim about a predicate, and it
stops being true when a KB adds a second way to reach that predicate.  No prover can
answer it, because it is about the sources the prover does not read.  The engine asks it
once per goal in `sole-prover`: a claimant runs alone only when `shadowing-channels` is
empty, so a new channel is one edit and a prover registered through `add-prover` is
guarded without its author knowing the mechanism.  The guard moves a goal from one prover
to the union and never the reverse, and the union includes the claimant.  The `:backed`
channel is the route from a source outside the KB: a `BackingProver` that backs the goal's
predicate at the context ([inference.md](inference.md#backed-predicates)).

Declaring provers per predicate in the declaration is the same claim in another place,
and it fails for three reasons.  `applicable?` inspects the goal rather than the
predicate's name.  `EvaluableProver` reads the arguments in front of it, `QuantityProver`
a unit table, and `ArgTypeProver` answers on any predicate carrying a declared argument
type, so none of the three has an entry to write.  `add-prover` is public API and
registers a prover with no declaration entry, so a framework requiring one either breaks
the in-tree opt-in reasoners and the third-party ones or grows an escape hatch that makes
the entry advisory.  And `sole-prover` already answers the coordination question, about
the KB that moves when the KB does rather than about the vocabulary that does not.

What a declaration carries is narrower: the `:answers` facet, meaning the term's arrival
moves what a level-6 query says about some predicate, which obliges it to post an
exception re-check (`predicates/check-facets`).  A prover's shape table stays with the
prover, and its enrolment is the declaration's.  See
[inference.md](inference.md#the-pluggable-prover-engine-vaeliiimplprovers-ask).

### The node engine canonicalizes each node rather than threading one namespace

The path-structured chainer threads one variable namespace down a derivation and calls
`res/freshen-rule` to rename each rule instance apart.  The node engine could do the same
and instead gives every node its own canonical numbering: `sentex/canonical-conjunction`
numbers the conjunction's variables `?var0 ?var1 …` by first occurrence, and a rule is
numbered past the node's variables before it is unified.

The choice gives every node a structural identity.  Two conjunctions that differ only in
variable names are one question.  Canonical numbering therefore lets the claimed-key set
recognize a node the search already built, and the rule collision is impossible by
construction rather than by decorating names apart after the fact.  A stored rule is
spelled `?var0 ?var1 …`, so numbering past the node's variables is enough; freshening
would be per-rewrite work for a property the canonical form already has.  A node's
namespace does not reach its children's, and `push-terms` carries the asker's answers and
each pending guard's terms through the head unifier into the child's numbering.  Those maps hold terms rather than variables, because a rewrite can ground
what the asker asked about.  See
[inference.md](inference.md#the-node-engine-vaeliiimplinference).

### The node engine is a second chainer, not the DFS replaced

The node engine could have been the only backward chainer, and the measurement is why it
is not.  Against the DFS on the same KB, over a kinship DAG and two conjunction shapes,
node counts are exact and times are one box's, rounded:

| shape | nodes | `prove` | node engine |
|---|---|---|---|
| kinship DAG, 16 leaves, open | 7 | ~4.8 ms | **~2 ms** |
| kinship DAG, 64 leaves, open | 7 | ~14 ms | **~2.5 ms** |
| same-generation, open | 9 | ~17 ms | **~6 ms** |
| kinship DAG, head bound | 7 | **~0.3 ms** | ~0.8 ms |
| two-literal conjunction | 49 | **~9 ms** | ~29 ms |

The residual stays symbolic — `(anc ?y ?z)` is rewritten once, not re-asked per binding
of `?y`.  The node count is therefore a function of the rule graph and the depth bound,
not of the data: the same seven nodes answer 16 leaves and 64.  Each node's conjunction is
then one planned join rather than a tuple-at-a-time walk, which is where the 2–6× on an
open query comes from.  A bound query loses because the rewrite ignores what the caller
already knows and computes the relation before filtering it, and a conjunctive query
loses further because it has more ways to be rewritten.

The two engines terminate on different things: the DFS on the data, the node engine on
its depth bound, so parity holds up to the bound and not past it, which is why
`core/*query-engine*` defaults to `:dfs`
([inference.md](inference.md#the-bound-is-the-termination-condition)).

### The subtype fan is made cheaper, not memoized

`plan/est-matches` costs a unary type literal by summing an estimate over the type's
subtype closure, and `plan/order` asks for that sum once per pick, per plan, per firing
attempt. `plan/memoizing` caches the index reads inside one plan, but it wraps the reads
and not `est-matches`, so the traversal and its per-subtype allocation stay. Reading
`count-at [t']` per subtype directly (`plan/fan-of-roots`) took the fan from 13.2% to 6.8%
of a forward chaining run at 364 subtypes (`lein bench-hotreads`), and the number it
returns does not move.

Memoizing the sum does not reach the remaining cost, by path:

- A memo keyed by `observe/change-clock` is retired between one plan and the next by the
  chaining run's own placements. Turning one on measured 0.98–0.99× there.
- On a query nothing moves the clock, so every plan after the first would be served, but
  the fan is under 3% of the run: 120 estimates, against 901 in chaining. The memo
  measured 0.91–1.04×.
- A finer key is unsound. The estimate bounds a literal from above, a reading of 1 is the
  proof `rank-blocks` ranks a block on, and a fact placed under one subtype makes an entry
  computed before it too small.

The remaining cost is in computing the fan, so holding its answer longer does not
reduce it.

### The debugger reads take their own key set

`search-tree` and `compare-tacticians` read their own key sets rather than `query`'s plus
their extras.  The alternative is to accept `query`'s keys and drop the ones a read
overwrites or never consults.  `search-tree` runs under `:proof? true` and reaches the node
engine's session directly, so `:proof?`, `:portfolio?`, `:auto?` and `:racers` would be
accepted and discarded; `compare-tacticians` sets the ordering per row, so a caller's
`:strategy` would be discarded the same way.  An option that changes nothing is the silent
default the key sets exist to prevent ([api.md](api.md#argument-shape-contracts));
`:tacticians` names the orderings `compare-tacticians` runs instead.

## Exceptions

Defends [exceptions.md](exceptions.md).

### The exception belongs on the rule it excepts

A defeasible generality and its exception can be written as two unrelated rules
concluding opposite literals:

```clojure
(set/defaultRule (implies (bird ?x) (flies ?x)))
(set/defaultRule (implies (penguin ?x) (not (flies ?x))))
```

Nothing connects them. Both conclusions are derived, and the connection has to be
*rediscovered* syntactically at settle time by matching `S` against `(not S)` — which
puts every hard question in the rediscovery rather than in the knowledge: which
contexts make the pair a real clash, what breaks a tie between two defaults, and how
to recover an ordering the ontology already implies without reading it back off the
genl hierarchy ([why no such ordering is derived](#there-is-no-second-axis)).

The deeper cost is that no argument survives. `why (flies Opus)` and
`why (not (flies Opus))` are two disjoint trees, and nothing records which won or
why — so an application cannot argue for or against a proposition, which is the whole
point of keeping justifications.

The exception belongs on the rule it excepts instead, naming the rule directly rather
than leaving the connection to be rediscovered:

```clojure
(exceptWhen (flightless_bird ?b)
  (set/defaultRule (implies (bird ?b) (hasAbility ?b flying))))
```

### The exception is not materialized per instance

An exception naming a rule could instead be materialized per instance: for each
ground binding under which it would hold, store the ground exception as an unbelieved
node and list its handle in the justification's `out` set. That implementation is
wrong twice over.

It would store the negative space. `(exceptWhen (flightless_bird ?b) ...)` over ten
thousand birds would materialize a probe for every bird that *is not* flightless,
which is nearly all of them — the store would grow with the exceptions that do not
apply, rather than with the exceptions that hold.

An arbitrary query has no handle to materialize either. `out` is a set of handles and
can only say "these specific propositions are not believed"; an exception answered
through transitivity or arithmetic has no single node whose OUT-ness stands for it.
The `out` slot is the wrong shape for this, independently of the materialization cost
above.

So a rule's exception is stored once, as a meta-sentex naming the rule, and
re-evaluated per firing rather than expanded into ground instances.

### A cycle through negation is rejected, not resolved

A rule set in which one rule's exception depends on what another rule concludes, and
that second rule's exception depends back on the first, is a cycle through negation —
the kind of program that admits zero or several stable models. Which model a reader
gets would depend on arrival order: settle the first rule before the second and one
model results, settle the other way and a different one might. That breaks the
order-independence invariant [nmtms.md](nmtms.md) holds non-negotiable — the same
knowledge asserted in any order must yield the same beliefs.

So a rule set with a cycle through negation is rejected at assert time, as a
well-formedness check over the rule dependency graph, rather than evaluated under
some fixed pick of stable model. An exception is not the only edge that closes one, so
the graph is not walked from the excepted rules: `checks/negative-edge-rules` starts at
every rule a negative edge leaves — an `exceptWhen`, an `(unknown S)`, an aggregate, a
closed-extent negative, or a `different` — because a starting set short of one of those is a
set some cycle passes through no member of, and a cycle nothing walks is a cycle that
stores. Refusing the assert is what keeps every stored rule set stratified, which is what
lets the exception evaluator stay within one settle pass instead of hosting its own
model-selection machinery.


### A conjunction under a quantifier is joined, never read flat

`(unknown (and A B))` is a guard over two conditions, and under a quantifier the flat
reading is the wrong one: each conjunct would be free to find its own witness, so "has a
sick child" would hold of anyone with a child as long as anybody at all is sick. That
reading is never taken. Reading it the way its author means requires binding one witness
across both conjuncts, and the boundary the argument fixes is where that binding comes
from.

A NAF query **carries** it. Its conjuncts are threaded left to right in a planned order
(`provers/conjunction-solutions`), each substituted with what the ones before it bound —
a join, and a small one: the registry still answers one goal at a time, and the quantifier
gives the shared variable a scope the guard does not have to invent. A ground conjunction
is the degenerate case of exactly that thread, so the flat reading is not a second
mechanism sitting beside this one; it is this one with nothing to carry.

An **aggregate** carries it too, through the same evaluator: `provers/aggregate-values`
runs the census body as a joined conjunction, so `(agg/count ?n ?c (and (childOf Bob ?c)
(asleep ?c)))` counts the children who are asleep. Reducing over `?v` rather than testing
for a witness changes what is done with the solutions, not how they are found — the join
produces one witness per solution either way, and the reduction reads `?v` off it.

The line is not the structure of the conjunction but whether the operator reading it threads
bindings, and both of them do. Still refused is what no join can repair: a
**disjunctive** body, since a count over a union is not the sum of two counts and a
witness satisfying both alternatives would be counted twice; and a census variable no
conjunct of the body binds and no earlier antecedent names (`:naf-not-closed`), which is
a census of nothing whatever the KB holds. Both are refused at assert time and in the
same words as the `unknown` half ([naf.md](naf.md), [aggregate.md](aggregate.md)).

### NAF is re-evaluated, never an out-list

Doyle's JTMS gives a justification an **out-list**, a negation-as-failure antecedent set:
a justification is invalid while any datum on its out-list is IN. It is the textbook home
for `unknown`, and a Vaelii `Justification` has none ([naf.md](naf.md#nothing-is-stored)).
The two reasons [the exception is not materialized](#the-exception-is-not-materialized-per-instance)
apply unchanged: an out-list for the ground `(unknown (flies Tweety))` with
`(flies Tweety)` not stored materializes an unbelieved node for it, which is the
negative space, and a level-6 answer reached through transitivity, disjointness or
arithmetic has no single node to mark OUT.

A third reason is specific to NAF. `(unknown (thereExists ?x (parentOf ?x Tom)))` is
negation over a *pattern*, not a proposition: no single node's OUT-ness stands for
"nobody is a parent of Tom", so a set of handles cannot represent it. So a NAF condition
is re-evaluated on the triggers an exception uses, and nothing about it is stored.

### The exception re-check narrows to firings, not rules

The re-check index selects rules ([exceptions.md](exceptions.md#the-re-check-index)),
and re-running the exception for every justification a selected rule licensed is
quadratic in the rule's firing count. `recheck/exception-candidates` filters the firings
by the triggering sentence first. The table measures the workload of
`except_recheck_test/a-blocked-rule-is-not-re-joined-over-the-whole-fact-extent` (n
asserts of `(probe_x PXi)`, a second rule deriving the exception `(skip_x PXi)` for every
probe), as `provers/exception-holds?` calls per assert, with "unnarrowed" replacing
`exception-candidates` by every firing of the queued rule:

| per assert | n=25 | n=50 | n=100 | n=200 |
|---|---|---|---|---|
| unnarrowed | 14.0 | 26.5 | 51.5 | 101.5 |
| narrowed | 2.0 | 2.0 | 2.0 | 2.0 |

On seven trigger scenarios (a fact on the exception's predicate, a late `symmetric`, a
separation denial, an `arg` inference, a `genl` edge, a merge, a stated denial), every
arrival order reaches the same belief with the filter on and off. `except_recheck_test` asserts the narrowed counts by ratio between two
sizes.

### A composed exception keeps every firing, not a network baseline

A rule whose block literal a calculus answers keeps every firing on an arrival that moves
the calculus ([exceptions.md](exceptions.md#two-withdrawals-a-firing-carries)). The answer
to a ground `(P a b)` moves only with the closed constraint on `(a b)` or with the
network's satisfiability, so a baseline of the closed network taken when the queue drains
looks sufficient. It is not. A firing is decided at join time against the network of that
moment: a retraction loosens `(a b)`, a firing joins and is not excepted, and a fact the
same settle derives tightens `(a b)` back. The baseline and the network then agree on that
pair, and the firing, decided against the loosened network, is never asked again.

### The settle loop is bounded, not ordered by strata

Stratification could order evaluation so one pass suffices; `settle` keeps a fixpoint
loop bounded at 16 passes and uses stratification only to refuse a cycle through negation
([exceptions.md](exceptions.md#stratification)). `core/settle-stats`' `:iterations`
counts the passes in which the blocked set moved. The table reads it over three workloads.
`introspection_test/settle-stats-counts-passes-and-productive-iterations` holds a single
exception at one iteration or fewer, and no test or bench reproduces the table's rows:

| case | `:iterations` per settle |
|---|---|
| starter plus `vaelii.world` load, 278 settles | 0 in 263, 1 in 15 |
| a chain of N `exceptWhen` rules, each excepted on the previous conclusion, N = 1…8 | at most 1 |
| a chain of N aggregate rules, each counting the previous conclusion, N = 1,2,3,4,5,6,8 | 1, 2, 2, 3, 3, 4, 5 |

The aggregate chain is the control: the counter rises on a blocked-set dependency, so a
flat reading on the exception chain measures the content. An exception that holds places
a guard defeat, which the relabel within a pass reads, so an exception chain settles in
one pass, and stratum order would not reduce that below one.

## Anytime inference

Defends [anytime.md](anytime.md).

### Qualitative cost tiers over time estimates

`ask-within`'s `:max-cost` ceiling is a qualitative tier (`:lookup` < `:compute` <
`:search`), not a per-prover time estimate. Wall-clock is a real measurement; a
per-prover millisecond estimate is not — no implementation has a way to compute one, so
it would be a constant standing in for a number nobody measured, and a real budget
cannot be checked against a number nobody measured. The qualitative tier asks a question
every prover can answer without a measurement instead: is the result looked up, computed,
or searched for? Admission stays coarse for the same reason there is no finer check:
reading a prover's `est-bindings` against the remaining budget would decide on the same
kind of unmeasured estimate.

The `:search` tier stays in the taxonomy even though the shipped registry occupies none
of it. The tier is a claim about what a prover **may** cost, not a census of the ones
that ship — an application prover added through `add-prover` can claim it. Rule
expansion is not the registry's at all, so it is priced by the engine that does it, as
`query`'s and `prove-within`'s `:max-depth` — a bound on depth rather than a claim about
cost.

### Refusing an unrecognized cost ceiling

`ask-within` refuses a `:max-cost` value outside `:lookup`/`:compute`/`:search` (`:type
:unknown-option`) rather than reading it as no ceiling. A caller writing `:cheap` for
`:lookup` is asking to exclude the expensive tier, so running every tier anyway is the
one reading of that typo that is certainly wrong. Treating the bad value as unbounded
would also hide the mistake: a ceiling that admits everything returns exactly the
answers a correct one would, only slower, having done the work the bound existed to
avoid. Refusing the value surfaces the typo instead of silently discarding the budget's
intent.

### A deadline on `ask` / `prove` refuses; a depth does not

`ask`, `ask?`, `prove` and `provable?` take a bound of their own, and a `:max-ms` those
entry points *reach* is `:budget-exhausted` rather than the answer they had in hand. That reads
as harsh next to `ask-within` / `prove-within`, which hand the same prefix back happily —
and the difference between the two entry points is the whole argument.

An anytime entry point's return shape **says what it is**: `:status` is `:timeout`, `:count` is
what this step found, `:resume` continues. A caller that asked for a partial gets one and
is told. `prove` returns a vector of solutions and `provable?` returns a boolean, and
neither shape has room for that: a truncated vector is indistinguishable from the whole
answer of a KB that knows less, and `false` from a search that stopped looking is
indistinguishable from a KB that does not say so. Silently returning either is the same
failure `assert`'s option key sets exist to refuse — an answer taken at a setting nobody
chose, arriving in the structure of one somebody did — and it is worse here, because the
setting *is* the ceiling the daemon filled in on a request that named no clock at all.

`:max-depth` is on the same entry points and does not refuse, which is not an inconsistency but
the other half of the same rule. A depth **prunes**: the space under it is genuinely
exhausted, so the run reports `:complete` and the answer is the whole of what that depth
admits. `(provable? kb g ctx {:max-depth 2})` answering `false` is a true statement — no
derivation within two rewrites — and a caller who wanted a deeper one names a deeper one.
A clock cannot be re-read that way: "no answer within 250 ms" is a fact about the machine,
not about the knowledge, and it is not a question anybody meant to ask.

A depth the daemon filled in follows the clock's rule instead. At `:prove`, `:provable?`
and `:prove-within` an absent `:max-depth` means no depth, so the daemon fills in its
ceiling, and a run that depth cut short answered a question the caller did not ask. The
daemon adds `:refuse-depth-cut? true` with the fill, which turns the cut into
`:budget-exhausted` at `prove` and `provable?`; `prove-within`'s partial result carries it
as `:truncated?`.

The rejected alternative is a marker in the result — a truncation flag beside the
solutions, or a metadata key. It fails on being ignorable: every existing caller reads the
vector and the boolean, so the flag would be correct, present, and unread, and the wrong
answers would flow on exactly as before. A refusal is the only signal a caller cannot
accidentally skip, and `ask-within` / `prove-within` are one call away for the caller who
wants the prefix.

### A bounded list sorts up to a budget and says when it did not

`describe`'s lists are truncated at `:limit` (50 by default), and each carries `:sorted?`.
Sorting before truncating costs O(n log n) in the closure's size, and the OpenCyc import
has about 114,000 types with `thing` reaching nearly all of them as subtypes
([kbs.md](kbs.md#opencyc-40-which-you-supply)), while a reader asks for fifty. So
`describe-sortable` (1000) bounds what a list realizes and sorts; past it the list is in
the closure's own order and `:sorted?` is false. The alternative — sort the whole closure,
then take — pays that sort on every `describe` of a large type. The alternative of never
sorting leaves every list in closure order, which at the size a hand-written schema has is
the order the edges were stored.
`describe_test/a-separation-is-answered-twice-as-the-closure-and-as-what-was-declared`
holds both sides, and `describe_test/every-list-is-truncated-and-says-how-big-the-answer-is`
holds the envelope.

## Qualitative constraint networks

Defends [qcn.md](qcn.md).

### Path consistency computes the greatest fixpoint, not the least

A fixpoint of the tightening operator is a network `X` with `tighten(X) = X`, and
tightening is monotone over a finite lattice, so more than one exists — a smallest and a
largest, each reachable only by iterating from its own end. Path consistency iterates
from the top, the network as given, and only ever removes; that lands it on the greatest
fixpoint, the one that says nothing is ruled out beyond what the constraints rule out.

The least fixpoint of the same operator is a genuine fixpoint and a useless one: every
constraint set to `#{}`. Intersecting the empty set with anything stays empty, so it is
perfectly stable, and it claims that no two regions can stand in any relation at all —
every KB's theory is contradictory, always. Nothing in the tightening equations rejects
that fixpoint; only starting from the top does.

The dual case sits a couple of namespaces away in this codebase, and the contrast is
exact. `jtms/region-classes` solves the defeat-class equation by starting every in-region
node at `:default` and iterating upward to stability — a least fixpoint, for the mirrored
reason: starting *that* computation from the top would let a node claim a strength
nothing conferred, the same way starting path consistency from the bottom would let the
network deny a relation nothing refuted. A least fixpoint means nothing is in unless
something put it in; a greatest fixpoint means nothing is out unless something took it
out. Reachability and derivation want the first kind; possibility and consistency want
the second — and path consistency is answering a possibility question, so it has to
start at the top.

Both ends are unique, which is what makes both order-independent regardless of which one
a given computation needs; uniqueness is available at either end, but only at an end, so
picking the wrong one does not fail loudly — it silently computes a different,
well-defined, wrong answer.

### An impossible network is reported off the pass, not thrown as a wff check

`wff` throws, and which fact it would throw on is whichever arrived last — the clash a
qualitative calculus finds is a property of a *set* of facts, not of any one of them, so
blaming a single member makes the stored KB's error depend on the order the facts were
asserted in. The provers are opt-in, so a KB that never registered one is held to no
calculus. `assert` stores the fact and the settle stores one `(contradicts …)` over the
conflicted region, so what the KB stores does not depend on the order the facts arrived
in. `try-assert` refuses the write instead
([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on)).

### A variable context goal fans over readers rather than reading one unioned network

A goal whose context is a variable means "in some context", the same reading every other
prover gives it, and the tempting implementation is to read every context's facts into a
single network and ask that. It is unsound: `(ntpp A B)` asserted in one context and
`(ntpp B D)` asserted in an incomparable one compose for nobody, since no context
inherits both, yet a single wildcard network holds them together and reports `A ⊏ D` — a
relation no reader of the KB actually sees. The prover instead fans over the readers (the
fact-holding contexts closed under where they meet) and unions their answers, so every
binding it yields is entailed for a reader that genuinely exists.

Reading only where facts are stated, rather than wherever is convenient, is a soundness
rule rather than a cost decision, and the two read the same on a KB that never retracts
anything — which is what makes the difference easy to miss. A join that read facts from
wherever was cheapest would wait for some unrelated fact to be asserted into the meeting
context — any fact, entailing nothing about the pair in question — and would then survive
that unrelated fact's retraction, because by then the firing has a justification of its
own that no longer depends on anything about the meeting. Reloading the identical content
from nothing would then not reproduce the KB, which breaks order independence
([nmtms.md](nmtms.md)): the belief a KB ends up holding would depend on which unrelated fact
happened to pass through the meeting context first, not on what was asserted.

### Path consistency runs in the engine, not as a Datalog or ASP program

Datalog and ASP compute least fixpoints, and that is what defines "not derivable" in them.
Path consistency is a greatest fixpoint, so a program in either simulates a removing
fixpoint, and the complement does not help: a relation survives when **for every**
intermediate node some composition supports it, and a universal is a negated existential,
so the recursion runs through negation either way. The practical encoding is a bounded
round iteration with each round in its own relation. Stratification in those engines is
per relation, not per ground atom, so one relation carrying the round as an argument is a
cycle through negation. Soufflé rejects such a program outright; gringo accepts it, does
not evaluate it while grounding, and passes the whole cubic rule to the solver. On 64
regions that grounding measured about 16 GB, against under a gigabyte for the unrolled
form computing the identical answer.

### Composition runs through `IRelationOps`; the triple walk is a closure

`IRelationOps` declares `compose` and `converse` over primitive longs. A Clojure function
taking and returning a long boxes both ways through `IFn.invoke`, and the primitive
methods measured 1.42× on the dense shape, where constraint sets are large and nearly
every triple composes. The triple walk stays an ordinary closure: boxing its three loop
indices per visit measured no difference, because the JIT had already removed the boxing.

### The point algebra's table is copied, not shared with `vaelii.impl.projection`

`vaelii.impl.projection` holds the three point relations as `:lt` / `:eq` / `:gt`, a
position on an axis inside the two nine-relation algebras built over it. `vaelii.impl.point`
holds them as an order in time with its own vocabulary. Sharing the nine entries would
couple a spatial implementation detail to the temporal vocabulary. `point_test` derives the
temporal copy from numeric instants.

### The point narrowing reads one closed network, not a goal per comparison

`interval/points-narrowing-with-support` reads the four endpoint comparisons of every pair
off one closed point network and one `qcn-kb/closure-with-support` pass. Asking each
comparison of the network as a goal reads the same closure but first walks the network's
node set, and a read over n things asks 4n² goals.

### A moment is six integers, not a full-precision `DatetimeFn`

`(InstantFn Y M D h m s)` gives each moment on a whole second one term, because a term is
identified by its shape: `"2000-01-01T00:00:00"` and `"2000-1-1T0:0:0"` are two shapes for
one moment. A full-precision `(DatetimeFn "2000-01-01T00:00:00")` denotes the one-second
interval, as the whole `DatetimeFn` / `YearFn` / `MonthFn` / `DayFn` family names
stretches, and a stretch is not the moment that opens it.

### A calendar term ends where the next one starts

`datetime/bounds` is half-open: the end of 1999 is the term the start of 2000 is. Ending a
year at the last representable moment inside it would have to name a smallest tick first,
so the end of a year would move when the clock is read more finely, and the two terms would
be a second apart instead of identical.

### A fluent is a term, not a quoted sentence

`(AsleepFn Whiskers)` is a reified NAT, so `holdsAt` relates two terms. A quoted sentence
would put a mention in argument position, and would have to be held opaque to identity
congruence to mean anything.

### Inertia joins the terminating event under `unknown`, not a stored `clipped`

A forward `clipped` derives a fact only for two moments a stored fact names, and a
`holdsAt` question may name a moment nothing stores. The calendar clock orders such a
moment after an event that ends the fluent, and a stored `clipped` would hold no fact for
it, so the fluent would hold past its end. `unknown` joins a conjunction under one
`thereExists` ([naf.md](naf.md#the-conjunction-is-joined-so-its-conjuncts-may-share-a-witness)),
so inertia tests the terminating event against the moment asked about when the question
is asked.

### A terminator blocks inertia unless the KB places it outside the span

A rule that blocks only on a terminator known to lie strictly inside the span answers
`holdsAt` across a terminator whose moment the KB has not ordered against the span, and
that answer claims more than the KB knows: the fluent may have ended before the asked
moment. Inertia blocks on every terminator that `instantAtOrBefore`, `instantBefore`, `instantNotBefore`
or `equals` does not place outside the span, so `holdsAt` holds only where each
known terminator is known to lie outside it
([time.md](time.md#change-over-time-events-fluents-and-inertia)).

The rule reads `(unknown (instantAtOrBefore …))` at the start, and `instantBefore`,
`instantNotBefore` and `(unknown (equals …))` at the asked moment. `different` in place of
`equals` proves nothing of an
`indeterminate_term` moment, so a terminator there would never block. A forward rule deriving `instantNotAfter` from
`instantBefore` states `(genl instantBefore instantNotAfter)` as a rule, which the
integrity sweep reports as a gap, and its stored conclusions enter the point network as
stated links and change the culprits it names. Declaring the two non-strict orders
`reflexive` and `transitive` makes the default registry answer them, and only `:point`
answers a derived relation (`point_test/without-the-prover-only-the-declared-transitivity-answers`).
`instantAtOrBefore` carries the `genl` edges from `instantBefore`, `instantNotAfter` and
`instantEqual` and the `reflexive` and `transitive` declarations. The default registry therefore answers
`instantAtOrBefore` inside the `unknown`, and `instantNotAfter` and the point network keep
the links and answers they have.


## Operations and the daemon

Defends [operations.md](operations.md).

### A read that crosses the wire is realized inside the write monitor

Projecting a query's answer for the wire, or walking a KB's records for an export, is
what realizes what would otherwise be a lazy result. Doing that after releasing the
daemon's write lock is the tempting shortcut, since the lock is nominally for writes and
a query stores nothing — but a lazily realized result reads the KB at whatever moment it
is finally walked, not at the moment the op was dispatched. Run outside the lock, a
`:query` could straddle a concurrent `:assert` and report a KB that never existed at any
single instant: part of the answer reflecting the state before the write, part reflecting
the state after. An export has the same exposure for the same reason — it fetches record
by record rather than atomically, so a dump taken while something is asserting into the
KB is a dump of no single state, just a different KB shape than any that was ever
believed.

So both run *inside* the write monitor the daemon serializes every op through, trading a
query's chance to overlap a write for the guarantee that whatever it returns is a
snapshot of one real moment.

### Unknown subscription and bad cursor refuse rather than answer an empty feed

`:unknown-subscription` and `:bad-cursor` could each be answered with `{:events []}`
instead of a refusal — a dropped, timed-out, or foreign token, and a cursor that is
malformed or already ahead of what the subscription has delivered, all look like "nothing
new happened yet" from the wire. That is the tempting shortcut, and it is wrong for
exactly the reason a refusal exists at all: a feed that has stopped and answers
`{:events []}` is a feed its reader believes is still running, and a reader that believes
a dead subscription is live never resubscribes, never notices it has stopped receiving
events, and silently falls behind forever. Refusing by name — with a `:type` the client
can act on, by dropping the subscription or re-subscribing with a fresh cursor — costs
nothing an empty answer would have saved and tells the caller the one thing an empty
answer cannot: that there is nothing to wait for.

### The default collector is chosen against this engine's measured footprint

No collector flag is set for either the daemon or the container image, and that omission
is measured rather than skipped. `lein perf`, two alternating passes at a fixed 6 GiB
heap, 2026-08-06, put the JDK default at about 41 s and roughly 1.5 GB peak resident
against generational ZGC's 56 s and roughly 6 GB — about a third slower while holding
four times the resident set, and ZGC alone tripped the `:negation-arbitration` growth
bound on both passes.

A concurrent collector earns its throughput cost on a live set of tens of gigabytes,
where pause time dominates and a bigger resident set is the price willingly paid for it.
This engine's peak measured heap is about 1.5 GB, nowhere near that regime, so the trade a
concurrent collector offers is not one this workload benefits from — it pays the
resident-set cost with nothing to buy back in return. The JDK default collector is not a
placeholder waiting for someone to pick a better one; it is the measured right answer for
this footprint, and picking ZGC is left to `lein with-profile +zgc`, for a JVM that runs a
different workload with a reason to want it.

### A search bound may be lowered by a request and not raised

`:max-ms` and `:max-depth` are the two dials a caller sets on a served read, and each is
held under a ceiling (`config/max-query-ms`, `config/max-query-depth`) that a request may
name a smaller value than and is refused (`:over-ceiling`) for naming a larger one. An
anytime read that names no clock at all is given the ceiling's, since absent there means
*no clock*, and the daemon has an answer to "how long may this run" for every other read.

The exposure is not the caller's own latency; it is that every op runs under the daemon's
single write monitor, so a read a caller sized holds every other caller's request behind
it. That is what makes a bound the daemon's business at all: on a KB with rules, a depth
a caller chose is an exponential a caller chose to spend on somebody else's behalf.

The ceiling is **30 seconds** because that is when the caller stops listening — the
zero-dep client's own read timeout ([operations.md](operations.md)) — so a read still
running past it is holding the writer for an answer nobody is waiting for.

**The clock and the depth ceiling bound different things.** The clock decides how long a
read may hold the writer, and what it cuts varies with the machine's load. The depth
ceiling (**256**) decides which derivations count, so a request gets the same answer on
any machine. `:query`, `:query?`, `:query-status`, `:argue`, `:prove`, `:provable?` and
`:prove-within` are held to both. The depth ceiling refuses a complete answer whose
derivation is deeper than 256, however little the search would spend reaching it, and an
operator who serves deeper derivations raises `VAELII_MAX_QUERY_DEPTH`.
`why` reads no bound at all: it returns the reachable justification graph with each
handle once, so its cost is linear in what it returns ([api.md](api.md)). The rejected
shape is a tree under a depth cap. A node with two justifications that share an
antecedent doubles the tree at each level, so the tree grows exponentially under any cap,
and a cap of 256 still cuts a 300-link chain (`why_test`).

Two shapes were rejected. **Silently clamping** — answering under a lowered bound — hands
back a partial result labelled as the one that was asked for, which is the anytime
contract's `:status` lying; a refusal carrying the ceiling tells the caller what the next
request has to name. And **applying the ceiling at the HTTP route** would be a ceiling the
browser's access facade does not have, since it dispatches through the same op table
in process — so the clamp lives in the table, where every entry point reaches it.

An op with no option map is deliberately not on the table. Every op the clock ceiling
holds has a `serve/clock-fill` row, so a call that sends no map, or a nil one, gets the
clock ceiling filled in, since absent there means no clock. `:ask-within` and
`:prove-within` take a mandatory budget, so their row fills a nil budget and pads nothing.

### What a server binds decides what it requires

Naming a non-loopback address is refused (`:unauthorized`, exit 2) unless
`VAELII_API_TOKEN` is set, and the rule is the same fn for the daemon and the browser
(`guard/require-token!`). A loopback bind is unchanged: the token is used when set, and
its absence is a startup warning.

The argument is that the exposed configuration must not also be the one with the fewest
checks. The flag that publishes a server's write routes is the *same* flag that drops the
`Host` allowlist — the name you reach a public bind by is yours to know, so the allowlist
cannot be guessed at — which leaves an address-bound server with strictly less standing
between an anonymous caller and `POST /op` or `/edit` than a loopback one has. The
routes on the other side are not incidental: the daemon's is the KB's only writer, and
two of the browser's (`/kbs/export`, `/kbs/load`) write the host filesystem at a path the
request names.

A **warning** was the previous shape and is the tempting one, because a refusal at
startup is a server that does not come up. It fails for the reason every fail-open
default fails: the operator who most needs the line is the one who will not read it, and
a warning that has never once stopped a deployment is indistinguishable from a comment.
The loopback default is deliberately not held to the same rule — `lein serve` and `lein
browser` on a laptop are real workflows, and a credential required there teaches an
operator to export a constant, which is worse than no credential because it looks like
one.

The browser presents the token only on a public bind. Wrapping the loopback default in it
as well would take a variable a daemon on the same machine already needs and make it a
password on the operator's own browser, for a bind that answers only that machine.

### A server's thread pool is stated rather than defaulted

`serve/http-threads` (50) and `subscribe/max-parked` (16) decide whether a daemon answers
at all, and neither is derived from the other.  Ring's default pool is 50 against a
subscription ceiling of 64, so a caller doing exactly what the long poll is for could park
more requests than the pool has threads.  55 concurrent polls drove the pool to 50/50 and
took `GET /health` from 62 ms to 26 s.  One subscription is enough to do it, since nothing
bounds polls per token.

The rejected shape is a default.  A defaulted pool cannot be checked against the ceiling it
has to stay under, so the relationship holds only while nobody moves either number.
`serve_test` asserts the pair, and asserts that every way the daemon is started passes the
size — a command-line daemon on Jetty's default would hold the relationship for the tests
only.

## The web browser

Defends [web.md](web.md).

### Loopback only for the browser plus nREPL pairing

`lein browser` pairs two things that are each a considered risk alone and a remote shell
together: the browser's write route, unauthenticated, and an nREPL, arbitrary code
execution by design. Either one on a shared network interface is a risk that stays local to what
it grants; combined, a request that reaches the browser can drive the REPL, and a REPL
is a way past every check the browser's own write routes enforce. So the pairing is not
configurable — the profile binds nREPL to `127.0.0.1` rather than trusting Leiningen's
own default, and the browser binds loopback with no flag to widen it. Exposing the
browser to another interface stays `--listen` on `-main`, which starts no REPL at all,
so the one config that is reachable off-machine never carries the arbitrary-code-execution
half of the pair.

### The term graph renders live, not behind a reveal button

A term page's concept graph draws itself on every render — server-drawn, no click, no
route, no state recording whether it is shown — rather than sitting behind a reveal
button a reader clicks to see it. A reveal button looks like the safer default: nothing
is spent until a reader asks. It is not, because it buys a saved read from the readers
who never click it and charges a whole extra round trip to the readers who do — the read
it defers is one the page already paid for in its own index groups and closures, so
deferring it saves nothing there and only adds a request most readers would end up
making anyway. A route to reveal it would also mean a `show=0` parameter, a
collapsed-versus-expanded fragment, and a second entry point rendering the same picture
with different chrome — three things to keep in sync for a feature that is otherwise one
function called from one place.
