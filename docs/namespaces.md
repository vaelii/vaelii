# Namespace layout

- **Covers:** which source file holds each namespace, and the split between the six public
  namespaces, the `vaelii.impl.*` engine, the `vaelii.host.*` tooling and the two apps,
  `vaelii.koinii.*` and `vaelii.browser.*`.
- **Not here:** the one-line summary of every subsystem doc → [README.md](README.md); the
  public API's function signatures → [api.md](api.md).
- **Assumes:** sentex, context, JTMS, canonical form → [glossary.md](glossary.md).

What lives where, one line per file. The public surface is **six namespaces** —
`vaelii.core` plus five thin entry points (`vaelii.client`, `vaelii.starter`,
`vaelii.web`, `vaelii.serve`, `vaelii.cli`). Everything else is private and free to
change, in two strata that `vaelii.core` divides: `vaelii.impl.*` is the **engine** below
core, which never requires `vaelii.core`; `vaelii.host.*` is the **tooling** above core —
the two servers, the CLI and the loaders — which requires `vaelii.core`
and the engine, and which four of the five thin entry points front (`vaelii.web` fronts
the browser). Tests reach into both freely;
nothing outside this repo should ([api.md](api.md)). `vaelii.koinii.*` and
`vaelii.browser.*` are **applications** shipped in this tree, consumers of those six as
an outside caller is, which is why they sit beside `impl/` and `host/`. Koinii requires
neither ([koinii.md](koinii.md)); the browser requires no `impl/` namespace and reaches
`host/` peers for the guard, the editor's line format, the loaders, and the daemon's op
table and client ([web.md](web.md)). The per-subsystem notes are indexed in [README.md](README.md);
this is the file map that sits under them.

```
src/vaelii/
  core.clj          THE PUBLIC API — KB; forward chaining + context placement;
                    checks; settle; every fn in docs/api.md
  client.clj        public shim over host/client.clj: the thin daemon client, spelled
                    as vaelii.core spells it (bare assert / assert-rule, retract!)
  starter.clj       public shim over host/starter.clj: load-into, the shipped
                    schema-only ontology into a KB you opened
  web.clj           public shim over browser/web.clj: handler / start / -main for the
                    browser (the dev-only affordances stay in browser/)
  serve.clj         public shim over host/serve.clj: the daemon — ops / app / start /
                    port / -main
  cli.clj           public shim over host/cli.clj: open-kb-from / dispatch / -main

src/vaelii/koinii/
                      AN APP, not the engine: multi-agent coordination over one shared
                      KB, built on the six above and requiring nothing under impl/ or host/
                      ([koinii.md](koinii.md))
  identity.clj      per-agent contexts as the identity substrate and the write boundary;
                    the admin-only registry and the `authenticate` policy extension point (D4/D8)
  speech_acts.clj   the CxSpeechActs vocabulary: origination (assert / pose-query) and
                    the response acts, each a meta-sentex on its target (D1/D5)
  channel.clj       the coordination library: the wire and local media (the `Medium`
                    protocol is types.clj), join, the reply verbs, subscribe/unsubscribe,
                    and the recovery reads (D7)
  dispute.clj       per-channel dispute reads over `argue`, plus the dispute id and the
                    four-state lifecycle vocabulary (D9)
  adjudication.clj  the three policies over those reads — leave-open-and-notify (the
                    default), arbiter ruling, majority vote — with the clock and sinks
  belief.clj        belief projection into an agent's own context, and own-statement
                    `disregard` through the `except` mask
  catchup.clj       CDC snapshot+tail for an agent that fell off the feed's ring, and the
                    in-memory client-side cursor store (D6)
  deref.clj         the independent-seat topology: content-digest locators, Merkle
                    commit ids, and untrusted-marker dereference
  types.clj         a held namespace: the `Medium` and `CursorStore` protocols and the three
                    records implementing them, which the development browser's reloader
                    never re-evaluates ([web.md](web.md))

src/vaelii/impl/
  protocols.clj     RecordStore, IndexStore (trie + roots + rule index + exception re-check index + term index, the term-name set beside it) —
                    and KvBackend, the key-value operations an index store bottoms out on,
                    with the `unknown-op!` refusal every adapter shares —
                    declarations only, so cloverage can skip the file whole (see its docstring);
                    a held namespace ([web.md](web.md))
  types/prover.clj  held: the Prover and SupportingProver protocols and the prover records
  types/solve.clj   held: the Solver protocol and the Program record
  types/snapshot.clj held: the snapshot sink and source protocols and the three media
  types/sentex.clj  held: the two sentex records, `variable?` and the subterm marker
  types/tms.clj     held: Justification, the RefTms and DenseTms types, and the dense columns
  types/kb.clj      held: the KB record
  types/reasoning.clj held: the Reasoning record a KB holds its reasoning state in, and its readers
  types/store.clj   held: the record stores, index stores and key-value backends
  types/postings.clj held: IntPostings, the tiered handle posting, and its intersections
  types/trie.clj    held: the columnar index's mutable int-token trie
  types/dense_roots.clj held: the columnar index's key-interning root backend
  types/qcn.clj     held: the relation-algebra operations over masks
  capabilities.clj  the fallbacks beside the optional capabilities: count-sentexes / some-*-id,
                    sentex-sink, mark-premises, prefetcher + hinting — each the capability when the
                    store has it, else the loop it replaces
  reads.clj         the two named entry points onto the index: `as-stored-*` (the index store, and each says what a stored-but-disbelieved answer is for) beside `in-*` (the KB, filtered by `jtms/in?`); the cardinalities, the term-name set and the watched-rule set carry one entry point each and say why there is no second.  Every raw `protocols` index read outside the implementers comes through here, a `family-*` read is tallied here under its family, and a read passing `p/every-context` is a `…-global` entry point whose callers E16 allowlists; `lein lint`'s E16 is what keeps that true ([nmtms.md](nmtms.md#belief-filtering-is-a-namespace-boundary))
  predicates.clj    what is *said* about each term of the engine's own grammar, in one place — shape, storage kind, the closed facet vocabulary naming which lanes read it, the mark family a spelling belongs to, and what a late-arriving declaration sweeps. Requires nothing but `clojure.*` and so sits below everything, which is the whole design: the arms need functions from four layers, so a namespace holding data *and* arms could only sit at the top, where `taxonomy` and `wff` could not read it. The functor-keyed tables above are projections of this: `taxonomy`'s three (`closure-relations`, `arg-declaration-props`, `functional-family-marks`), `settle`'s eight clash and trigger lists, `spec/::prop-kind` and `vocabulary/classification` are field reads of it, and `predicates_test` reconstructs the ones that have not moved yet. A table that has moved states its value as a literal in the test instead, since reconstructing a derived var proves the wiring and nothing about what it holds. `check-families` refuses at load a family whose spellings disagree about the lane they sweep in, or one that sweeps at an arity it declares no shape for. The **facet** contract — what carrying `:cached`, `:convicts`, `:arbitrable` or `:answers` commits an entry to — is `check-facets`, and it is enforced at **`settle`'s** namespace load rather than here: two of its rules ask whether an arm exists, and a namespace that sits below `taxonomy` and `wff` by construction cannot see one. It takes the facts that live above as arguments, so the layering is unchanged and only the call site moves. An implication an entry does not satisfy is a refusal unless the entry records the exception in `:stops-short`, held to being exactly the set that is owed. The fields, the vocabularies they are written from and the sequence for adding a term are [predicates.md](predicates.md). `special/entries` is the join of these declarations with `special`'s arms — the order, each `:props` kind and each derivation-path flag come from here, so `special_table_test` freezes their values in a literal that nothing derives
  named_application.clj  supported result and correspondence facts for independently used compound-rewrite targets; indexed discovery, reader-local equality witnesses and owned-proof withdrawal
  rewrite_query.clj positive rewriteOf semantic fact queries above raw retrieval; reader representatives and existing applications, indexed witness discovery, unchanged stored records
  naming.clj        naming-invariant predicates + functor/args/arity
  sentex.clj        Literal / Rule records (connectives → antecedent/consequent; a `not` stays the sentence's head), split so a fact drops the rule-only slots; canonical vars + varmap, literal order, symmetric args, comparison folding/chains; canon (+ symbol interning); α-renamed path; index-terms
  rules.clj         rule-as-sentex helpers (implies form, predicates, range check, exception closure, the two polycanonicalization expands — conjunctive consequent and disjunctive antecedent, with the width cap and the per-alternative range check ([canonicalization.md](canonicalization.md)) — the generator's hole split and its nesting — [generators.md](generators.md))
  taxonomy.clj      cached genl / genlCx closures, each read twice over — `genls` / `specs` / `genl?` / `context-up` / `sees?` walk the edges a context sees, and `genls-global` / `specs-global` / `genl?-global` / `context-up-global` / `genlCx?-global` walk every active edge, spelled out because on an unrestricted KB the two return the same object (E17 allowlists the global callers); the equality partition (representative / equiv-class / deprecated?); maximal-common-descendant-contexts
  strength.clj      assumption strengths + defeat-class lattice (monotonic>default)
  kv.clj            KvBackend protocol + the one KvIndexStore over it: trie + context/functor/arg roots + rule predicate index + exception re-check index + term index; `index-layout-version`, the number that says which key shapes a build reads; answers the seven `family-*` methods over `index-families`, dispatching on the tag with a generated `case`, and stages a `family-apply!` batch op by op; owns the argument family outright — its three key shapes, the slot predicate sets that keep the predicate-agnostic reads answerable, and the canonicalization at both boundaries
  memory.clj        default backend: in-memory RecordStore + MemoryKvBackend, shared per space number
  dense_kv.clj      the :memory-dense index: IntPostings handle sets (sorted int[], promoted to RoaringBitmap past 128)
  dense_jtms.clj    the :tms :dense network: the same graph in bitmaps + primitive-keyed maps, behind jtms-protocol/Tms
  columnar.clj      the :memory-columnar index: a native int-token trie in parallel arrays — mutable, CSR-compactable by `compact!`; answers the `:trie` family methods natively and delegates every other family to its embedded `KvIndexStore`
  dense_roots.clj   its roots + rule/exception/term indexes as one packed-long-keyed fastutil map, over the same dictionary
  tokens.clj        the path-token ↔ int dictionary those interned edges decode through (in RAM; disk/tokens.clj is the durable one)
  disk/files.clj    on-disk substrate: append-only nippy-framed logs + fixed-width idx slots; torn-tail (found from lengths, decoding nothing) + crash-safe-compaction recovery
  disk/record_store.clj  DiskRecordStore: per-kind log/idx pairs, records paged from disk by positional reads, behind a bounded hot-record LRU
  disk/codec.clj    what a record looks like in a frame: fields positionally (so the type tag + field names are not rewritten into all 100M of them), optionally with the body as token ids; reads every shape it has ever written
  disk/tokens.clj   the durable token dictionary those id bodies decode through: append-only, ordered ahead of the records by `fsync` rather than fsynced per token
  disk/kv.clj       DiskKvBackend: the in-RAM index map durably behind a write-ahead log; compacts on a clean close, since opening it is a replay
  disk/index_snapshot.clj  the columnar index written once and mapped back: the CSR sections raw on disk, skeleton resident and leaf/root postings mmap'd, validated against the records and discarded to a reindex on any doubt
  disk/mmap.clj     the JDK 22+ `Arena` that maps an image's sections, so `close!` unmaps them; JDK 21 keeps the `MappedByteBuffer` path
  disk/lock.clj     single-writer exclusive FileLock per directory
  disk/durability.clj  fsync scheduler + JVM shutdown hook
  disk/backend.clj  the durable-store selection boundary: per-directory store sharing + open/close
  overlay/kv.clj    OverlayKv: a composite KvBackend — merged sets, delta counts and counters, per-member removal records; the one decorator that forks the whole KvIndexStore
  overlay/store.clj OverlayRecordStore: the record half — the id watermark that makes a low handle an override, tombstones, durable bookkeeping
  overlay/frozen.clj  the read-only mount: every read answered, every write refused, so base immutability is structural
  overlay/follow.clj  the weak registry of mounted forks and each fork's queue of base handle deltas, applied before its next read or write
  overlay/mount.clj   composing the two into a fork; which index implements `KvBackend` and can be forked at all, and where the bookkeeping lives; `fork-families`, the taxonomy probe's fork of an index's family backend
  overlay/rebase.clj  replacing a fork's base with a dump: the fork's writes read by content, the own half emptied, the dump imported into the base's stores, belief rebuilt, the writes asserted again ([overlay.md](overlay.md#replacing-the-base))
  summary.clj       the base-summary family: one digest sum per 1,024-handle block, the content end and the record count, folded as each record is written; `SummaryRecords` wraps a record store to fold them, and `walk` is the pass a mount falls back to when an index holds none ([overlay.md](overlay.md#a-base-changed-below-its-end))
  reasoning_image.clj  the reasoning image: a `:disk-snapshot` KB's network, taxonomy and recovery-filled atoms written beside the records, written with the records' fingerprint, the source identity and the belief policies, and installed on the next open in place of `recover` — or discarded whole on any mismatch ([storage.md](storage.md#the-reasoning-image))
  record_edit.clj   premise additions, premise removals and rule direction changes written to the records of a KB without belief — no check, no dependency sweep, no settle — and the sweep that follows the one rebuild settling any number of such batches ([storage.md](storage.md#editing-the-records-of-a-kb-without-belief))
  term_edit.clj     the batch a term operation runs: every stored premise using a term, restated with another term in its place or retracted, its NAT uses through their expressions and the metas naming it, as one `edit!`; `problems` is what `check-term-edit` answers ([api.md](api.md#contract-notes-term-operations))
  argtype_pass.clj  the argument-type pass over a stored KB as a resumable job: the owed record kept beside the records (what is drawn, the next fact, the facts set aside over their budget), commits at fact boundaries, a stop or cancel honoured between facts ([argtypes.md](argtypes.md#the-pass-over-a-stored-kb))
  oplog.clj         the operation log: each outermost public write recorded as the call that made it, with the clock, creator and dynamic bindings the call reads beyond its arguments; a frame fsynced before its operation runs (`:each`) or on the daemon's tick (`:tick`); a fault latch a failed append or fsync sets; the logged record store, which fsyncs an operation's frame before the operation writes a record older than the log and, in replay mode, checks each write against the record stored at its handle; and `replay!`, which runs a generation's frames through the write entry points
  seal.clj          seals, restores and opens for a `:disk-snapshot` or `:pg-snapshot` KB recording an operation log: a seal writes both images, `seal.nippy` and a new log generation; a restore installs the images against the seal's fingerprints and replays the log, or declines; `open!` is `open-kb` under `:oplog?`, restoring first and rebuilding from the records on a decline; a write made without the log retires the seal
  source_identity.clj  the digest of the engine definitions that derive belief: the top-level forms reachable from `open-kb`, `recover` and the `wiring` targets, within the closure of `recovery` and `vaelii.core` over `ns` requires, imports and quoted symbols, read as forms with comments, docstrings and reader positions removed, plus the jar names of the libraries that closure loads.  A reasoning image installs only under an equal digest ([storage.md](storage.md))
  jtms_protocol.clj    the Tms protocol alone (the representation boundary both networks sit behind) and `roles`, which assigns each of its 41 methods one of seven roles; in its own file so the rest of jtms.clj stays instrumentable under cloverage
  jtms.clj          the reference network (one atom, one persistent map) behind Tms: Justification (+strength; a rule informant is an implicit antecedent, `rests-on`); non-monotonic relabel; defeat; block; supersede; retract; sweep; and the public façade over the protocol
  journal.clj       the handle journal of a persistent map: the handles each update of the candidate index, or each flat-cache key the taxonomy's `:cache-moves` moves, which a reader reads since its last position instead of the whole index ([nmtms.md](nmtms.md#the-candidate-journal))
  resolution.clj    unify (occurs-checked) / type-aware match / matches-visible (belief-filtered) / prove (+ prove-from: bounded, resumable, and the *dead-end* sink abduction listens on)
  existence.clj     the existence-bounded classification of a predicate, a value's existence factors, the time meet, and the read filter a stored membership passes at the reader ([time.md](time.md#reading-a-membership-through-the-values-existence))
  except.clj        the `except` set a read asks: which handles a believed `except` hides from a reading context, with the meta-except cascade, read over the unfiltered ancestor set; and the read walk that applies the placed `defeat`s and `except`s at a reader ([exceptions.md](exceptions.md), [nmtms.md](nmtms.md#a-nogood-placed-as-a-conclusion))
  decide.clj        the nogood families: the family registry that runs every family's rows as one candidate index (`:nogood-candidates`), the candidates by context, the verdict a placement reads, and the reads at a reader that exempt a placement ([nmtms.md](nmtms.md#the-nogood-families))
  decide/tuple.clj  the self and converse family (`irreflexive`, `anti_symmetric`) and the tuple-mark family (`functional`, `functionalInArg`, `anti_transitive`, `asymmetric`), found from a stored tuple's own arguments, sharing the converse pairs
  decide/arity.clj  the arity family: a tuple whose length breaks the length a reader binds its functor to, and two `genl`-related predicates whose own lengths differ
  decide/argument.clj  the argument family: the stored facts held inert because an argument fails its declared argument type, and the queue of writes that can move a verdict
  decide/negation.clj  the negation family: a stored `(not B)` and a stored `B` whose contexts one reader sees
  decide/membership.clj  the membership families: two memberships one separation holds apart (`disjoint`), a membership beside a denial of a supertype of its type (`supertype`), and a membership under a cover's whole beside a denial of each part
  decide/related.clj  the declarations over related types: a `disjoint` over `genl`-related types, and a cover naming a part a `disjoint` separates from its whole
  decide/inherited.clj  the inherited family's rows: the clashes `discovery` installs with their vantages
  decide/region.clj  the network regions' row: a region `(contradicts …)` leaving the store queues its members for the next settle
  clashes.clj       what a reader reads of the clashes: the hard clashes and dilemmas of every placed nogood as reports with the declarations they convict through, and the disjointness clashes no single writer could see ([nmtms.md](nmtms.md#the-clash-reports))
  discovery.clj     the one nogood family a settle finds: the clashes argument preservation infers between a stored claim and a known-true claim nobody stored, each with its vantages, installed in the candidate index for the readers below them to decide, and the memo that carries a clash whose inputs did not move ([nmtms.md](nmtms.md#the-inherited-clash-memo))
  recheck.clj       which firings and recorded refusals of the queued `exceptWhen` rules a trigger can reach, a memory-only filter run before any level-6 query, and the blocked set after re-deciding them; a settle reads both once per pass ([exceptions.md](exceptions.md#narrowing-the-re-check-to-the-firings-a-trigger-can-reach))
  inference.clj     the second backward chainer: a frontier of whole conjunctions ordered by cost, rewritten one literal at a time into a rule's residual; every node a *canonicalized* conjunction with a namespace of its own (a rule is numbered past it, so the two are disjoint by construction and nothing needs renaming apart), `:answer-terms` pushed forward per rewrite so an answer reads out in the asker's names, the rewrite each node records in its parent's namespace so a walk up `:parent-id` replays the derivation, per-literal depth (which is also the termination condition), globally claimed keys, guards lifted into the node that asks them, the search tree left behind as a value.  `core/*query-engine*` routes to it; the default is :dfs
  tactics.clj       the node engine's search policy: one additive estimate (the plan's own per-literal cost, a size penalty, the rewriting allowance, the tree level) whose signs name a tactician; the child bias a productive node's children carry; the opt-in backchain estimate and the shape probe that picks a tactician without a caller.  Every tactician returns the same answer set — ordering is a cost decision
  abduce.clj        abduction: the scratch-context lifecycle, the abducibility check on what may be assumed, and the mint/re-prove loop over the dead ends `prove` reports
  wff.clj           well-formedness of genl / genlCx / disjoint / arg / the equality relations (symbols only, no rewriteOf cycle, `different` not assertible); stratification (no rule-graph cycle through negation)
  provers.clj       Prover protocol (est-bindings + cost tier + completeness) + fact/transitivity/disjointness/metadata/evaluable/quantity/NAF/aggregate/arg/belief-projection + the `ask` engine; the completeness contract and what may shadow what; exceptWhen evaluation + rule guards; `candidate-rules` and `parse-rule`, which the two backward chainers read.  **No member of it expands a rule**, so `ask` never opens a proof search. Nothing here is declared per predicate and the registry is unreachable from `predicates`: `applicable?` reads a goal's shape rather than a functor's name, `add-prover` registers with no declaration entry at all, and `sole-prover` answers the coordination question as a question about the KB. A prover's shape table stays with the prover; its enrolment is the declaration's ([predicates.md](predicates.md))
  integrity.clj     the bounded read-only `kb-integrity` aggregate, **below** `vaelii.core` and required by it: consumes `predall`'s focused internal per-declaration streams (the `predAllSpecified` pair, and `typeAllSpecified`'s classification requirement), the `rigidity-correspondence` census of each `functionCorrespondingPredicate` pair whose two sides are of different rigidity kinds, plus the definition prover's finite witness pass (`provers`) over the caller's ground candidate set, the `genl-arg-widening` declaration audit of predicate `genl` and `genlInverse` edges, the `not-under-thing` check of each candidate type's `genl` path to `thing`, the `implicit-genl` suggestion of each `genl` edge a visible cover forces on a candidate type that the closure misses, the `implicit-arity-class` suggestion of each exact-arity class a candidate predicate or function's kind and length force that it is not an instance of, the `undeclared-term` check of each candidate a visible sentence uses with no stated membership or arity, the `orthogonal-over-separation` census of each visible `orthogonal` that lifts a stated separation of its pair, the `rule-macro` census of the stored rules a declaration the engine implements states, the `undeclared-arity` census of the `genl` nodes with no declared arity, the `genl-arity-mismatch` census of the `genl` edges whose spec admits a length its genl does not, the `uncorresponded-function` census of the functions a held rule applies with no single correspondence, the `stranded-declaration` census of the argument declarations naming a position their predicate does not have, the `rule-clash` pairing of the stored rules whose conclusions would contradict each other if both fired, the `membership-fluent` audit of every binary fluent function with a filler (`fluent/membership-fluent-audit`), and three review-only ontology-engineering censuses: `twin-genls` (sibling types sharing one direct `genl` set), `derivable-stated-edge` (a stated `genl` or `disjoint` the taxonomy still holds without it) and `disjoint-could-be-partition` (a stated `disjoint` a known cover exhausts), and the review-only `missing-arg` census of every declared argument position no declaration types, `open-sibling-pair` census of the sibling type pairs `subsumption-reading` (the reading `disjointness-audit` reads too) gives no status, `undecided-relation-property` census of the binary predicates no relation property mark or its denial decides, `taxonomy-island` census of the edged types off the found root, and `rule-clash-review` pairs an inert rule or a stated exception accounts for; `quality` calls the taxonomy-island, stranded-declaration and rule-clash code for three of its readings; the public complete specified audit folds the same stream, so their findings remain equivalent without a monolithic call ([integrity.md](integrity.md))
  defining.clj      ordinary defining-context evidence from stored mentions and their usable support graph; excludes literal Quote, nested sentences, generated lifts and arity-class copies, and NAT bookkeeping, and reads a forced arity-class store in CxUniverse as a home only when no other leaf gives one; unclassified live support is explicit ([api.md](api.md))
  predall.clj       the predAll / predExists / predSpecified quantifier matrix's on-demand half, **below** `vaelii.core` and required by it: `specified-violations` (the *Specified* integrity audit — `{:status :audited :violations …}` naming the instances with no determinate, contract-satisfying filler, or a `{:status :gap …}` declaration-contract diagnostic; the filler contract derived from the predicate's slot typing over its constraining predicates) and `indeterminate-term?`, which delegates to the `provers` implementation the equality exemption reads, so an audit and a `different` cannot disagree about a term.  The audit reads through `provers/ask` with each goal prepared as the public read prepares it (`quasiquote/prepare-goal-for-read`), so `vaelii.core`'s two audit entry points are thin downward delegations rather than a layering inversion.  The *Instance* cells are `core.txt` rule generators and the *Exists* cells inert records — neither needs code here (docs/predall.md)
  fluent.clj        the fluent-lane audits, **below** `vaelii.core` and required by it: `functional-at-instant-violations` reports a moment where two fluent values of one subject hold — a merge for two symbols, a contradiction for two numbers — the fluent-lane counterpart of the bare `functional` closure, read on demand because the overlap follows from the clipping closure, with `all-functional-at-instant-violations` the whole-KB sweep over every declaration; `membership-fluent-violations` reports a moment where one subject holds two types a declaration separates, carried as membership fluents `(f subject type)`, with `all-membership-fluent-violations` the sweep over every binary fluent function with a filler.  The filler reads (`initiates`, `initially`) run through `res/matches-visible` in `resolution.clj`; the moment reads (`time_point`, `instantBefore`, `happens`) run through `quasiquote/ask-prepared`, and the one rule read, `holdsAt`, runs the node engine `inference/solutions` at a bounded depth, so `vaelii.core`'s four entry points are thin downward delegations rather than a layering inversion (docs/time.md, docs/equality.md)
  budget.clj        resource-bounded / anytime: bound a lazy answer stream (:max-ms/:max-results), the partial-result contract, the resumable tail; the work meter (:max-work/:max-ms) `kb-integrity` runs under, which prover dispatch, prover answers and audit rows spend against
  plan.clj          conjunctive query planning: selectivity cost model + sideways information passing, with the cartesian factors (literals sharing no variable with the rest, and matching more than once, so they multiply it) held to the back on structure rather than on an estimate
  literal_cache.clj per-KB cache of matches-visible answers, keyed by the α-renamed (repetition-preserving) literal + context + retrieval strategy, recorded with the change clock; stores only what ran dry, so a bounded run leaves no prefix behind
  observe.clj       leaf extension point (no require cycle): store add/remove hooks an incremental matcher installs into, and the coarse change clock a resident derived structure records beside its value — plus `*held-values*`, which holds one fixpoint step's reads fixed
  opts.clj          a third leaf with no requires but `clojure.string`: the option-map entry point every public entry point that takes trailing options runs through — a key outside the key set and a non-map `opts` both refused as `:unknown-option`, with the per-entry-point sentence saying what taking the default in silence would have cost *there*.  One shape at every such entry point, because an option nothing reads is not a missing option but a run at a setting nobody chose
  caches.clj        the other leaf with no requires at all: the register every cache-holding namespace declares itself in at load, and the one read over it — entries, bound, unit, hit rate, and separately what the entries are about and what the counters are.  A cache in a namespace this process never loaded has no row rather than a row of zeroes
  graph.clj         a leaf with no requires: reachable set, strongly connected components and a parent-recording breadth-first walk over a caller-supplied neighbour fn, which fixes the visiting order
  feed.clj          the same extension point one altitude up, for **belief** rather than storage: the KB's listener registry, the region a settle accumulates for them, the reentrancy claim that keeps listeners from nesting, and the two dynamics a preview and a teardown suppress it with.  `core` installs the renderer; a KB nobody watches pays one deref (docs/feed.md)
  wiring.clj        the other leaf extension point, and the whole inventory of it: the five targets reached *up* the layering — four genuine mutual recursion (the assert path for `nat`, `skolem`, `quasiquote` and `chain`, the prover registry for `resolution`, `inherit`'s second-route walks for `except`, the operation-log replay table for `oplog`) and the teardown entry point `retract-sentex` (for `asp.solve-context`, while the teardown orchestration stays core-private) — and the `*defer-settle?*` flag both sides of the assert recursion read.  A namespace that merely sits above `vaelii.core` calls back down to it directly instead (`io.import` through `recovery`, `predall` through `provers`), so no layering inversion is written here.  Each entry, and why the set is collected here instead of left at the call sites, is "The layering" at the foot of this file
  vantage.clj       CxInference: which readers can answer a goal, and the two ways of working that out — the reader fan (reference) and post-hoc placement, which must agree
  violations.clj    the dropped-conclusion ledger, below its two writers: the chainer files a conclusion it refused, the prover registry an aggregate's numeric error, and the chainer is built *on* the registry — so the ledger reads neither and both reach down to it.  A report, not a throw: it is written from inside a fixpoint that must not abort
  quality.clj       the seven readings about the **knowledge** rather than the engine — unfired rules (off the JTMS adjacency that already exists for retraction, never a scan of the justifications), extent skew, SCC-condensed chain depth over the rule graph, taxonomy coverage, the argument-constraint census, and the two rule-hygiene readings that pair the rules against each other (which rules another already covers, which pairs would contradict each other if both fired) — plus the Markdown emitter over the map it returns.  Taxonomy coverage, the argument-constraint census and the clash pairing are `integrity`'s code, called over the whole KB, and the subsumption reading pairs `integrity`'s rule rows.  No reading here fails a build ([quality.md](quality.md))
  profile.clj       the workload instrument: seven tallies behind one atom that is nil when off — the structure of every retrieval decision and the access path it took, every index read by family, every trie walk's node probes, the three widths of a set-algebra sift, every record fetch by kind, and what one assert wrote and one retraction unwrote per family.  Off, each interface is a deref and a `nil?` check ([profile.md](profile.md))
  settle_phases.clj the belief instrument beside `profile.clj`, its wall-clock twin: one atom that is nil when off, charging each settle's self-time to the four cost centres — the belief fixpoint (`relabel`/`add-justification`), nogood discovery, resolution, and generative chaining — so a bulk settle's split can be read off.  A self-time model, so a nested centre carves out of its parent and the centres sum to the whole.  Off, `with-phase` is a deref and a `nil?` check ([nmtms.md](nmtms.md))
  skolem.clj        head existentials: the deterministic `(SkolemFn <rule-digest> <i> <frontier…>)` witness a rule head `(exists ?y C)` fires to, reified through `nat`, called from the assert path and the forward chainer ([skolem.md](skolem.md))
  rete.clj          opt-in TREAT alpha network: RAM alpha memories indexed by arg value; the `chain/*matcher*` swap
  levels.clj        the lookup-to-query stack: 8 levels raw-index → backchaining (`level-table`); lookup / escalate / explain, which `core/explain-levels` fronts
  qcn.clj           generic qualitative-constraint-network path consistency: the relation algebra is a parameter, the network is a value (no KB, no belief); PC-2 arc queue + the naive sweep it is proven against, the warm start that closes a narrowing off the previous answer, support-carrying derivation, bitmask relation sets over a flat long array
  qcn_kb.clj        the other half of that boundary, written once for every algebra: a calculus {:name :algebra :denotation :narrowing}, the belief-filtered reader (positive AND negative facts) plus the optional second reader a narrowing is, the resident network + the two passes held in front of their content keys, the five goal shapes, entailment and refutation, the CalculusProver, and the unsatisfiable components of a network, a component read alone off its nodes' argument index where the calculus has no narrowing
  space.clj         RCC-8 over it: the 8 base + 6 derived region predicates, the composition table, and the opt-in entailment prover
  projection.clj    the algebra of nine relations that are two independent coordinates on two axes: the 1-D point tables, and the constructor that derives universe, identity, composition and converse from one projection table — refusing one that is not a bijection onto all nine pairs, since a gap composes to nil and a repeat is silently dropped by the inverse
  orientation.clj   cardinal direction over it: the 9 base + 4 derived direction predicates, composition COMPUTED by `projection` from an east-west and a north-south axis, same opt-in prover shape
  relative.clj      relative direction over it: 9 base + 4 derived, the same `projection` algebra over a left-right and a front-back axis; ternary in the literature, binary here because a CONTEXT is the frame of reference
  distance.clj      qualitative distance over it: 7 ordered classes tiling [0,∞), composition computed by the triangle inequality over the class bounds (exact, not merely sound); converse is identity, distance being symmetric
  interval.clj      Allen's interval algebra over it: the 13 base + 7 derived interval predicates, the transcribed 13×13 table (re-derived from endpoint inequalities by its test), same opt-in prover shape — and the one calculus with a KB NARROWING, `stp`'s metric closure and the point network's endpoint orderings read back as interval constraints, which is why this namespace requires `stp` and `point` and not the reverse
  point.clj         the point algebra over it: 3 base + 3 derived relations between instants, prefixed (`instantBefore`) because before/after are Allen's; its nodes include a thing's six point terms and calendar moments, and `includesInstant` is read off it
  timepoint.clj     the six point terms of a temporal thing (StartFn … LatestEndFn), and the point network's two readings: the order the terms fix among themselves — a thing's points around its start and end, calendar moments by their fields — as its node-set narrowing, and a symbol thing's moment equalities and extent as its KB-reading one
  point_order.clj   the order over time points the slice ordering reads: the ≤ and < links stated facts and the point terms give, and a walk from both ends deciding one comparison, with calendar moments compared by their fields and no link; `TightestStartBoundProver`, the opt-in `tightestStartBoundOf` reader over it
  time_extents.clj  the persistent index of literal times by their bounds: which held times contain a given one, which lie in it, and the nearest of each, found without visiting the rest; `taxonomy` holds one per argument position and orders time slices by it with no `genlCx` edge stored ([taxonomy.md](taxonomy.md#the-index-of-literal-times))
  interval_signature.clj  the Allen interval relations as endpoint orderings, their predicate denotations and the four endpoint pairs an interval pair is decided by — pure data required by `stp` and `point-order`, read through `stp`'s aliases by `point`, `interval`, `calendar` and `duration` ([stp.md](stp.md))
  scenario.clj      one consistent base relation per pair, by fewest-possibilities-first backtracking — generic over every calculus, lazy (the count is exponential), deterministic (every tie breaks on content)
  duration.clj      the quantitative half: totalDuration / overlapDuration computed over stored (length I M) facts, on [lo hi] bounds, rendered as a point or an interval measure
  stp.clj           metric time, and NOT a relation algebra: bounds lo ≤ t(j)−t(i) ≤ hi closed by all-pairs shortest paths, unsatisfiable on a negative cycle; startOf/endOf bridge the numbers onto Allen's intervals — the narrowing `interval` reads, carrying the constraints behind each pair — and sharpen an overlap into a figure
  calendar.clj      the clock behind the calendar constructors: a term's half-open [start end) read off its fields, `startOf`/`endOf` answered with an `(InstantFn Y M D h m s)` moment nothing stores, and the Allen relation between two calendar terms classified straight from the bounds rather than through a network
  sign.clj          sign arithmetic over quantities with no figure attached: three values, three declared relations (sum / difference / product), the one ambiguous addition entry and the greaterInMagnitudeThan that resolves it, a derivativeOf edge making a trend the sign of a rate, and a greatest fixpoint over sets of possible signs carrying the facts behind each narrowing
  network_regions.clj  the conflicted regions of every temporal, qualitative and sign network: what a settle moved, read per touched component, placed as one `(contradicts …)` per region with its ledger entry, and the region a `try-assert` refuses ([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on))
  solve.clj         Solver protocol + Program + deterministic local-solver stub (the ASP boundary)
  asp/aspif.clj     pure ASPIF emitter (a program is a seq of plain maps) — the rule, minimize and output lines the engine's programs are built from, and no more: a statement type arrives with the caller that wants it, since an encoder nothing calls is text generation no test has ever run
  asp/atoms.clj     bidirectional atom-id table; labels are what a solver echoes back
  asp/clasp.clj     clasp subprocess backend: ASPIF on stdin, JSON out
  asp/clingo.clj    in-process libclingo through raw JNA — no JNI, no bindings
  asp/solver.clj    backend selector; lazy-resolves clingo so JNA stays optional
  asp/edge.clj      Program → ASPIF and back: the real edge solver
  asp/label.clj     brave/cautious classification (forced vs arbitrary); labeling contexts — reads through settle / jtms and writes through wiring, reached by imperative's do/ dispatch
  asp/prover.clj    the (bravely S) / (cautiously S) query prover: a brave/cautious read of the current dilemmas, opt-in via add-reasoner :brave-cautious, answered as a pure read that commits nothing — not assertible, and forward-chain-inert since it carries no support
  imperative.clj    the do/ imperative dispatch (do/labeling|label|classify): the one non-fact/non-rule shape `assert` takes, routed to asp.* labeling by lazy resolve
  io/frames.clj     the chunked nippy framing under both the dump and the snapshot: `[int32 length][compressed chunk]`, each chunk an independent compressed stream so the writer holds one chunk and the reader thaws one — constant memory both ways.  The one home for it, so the dump writer, the dump reader and the sink share a copy instead of three.  An independent compressed stream means an encoder per chunk, so `:xz` takes an LZMA2 dictionary sized to a chunk (`xz-dict-bytes`) rather than the preset's, for the same bytes at a quarter of the working set
  io/thaw.clj       the class-name check on every nippy thaw the engine runs over a file: nippy's record and deftype readers resolve a class name a *frame* states and build from it, and its `Serializable` reader is held to an allowlist in a dynamic var a host may widen — so all three are held to one allowlist here, which is empty, because a dump frame is a field map and a log frame a positional vector.  `check-encodable` probes a leaf through the same thaw, so the public entry point and the readers hold one opinion ([storage.md](storage.md))
  io/text.clj       the text KB format — one Cx<Name>.txt per context, one s-expression per sentence — read and written: `write-kb!` (premises and inert sentexes, content-ordered, no handles), `read-forms` / `entries` / `load-entries!` (one order-insensitive pass, context topology first), and `peel-form`, which peels `(set/monotonic S)` and `(set/inert S)` around a whole form through `sx/form-peel`, the reading `assert` shares for `set/monotonic`
  io/shipped.clj    the shipped ontology on the classpath: resource-files / layer-files / layer-contexts (discovery of kb/*.txt, from a directory or a jar) and `shipped-term?`, the terms its files name, which the term operations refuse to change
  io/digest.clj     the content digest: a SHA-256 over a sentex's context, sign and canonical sentence in a closed byte encoding, a named handle digesting as its record; a checksum a delta carries per reference, never an index key
  io/export.clj     write a KB out as a portable dump: field-map frames (never a frozen record), chunked streams (`io/frames`), meta.edn written last as the completion marker; `:records+index` writes the index too, sourcing the `[key value]` projection from `io/snapshot` (`index-frames`) so a dump's index and a standalone image are one format
  io/import.clj     read one back — our own dialect natively and at the handles the dump gave (a foreign one is remapped, since re-canonicalizing can collapse two of its forms onto one record), a foreign one through the interface below; the dumped index is replayed only when handles are preserved and the layout+records core (`snapshot/index-mismatch`, shared with the image) checks out, else rebuilt with the reason said out loud
  io/fingerprint.clj  what makes a dumped index and its records provably the same KB: a commutative sum of per-record hashes over exactly what the index is a function of, accumulated in the storing pass rather than by a second walk
  io/snapshot.clj   a **snapshot** of the derived index and the two-op sink it is written through: `SnapshotSink` streams a named section and commits a manifest-last, `SnapshotSource` reads them back; a `file-sink`/`file-source` over `io/frames` and a `memory-medium` that is both.  `decision` is the validate-or-discard lifted from `disk/index_snapshot.clj` — one reason per mismatch class, any doubt discards the whole image and the caller rebuilds.  Holds the `[key value]` projection and the layout+records validity core that the dump above now shares ([storage.md](storage.md))
  foreign.clj       THE EXTENSION POINT for the formats we read and do not write, and the whole of them here: no reader ships in this tree, and a plugin declares `kind -> reader var` in one edn resource on the classpath, resolved by `requiring-resolve` so no compile-time reference to one exists ([foreign.md](foreign.md))

src/vaelii/browser/
                      AN APP, not the engine: the KB browser behind vaelii.web, built on
                      vaelii.core and requiring nothing under impl/; it requires host/ peers
                      (the guard, the editor's line format, the loaders, and the daemon's
                      op table and client) ([web.md](web.md))
  reload.clj        the development source reloader: the changed files under `src` and their
                    loaded dependents, before each request, skipping a held namespace ([web.md](web.md))
  web.clj           reitit-ring browser: ontology / term / sentex / justification / knowledge-base pages
  access.clj        the local-or-remote read path: re-exports the slice of vaelii.core the
                    browser reads, and answers each through vaelii.core in-process or
                    through the daemon client, so the browser runs against either
  catalog.clj       the KB catalog: sources (shipped / generated / corpus / dump / on-disk store, found on a search path), the background load with progress + cancel, and which loaded KB is active ([catalog.md](catalog.md))
  backup.clj        a `:pg-snapshot` store backed up from its `/kbs` card: sealed, its directory cloned and its Postgres schema dumped with `pg_dump`, as one state, beside the store ([web.md](web.md#backing-up-a-store-kept-in-postgres))
  jobs.clj          the registry every long operation runs in — a load, an export, a chaining run: one status vocabulary, one progress reading, one cancel, and the claim that only one job writes at a time ([web.md](web.md))
  inflight.clj      page loads that read long: answered with a waiting page past `vaelii.browser.detach-ms` while the read goes on, a second load of the same page joining the first, and the reads running listed on `/jobs` ([web.md](web.md))
  removed.clj       the last 50 sentexes the browser removed from each KB, by KB name, in an EDN file per KB outside the store, for `/removed` to put back ([web.md](web.md))
  sandbox.clj       a scratch context per browser session, below CxWell: sees what CxWell sees, nothing shipped sees it; created on the first write, discarded whole
  examples.clj      the worked examples `/reasoning` renders: a table of questions, each naming the stored sentexes it reasons from and what the ontology should answer, plus the one fn that runs one
  svg.clj           the concept graph's drawing layer: a node, an edge, an arrowhead, and the arithmetic for a row / column / ring — pure, no KB, no graph library

src/vaelii/host/
                      ABOVE core: the daemon, CLI, loaders and guard that drive a KB
                      through vaelii.core and reach into the engine; private, fronted by
                      four of the five thin entry points, reached by no engine namespace
  serve.clj         headless EDN-over-HTTP daemon over vaelii.core: {:op :args}, allowlisted ops, single writer, sentex→map on the wire ([operations.md](operations.md))
  cli.clj           command-line driver: lein cli <cmd> … — the 26 words in `command-table` (assert / assert-rule / match / query / ask / prove / why / why-not / describe / retract / load / export / diff / run / repl …); --dir disk, --starter schema, --format text a text KB
  client.clj        thin java.net.http client for the daemon (zero-dep), conn threaded explicitly — the network mirror of the explicit-kb API
  run.clj           the run file (`.vae`): KB forms plus `#base` / `#context` / `#include` / `#show` / `#truth` directives, read into the entries a load asserts and the reads in file order; `run-in` asserts them and answers the reads over the base `base-kb` restores from its dump ([operations.md](operations.md#run-files))
  subscribe.clj     the change feed with a cursor where the in-process one has a callback: the daemon's per-handler subscription registry, one bounded ring apiece, the lag count a reader that fell off it is told, and the park a long poll waits in — outside the write monitor, which is the whole constraint (docs/feed.md)
  starter.clj       schema-only common-sense KB: loads every kb/ file on start (the upper layer into CxUniverse, then the middle contexts), then the type→unary_predicate batch for a type no file declares
  sync.clj          sync! (or sync-each!, one reported change at a time): bring a loaded KB's shipped contexts (CxUniverse, kb/middle) to what this engine's starter produces, retracting what it no longer ships; CxUniverse's premises are locked to the upper files, every genlCx edge excepted; write-back!: edit the shipped files to state what a KB's exact contexts gained and lost ([catalog.md](catalog.md#a-loaded-kb-states-this-engines-shipped-contexts))
  seed.clj          the shipped ontology's files read and loaded: read-sentences / load-context / release-renames; which files a layer holds is io/shipped.clj, the format itself, reader and writer both, io/text.clj
  core_context.clj  the upper layer: loads every kb/upper/ file into CxUniverse, core.txt first; the vocabulary documented via comment sentexes, read back with comment-of
  lines.clj         the browser editor's line format: a stored sentex as the sentence its author would type back in, a rule's `set/*` wrappers spelled off its record ([web.md](web.md))
  guard.clj         the HTTP guards both servers hold to: the Host allowlist that closes DNS rebinding (the bind interface decides; VAELII_ALLOWED_HOSTS overrides), the Origin/Referer same-origin check on writes and the EDN content-type preflight it leans on, the daemon's bearer token (VAELII_API_TOKEN) read in one place for both ends, the per-principal token table (VAELII_TOKEN_TABLE) and its grant lookup, and the request-body ceiling (VAELII_MAX_BODY_BYTES, 16 MiB) both servers share
  io/generate.clj   synthesize a KB from numbers (types/individuals/rules, a fwd/backward mix, a seed): deterministic, stratified, Zipf-skewed — the form a measurement needs
```

The **operational surface** (`serve` / `cli` / `client`, alongside the `web` browser)
drives a KB through `vaelii.core` alone — a shell CLI, a headless EDN-over-HTTP daemon
that is the single writer, and a thin client threading an explicit connection handle.
See [operations.md](operations.md).

The children's fables and the story-understanding ontology are **test-world** content
(`test/vaelii/world.clj` + `world_fables.clj` + `world_narrative.clj`), below
CxWell — contingent data, not shipped schema.

```
resources/
  kb/upper/*.txt    the upper layer, all loaded into CxUniverse (core.txt the vocabulary); kb/middle/*.txt (theories) — the shipped schema, term-centric text (vaelii.host.seed)
  kb/koinii/*.txt   CxRegistry + CxSpeechActs + CxDisputes, the app's own seed contexts — vaelii.koinii.identity loads them (CxDisputes with each of the other two, and on vaelii.koinii.dispute's first mark into a KB holding neither); the starter does not
  public/          the browser's static assets: vaelii.css (served at /vaelii.css), htmx.min.js, vaelii.js, the favicons, logo.svg, and font/ with Vaelii Mono, Atkinson Hyperlegible Next and their licenses
```

## Not glossed above

The map covers 175 of the 202 namespaces under `src/`. The other 27 are listed here by
name rather than left out, and the two lists together are every one of them — `lein
lint`'s **E18** fails on a file in neither and on a count that disagrees with them, so
the number above stays a measurement. Named here: the engine's write path (`integrate`,
`special`, `checks`, `chain`, `settle`), the store boundary (`kb`, `reindex`, and
`recovery`, which rebuilds the JTMS and the taxonomy from a store — the code behind
`vaelii.core/recover`, sitting below `vaelii.core` so the dump importer reaches it too),
the term layer (`nat`, `nat-read` — the read-mode reify and the `natFormula` lookups,
below `provers` so the belief projection reifies in the agent's context — `rewrite`,
`inherit`, `gloss`, `spec`, plus `quasiquote`, the metalinguistic constructor a firing
builds a mentioned sentence with,
[argtypes.md](argtypes.md)), the two structural `genlCx` producers that read a context
NAT's own arguments — `context-nat` and, for the calendar dimension, `datetime`
([context-nat.md](context-nat.md)) — `nat-maintenance`, which sequences the reified-NAT
reconciliation the assert path owes and the orphan sweep the teardown owes
([nat.md](nat.md)), `modal`, which asks what an agent believes from
inside that agent's own context over the lattice already there
([belief.md](belief.md)), `handle-set`, the live-handle set `sentex-ids` and its two
siblings hand back at a scale where the structure of that set is itself the cost,
the table
saying which of the engine's own vocabulary anything reads (`vocabulary`), the two
process-wide dials — `config` (every environment variable and system property, read once
and refused by name at `open-kb`, [operations.md](operations.md)) and `logging` (the
level dial, which installs no backend unless asked) — `progress`, the progress lines
a long loop logs ([operations.md](operations.md#progress-lines)), and `call-cap`, the
per-KB counts of named expensive calls that the test run holds each to its cap:

```
impl/assert_entry.clj  impl/call_cap.clj  impl/chain.clj  impl/checks.clj  impl/config.clj
impl/context_nat.clj
impl/datetime.clj  host/gloss.clj  impl/handle_set.clj  impl/inherit.clj  impl/integrate.clj  impl/kb.clj
impl/logging.clj  impl/modal.clj  impl/nat.clj  impl/nat_maintenance.clj  impl/nat_read.clj
impl/progress.clj
impl/quasiquote.clj  impl/recovery.clj
impl/reindex.clj
impl/rewrite.clj  impl/settle.clj  impl/spec.clj  impl/special.clj
impl/vocabulary.clj
impl/asp/solve_context.clj
```

## The layering

Every edge in the engine is a static `require`, and the compiler checks all of them. They
run one way:

```
predicates <- kb <- checks <- special <- integrate <- chain <- settle <- vaelii.core
```

`predicates` is at the bottom because it requires nothing: it is what each term of the
engine's own grammar *says*, and the layers that need that answer — `taxonomy`, `wff`,
`checks`, `provers` — are all below the layer that holds the arms acting on it.
`special/entries` joins the two and refuses a disagreement at namespace load.

Five targets are reached the other way, and live in `impl/wiring.clj` rather than at the
call site that needs them ([why they live here](defenses.md#the-recursion-calls-live-in-wiringclj-not-at-the-call-sites)).
The first four are genuine mutual recursion — the cycle is in the *behaviour*, and no code
motion removes it.

- **`assert-sentence`** — the full assertion path, called from `impl/nat.clj` (a reified
  NAT stores its `(natFormula K E)` map and its materialized types), `impl/skolem.clj` (a
  firing mints its witness), `impl/quasiquote.clj` (the four marks quasiquotation runs on)
  and `impl/chain.clj` (a premise re-asserted under the spelling a predicate declaration
  folds it to). `impl/asp/label.clj` and `impl/asp/solve_context.clj` call it outside
  chaining to store a labeling, for the reason `retract-sentex` gives below. Storing is a
  *whole* assert — naming, the definitional checks, the index, chaining, settle — so the
  write path runs chaining, and chaining calls back to mint a constant
  ([skolem.md](skolem.md)).
- **`solve-goal`** — the prover registry, called from `impl/resolution.clj` to discharge a
  deferred antecedent (`different` / `evaluate` / `unknown`). Backward chaining is a leaf
  the registry dispatches to, and `unknown` runs the registry back over its own argument,
  so negation-as-failure is mutually recursive with the chainer that asked for it
  ([naf.md](naf.md)).
- **`route-reach`** / **`firing-goals`** / **`goal-reach`** — `impl/inherit.clj`'s
  second-route walks (`inherit/second-route`), called from `impl/except.clj` when the read
  walk asks whether a reader reaches a preserved claim's path or a rule firing's goals
  another way. `inherit` requires `except`, and the claim walk matches facts through
  `res/matches-visible`, which reads the excepts back through `except`'s read walk, so the
  two walks are mutually recursive ([nmtms.md](nmtms.md)).
- **`replay-op`** — `vaelii.core`'s operation-log replay table (`replay-dispatch`), called
  from `impl/oplog.clj`. `vaelii.core/open-kb` opens a sealed store through `impl/seal.clj`,
  which replays the logged frames, and each frame runs the `vaelii.core` write entry point
  that recorded it ([storage.md](storage.md#the-operation-log)).
- **`retract-sentex`** — the teardown entry point, called from `impl/asp/solve_context.clj`
  to retract a labeling artifact. This is **not** a behavioural cycle: the teardown
  orchestration (`retract-storage!`, the settle, the orphan and meta sweeps) is core-private
  and has not been extracted below `vaelii.core`, so a below-core caller reaches it up here
  for now. Extracting that orchestration below core would let the call point downward like
  the audits below, and is the only reason this entry exists.

A namespace that merely sits *above* `vaelii.core` and consumes its public API is **not**
written here — a call that can point downward is made to point downward, so the require
graph stays acyclic without a `delay`. Two such calls point downward:
`impl/io/import.clj` recovers a freshly loaded dump through `impl/recovery.clj` (the code
behind `vaelii.core/recover`, below `vaelii.core`), and `impl/predall.clj` runs the
`predAllSpecified` audit through `impl/provers.clj` with each goal prepared by
`quasiquote/prepare-goal-for-read`. `impl/fluent.clj` runs the `functional_at_instant` and
membership-fluent audits the same way: its moment reads (`time_point`, `instantBefore`,
`happens`) go through `impl/provers.clj`, its filler reads (`initiates`, `initially`)
through `res/matches-visible` in `impl/resolution.clj`, and the one rule read it needs —
`holdsAt`, which the registry does not expand — runs the node engine `impl/inference.clj`
at a bounded depth, the below-`vaelii.core` form of `vaelii.core/query`. `impl/integrity.clj` composes the `predall` audit with the definition
pass in `impl/provers.clj`, so it sits below both of them. All four sit below `vaelii.core`,
which requires them, and `vaelii.core/import!` / `specified-violations` /
`functional-at-instant-violations` / `membership-fluent-violations` / `kb-integrity` are
thin downward delegations.

- **`subsumption-statuses`** / **`subsumption-status`** / **`disjointness-audit`** — the
  genl-hierarchy audit family, all in `vaelii.core` with no delegation.
  `subsumption-statuses` returns the full set of applicable relationships for one pair
  (a singleton when consistent, multiple when contradictory, empty when unknown);
  `subsumption-status` wraps it as a single keyword (`:inconsistent` for contradictions,
  `:unknown` for empty); `disjointness-audit` sweeps every unordered pair of types.

`lein lint`'s **E8** fails a literal `requiring-resolve` anywhere else under `src/`,
excepting the keyword-dispatch registries it names. **E19** holds this file's inventory to
those five targets, so a sixth `requiring-resolve` fails the lint instead of being added
beside them — a new inversion is relocated below `vaelii.core`, not collected here. **E20**
fails a top-level call that installs a function into another namespace's slot (an
`install…!` or `set-…-fn!` call, or a `reset!` / `alter-var-root` of another namespace's
var), the form an up-call takes when it avoids `requiring-resolve`. A per-namespace
registry such as `caches/register-derived` is not such a slot: each registrant owns the
state it registers.

Each entry is a `delay`, so the resolve and the `require` behind it are paid once, on
first use. A delay rather than a dynamic var bound per call, because the var it caches has
to stay invokable from inside a lazy seq — `resolution/prove-seq` yields one solution per
pull, and a thread binding would be long gone by the time the seq is realized.
