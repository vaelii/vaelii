# Glossary

- **Covers:** the definition of every term the docs and code use, one entry per term,
  tagged by subsystem.
- **Not here:** the per-subsystem map of which doc covers what → [README.md](README.md); the
  naming rules a spelling is checked against → [naming.md](naming.md).
- **Assumes:** nothing — this is where the vocabulary the other pages assume is defined.
  The shape those terms fit together into is [README.md](README.md)'s one-paragraph model.

Terms used across the vaelii docs and code. When a term has both an English and
a KB-symbol meaning, both are covered.

Each entry is tagged with its subsystem:
![kb](../.github/badges/cat-kb.svg) knowledge representation & ontology ·
![inference](../.github/badges/cat-inference.svg) query & rules ·
![tms](../.github/badges/cat-tms.svg) truth maintenance ·
![asp](../.github/badges/cat-asp.svg) ASP & contradiction solving ·
![qr](../.github/badges/cat-qr.svg) qualitative reasoning ·
![backend](../.github/badges/cat-backend.svg) storage & indexes.

## A

**`abducible_predicate`** ![kb](../.github/badges/cat-kb.svg): The grant that
makes a `(P …)` assumable by `abduce`, and the only thing that does — a
belief-following taxonomy prop like `transitive`, but read from the asking
context's `genlCx` ancestor set rather than universally, because abducibility is a
policy of
the context granting it. See [abduction.md](abduction.md).

**Abduction** ![inference](../.github/badges/cat-inference.svg): `abduce` —
what would have to be true for a goal to be provable. Runs the DFS backward
chainer, observes the subgoals it could neither match nor expand
(`res/*dead-end*`), and mints the ones the abducibility check admits as `:default`
premises in a scratch context hung below the asking context.  A dead end on an
ungranted predicate also offers its granted `genl` specs over the same arguments.
An ignored call leaves the KB as it found it and every answer names its
assumptions. See [abduction.md](abduction.md).

**Agenda** ![inference](../.github/badges/cat-inference.svg): The work a search or a
chaining run has queued and not yet done. The node engine's agenda is a frontier, a node
registry and a claimed-key set, and a budgeted run stops between node expansions holding
it instead of a continuation closure. See [anytime.md](anytime.md).

**Aggregation** ![inference](../.github/badges/cat-inference.svg): The five
query operators `agg/count` / `agg/sum` / `agg/min` / `agg/max` / `agg/avg` —
namespaced like `set/*Rule`, the bare words being ordinary vocabulary.
`(agg/count ?n ?v Body)` binds `?n` to a
reduction over the distinct `?v` satisfying `Body`, evaluated at level 6. `?v`
is projected out, one answer or none, nothing stored. A conjunctive `Body` is **joined**,
its conjuncts sharing `?v` — so *how many of Bob's children are
asleep* is one witness satisfying both. In a rule antecedent the
aggregate runs once per binding the generators supply, which is where GROUP BY
comes from. See [aggregate.md](aggregate.md).

**Allen's interval algebra** ![qr](../.github/badges/cat-qr.svg): The calculus
of 13 base relations between two stretches of time — `before`, `meets`,
`overlaps`, `starts`, `during`, `finishes`, `equal` and the six converses.
`vaelii.impl.interval`, registered as `:allen`. See [time.md](time.md).

**`and`** ![kb](../.github/badges/cat-kb.svg): The conjunction connective.
`(and S1 S2 …)` holds when every conjunct holds; in an antecedent it is
canonicalized into the rule's antecedent vector rather than stored as data,
and in a *consequent* it is polycanonicalized into one rule per conjunct. See
[canonicalization.md](canonicalization.md).

**Antecedent** ![kb](../.github/badges/cat-kb.svg): The premise side of a rule
sentex, stored as a vector of literals. Empty for a fact. Canonically ordered
and variable-renamed so rules identical up to antecedent order dedup to one
handle. A written `or` never reaches the vector: the rule is polycanonicalized
into one per alternative first. See [inference.md](inference.md).

**Anytime inference** ![inference](../.github/badges/cat-inference.svg):
Resource-bounded query (`ask-within` / `prove-within` / `resume`): realize a
lazy answer stream under a budget (`:max-ms` / `:max-results` / `:max-cost` /
`:max-depth` / `:max-term-growth`) and report whether it ran to `:complete` or was cut
short. The
unrealized tail is the resumable continuation. See [anytime.md](anytime.md).

**Application-argument index** ![backend](../.github/badges/cat-backend.svg): The IndexStore
count trie `:application-argument` that files each stored fact under `[f pos t]` for each
symbol `t` at argument `pos` of an application of `f` the fact uses, with the symbols at
each position listed under `[:application-symbols [f pos]]`. A read takes one position's
symbols.
See [indexing.md](indexing.md#the-application-arguments).

**`arg`** ![kb](../.github/badges/cat-kb.svg): An argument-type declaration.
`(arg pred n type)` requires the *n*-th argument of every `pred` fact to have
a type whose genl closure reaches `type`. Open-world and context-scoped. See
[taxonomy.md](taxonomy.md). `interArg` is the **conditional** form —
`(interArg pred n T m U)` requires argument *m* to be a `U` only when argument *n* is
a `T` — and it reads open-world in *both* directions at once: an unestablished trigger
leaves it dormant, an unreachable target convicts. `(interArgEqual pred n v m U)` conditions argument *m*
on argument *n* being the value `v`, a number, string, keyword, boolean or character.
See [argtypes.md](argtypes.md).

**Arity vocabulary** ![kb](../.github/badges/cat-kb.svg): `bounded_arity` and
`unbounded_arity` partition `relation` into two argument policies, and `fixed_arity` is
below `bounded_arity`. Unsuffixed `unary`,
`binary` and `ternary` are the exact relation classes, each with predicate and function
specializations. `arity` states one exact relation arity and derives its exact
relation-wide class; `arityMin` states an unbounded relation's lower bound. These bindings
are forced monotonic, and a tuple breaking one is a placed nogood
([taxonomy.md](taxonomy.md#arity)).
`at_least_binary` / `at_least_ternary` are the derived classes of relations of arity 2 or
greater and 3 or greater, fixed or unbounded.
`admitsArgnum` names whether one positive position exists; `AdmitsArgnumProver` answers
`(admitsArgnum P n)` as a computed query, from a relation's `arity` and `unbounded_arity`
mark rather than a stored fact. See [taxonomy.md](taxonomy.md#relations-and-arity-policy).

**Arm** ![kb](../.github/badges/cat-kb.svg): The function a table stores under a functor
and a walk over that table invokes at one fixed point — `special/arms` holds an
`:integrate`, a `:disintegrate`, a `:rebuild` and a `:wff` per interpreted predicate, and
`special/entries` is the ordered join all four walks read. The word is the `case` arm's:
the table *is* a dispatch on the functor, and an entry supplies the branch taken for it.
So a check written by hand and reached from no table is not one, however much semantics it
carries. See [predicates.md](predicates.md).

**`ask`** ![inference](../.github/badges/cat-inference.svg): The pluggable
prover-engine query. It runs the cheapest complete prover alone, else unions the
applicable provers cheapest-first by cost tier. See [inference.md](inference.md).

**ASP** ![asp](../.github/badges/cat-asp.svg): Answer-set programming — the
backend the edge solver renders a contested `Program` into, solved with clingo
(in-process JNA) or clasp (subprocess). Opt-in, with a deterministic stub
fallback. See [asp.md](asp.md).

**`aspatial`** ![kb](../.github/badges/cat-kb.svg): An entity not located in any space — the complement of `spatial`, the two partitioning `thing`. Having no location, it has no mass, so it is below `intangible`. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

**ASPIF** ![asp](../.github/badges/cat-asp.svg): The intermediate text format a
`Program` is emitted to before a clingo/clasp solve. Contested assumptions
become choice atoms and nogoods become weak constraints. See [asp.md](asp.md).

**Asserted** ![tms](../.github/badges/cat-tms.svg): A sentex with at least one *active*
direct premise support — held IN by having been written down rather than by resting
on a justification. A sentex may be both asserted and **Derived**; `kb-diff`'s
`:premise?` is what tells the two apart. See [nmtms.md](nmtms.md).

**`at_least_metatype`** ![kb](../.github/badges/cat-kb.svg): The metatype-order collection of every type at order two or higher — `metatype`, `meta_metatype`, and up. See [taxonomy.md](taxonomy.md).

**`atemporal`** ![kb](../.github/badges/cat-kb.svg): An entity not located in time — the complement of `temporal`, the two partitioning `thing`. Having no location in time, it has no mass, so it is below `intangible`. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

**Atomic (storage)** ![backend](../.github/badges/cat-backend.svg): All-or-nothing, the systems sense —
an atomic rename publishing a new file over the live one, a crash-atomic write, and
`edit!` as the all-or-nothing write. A declared collision with the term sense below,
three strata away and never on the same page. See [storage.md](storage.md), [api.md](api.md).

**Atomic (term)** ![kb](../.github/badges/cat-kb.svg): Not a function application — a symbol, a number, a string, or
a reified constant. What a **NAT** is *non*-atomic with respect to. See [nat.md](nat.md).

## B

**Backed predicate** ![inference](../.github/badges/cat-inference.svg): A predicate a
registered `BackingProver` answers from a source the KB does not store. Its answer is a
query-time answer: it is not stored, has no handle, and no forward rule fires on it. A
closed-extent grant and `unknown` over a backed predicate are refused as
`:backed-closed-world`. See [inference.md](inference.md#backed-predicates).

**`BackingContexts`** ![inference](../.github/badges/cat-inference.svg): The protocol a
`BackingProver` implements when it names the contexts it answers in, so a joint read
(`ask` at a variable context or `CxInference`) asks them. Its `backed-contexts` returns
the context symbols. See [inference.md](inference.md#backed-predicates).

**`BackingProver`** ![inference](../.github/badges/cat-inference.svg): The protocol a
federated prover implements beside `Prover`. Its `backs?` method answers whether it backs
a predicate at a context, from its own configuration and with no network call, and
`shadowing-channels` reads it for the `:backed` channel. See
[inference.md](inference.md#backed-predicates).

**Backward chaining** ![inference](../.github/badges/cat-inference.svg): Proving
a goal by expanding rules whose consequent unifies with it. Two chainers: `prove` (a
`recur` DFS over a goal stack with a per-path `seen` guard, terminating on the data, and
`prove-seq` to drive it a solution at a time) and the node engine (a frontier of whole
conjunctions, terminating on a depth bound). Both are type- and context-aware. Nothing in
the prover registry backchains. See [inference.md](inference.md).

**Bare rule** ![tms](../.github/badges/cat-tms.svg): A plain `implies` rule. It
confers `:monotonic` justification strength — adding no defeasibility of its own —
capped by its weakest antecedent. Contrast a default rule. See
[nmtms.md](nmtms.md).

**Base relation** ![qr](../.github/badges/cat-qr.svg): One of a calculus's
atomic relations. They are jointly exhaustive and pairwise disjoint, so exactly
one holds of any two terms and a *set* of them is the constraint on a pair —
the whole universe meaning "unknown", `#{}` meaning "impossible". See
[qcn.md](qcn.md).

**Belief** ![tms](../.github/badges/cat-tms.svg): Whether a context believes a sentex.
Context `C` believes a datum that is **IN**, is neither **Superseded** nor held, is stored
in a context `C` sees (**Visibility**), and that the **Read walk** at `C` does not remove.
The walk removes a datum a `defeat` in force at `C` names, other than a guard defeat, and a
datum an `except` in force at `C` names. It removes a member of a placed conflict that `C`
decides against where `C`'s excepts lower a member's class, with no stored `defeat`. It
removes a datum each of whose justifications is invalid at `C` or rests on a removed
datum. A justification is invalid at `C` where a guard defeat in force there covers it,
where `C`'s forced-monotonic reading voids it, or where `C` exempts its placement. An
`except` removes belief in three ways. The read walk at a context that sees the except
removes its target. An except of an antecedent that a justification's placement context
sees blocks that justification in the network, so a conclusion resting on it alone is OUT
for every context. An except of what gives a member its `:monotonic`
class lowers that class at the contexts that see the except, where a placed conflict can
then decide against the member. An `except` restores belief too: an except of a defeat's
winner, of one of its grounds or of the defeat itself takes the defeat out of force at
the except's context and below. An except of the datum a defeat names, stated below the
defeat's context, leaves that datum unbelieved. One stated at that context or above it
stops the nogood's placement, so no defeat removes the datum. A read that names no context
asks the context the sentex is stored in. The withdrawal reading at `C` applies the
defeats in force at `C` and no except (`exc/withdrawn-fn`). The settle's passes, the
computed `genlCx` edges and `belief-status`'s `:withdrawn?` read it. Belief is computed
from current state, never accumulated, so the same knowledge in any order yields the same
beliefs. See [nmtms.md](nmtms.md#a-read-with-no-reader).

**Belief (an agent's)** ![kb](../.github/badges/cat-kb.svg): A different question
with the same word — `(believes Alice P)` proves `P` in Alice's own context and says
nothing about whether the KB holds it. See [belief.md](belief.md).

**`bijective_predicate`** ![kb](../.github/badges/cat-kb.svg): `(bijective_predicate P)` — the strongest of
the three **function marks**: `P` is single-valued, one-to-one, total on its declared
domain and onto its declared range. `core.txt` rules derive `(injective_predicate P)` and
`(surjective_predicate P)`, and those derive the four marks the engine reads. A predicate that is
both an `injective_predicate` and a `surjective_predicate` is concluded a `bijective_predicate`. See
[taxonomy.md](taxonomy.md).

**Brave / cautious** ![asp](../.github/badges/cat-asp.svg): The two readings of
a tie the solver leaves open. A conclusion is *cautious* when it holds in every
optimal answer set and *brave* when it holds in at least one; the committed
labeling holds every cautious one, and a merely brave one is believed exactly when
the answer set that was picked holds it. See
[labeling.md](labeling.md).

**Budget** ![inference](../.github/badges/cat-inference.svg): The consumer-side
bound on a lazy answer stream that makes inference anytime — carrying `:max-ms`,
`:max-results`, `:max-cost`, `:max-depth` and `:max-term-growth`. See
[anytime.md](anytime.md).

## C

**Calculus** ![qr](../.github/badges/cat-qr.svg): A relation algebra plus the
predicates that denote its base relations — `{:name :algebra :denotation}`, what
`qcn-kb` needs to read facts into a network and read entailments back out. Six
ship; `core/calculi` is them as data. See [qcn.md](qcn.md).

**Calendar index** ![backend](../.github/badges/cat-backend.svg): The IndexStore count trie
`:calendar` that files each stored fact naming a time under its functor and the month of
each point the calendar places of that time, `[f frame year month]`, with each functor's
months listed under `[:calendar-buckets f]`. A read takes one functor's months between two
calendar moments. See
[indexing.md](indexing.md#the-calendar-index).

**Canonical form** ![kb](../.github/badges/cat-kb.svg): The normalized shape a
sentence is stored in so logically identical knowledge stores once — canonical
variables, canonical literal order, symmetric- and commuting-argument sorting, and
comparison folding. See [canonicalization.md](canonicalization.md).

**`channel_view` / `ChannelViewFn` / `channelViewOf`** ![kb](../.github/badges/cat-kb.svg):
`VIEW_CHANNEL` access is a happening kind below `resource_access`. `ChannelViewFn`
names the kind over one Discord channel; `channelViewOf` relates that channel to
the kind. An ability does not entail reading history, sending messages or
connector delivery. See [contexts.md](contexts.md#the-context-topology).

**Closed predication** ![kb](../.github/badges/cat-kb.svg): A **Predication** with no free variable. What a
stored `LiteralSentex` holds in its `:sentence` slot, since `checks/check-ground` refuses
an open one. A `reflection.txt` collection too, `closed_predication`. See
[canonicalization.md](canonicalization.md).

**`closed_extent_predicate`** ![kb](../.github/badges/cat-kb.svg): The grant that
a predicate's **believed** extent is complete, so nothing answering `(P a)` at
level 6 is what answers `(not (P a))`. Read from the asking context's `genlCx`
ancestor set, so it is a policy of the theory that closes the extent; a closed
`(not (P …))` rule antecedent under it is negation as failure. See
[naf.md](naf.md).

**`closedExtentForArg`** ![kb](../.github/badges/cat-kb.svg): The
`closed_extent_predicate` grant narrowed to one argument value:
`(closedExtentForArg P n v)` closes `P`'s believed extent for the goals whose argument
`n` is `v`. `closedExtentForArg1` through `closedExtentForArg5` are its binary
spellings. See [naf.md](naf.md#a-closed-extent-for-one-argument-value).

**`comment`** ![kb](../.github/badges/cat-kb.svg): A documentation sentex —
`(comment <term> "…")` — that lets the shipped vocabulary document itself in
its own representation, read back by `core-context/comment-of`. See
[inference.md](inference.md).

**`communication_channel`** ![kb](../.github/badges/cat-kb.svg): An established
logical route or shared venue for transmitting messages. The kind is aspatial and
causal, and therefore intangible and temporal. A channel can be one-way or
reciprocal and can remain available
without messages. A physical carrier, bare frequency, address or message content
is not itself a channel. See [contexts.md](contexts.md#the-context-topology).

**Commuting component** ![kb](../.github/badges/cat-kb.svg): The set of argument
positions one literal may permute, reduced from the commutativity marks a relation
carries — `commutative`, `commutativeInArgs` and `commutativeInArgAndRest`. A ground
fact stores sorted within each component and a pattern is fanned over its arrangements
at match time, which is symmetric-argument sorting at any arity. Overlapping marks merge
into one component, and a tail is closed by the literal's own arity, so two arities of an
unbounded-arity relation stay two claims. See
[canonicalization.md](canonicalization.md).

**Composition table** ![qr](../.github/badges/cat-qr.svg): `r1 ∘ r2` → the base
relations still possible between *x* and *z* given `r1`(x,y) and `r2`(y,z). The
one thing a calculus cannot derive from anything else. Three are transcribed and
three computed. See [qcn.md](qcn.md).

**Conflicted region** ![qr](../.github/badges/cat-qr.svg): The facts of a temporal,
qualitative or sign network that one stored `(contradicts …)` names. In a calculus's
network it is an unsatisfiable component. In the point network it is a strongly connected
part holding a strict ordering. In the metric network it is a strongly connected part of
one stated component holding a negative cycle, the epoch edges of the component's own
instants included. A pair of facts whose dimension keys differ and which share an instant
is a region too ([stp.md](stp.md#an-unsatisfiable-network-is-a-stored-contradiction)).
In a sign reading it is the
linked quantities that leave one quantity no sign. The settle places one per region. See
[qcn.md](qcn.md#support-what-an-entailed-relation-rests-on).

**Congruence** ![kb](../.github/badges/cat-kb.svg): Equality's substitutivity:
when two names merge, every occurrence of the retired name at any nesting depth
is rewritten under the representative. Free here because the term index finds the
occurrence and migration rewrites it. See [equality.md](equality.md).

**Consequent** ![kb](../.github/badges/cat-kb.svg): The conclusion side of a rule
sentex. A rule concluding a conjunction is polycanonicalized into one rule per
conjunct; a disjunctive conclusion is refused, being a choice rather than a
derivation. See [inference.md](inference.md).

**Constraint (rule slot)** ![asp](../.github/badges/cat-asp.svg): A rule's
`:hard` / `:soft` slot — `set/hardConstraint` and `set/softConstraint`, whose head is a
contradiction marker and whose body is a conjunctive nogood. ASP's integrity and weak
constraints. Neither the qualitative sense (**Constraint network**) nor an
argument-type **Declaration**. See [solving.md](solving.md).

**Constraint network** ![qr](../.github/badges/cat-qr.svg): `{[a b] → #{base
relations}}` over a set of nodes — a value, not a store, read out of the
believed facts visible from a context. `core/qualitative-network` is the public
reading of one. See [qcn.md](qcn.md).

**Content digest** ![kb](../.github/badges/cat-kb.svg): A checksum of a sentex's content:
`"sha256:"` and 64 lowercase hex characters, a SHA-256 over its context, sign and canonical
sentence, with each `(sentexHandle n)` inside digested as the record `n` names. Two KBs
holding one sentex compute one digest for it at whatever handles they hold it.
`core/digest` computes one, and a delta carries the digest of each reference it holds. No
index is keyed by a digest, so a digest finds no sentex. See
[storage.md](storage.md#content-digests).

**Context** ![kb](../.github/badges/cat-kb.svg): The theory a sentex holds
in — every sentex is in exactly one. Contexts form a `genlCx` hierarchy: a
sub-context *sees* its supers. Names start with `Cx`, then CapitalCamelCase,
underscores and hyphens allowed. See [contexts.md](contexts.md).

**`context` (ontology type)** ![kb](../.github/badges/cat-kb.svg): The collection of contexts, below `logical` and so below `nowhere_never`, and disjoint from `expression`: a context is what an expression names. The theory a sentex holds in is the knowledge-stratum sense, **Context**. See [taxonomy.md](taxonomy.md).

**`contextsOrderedBothWays`** ![kb](../.github/badges/cat-kb.svg):
`(contextsOrderedBothWays ?context1 ?context2)` says that the orders `contextArgSubrelation`
declares place each of two contexts below the other. Symmetric, and not transitive. The
structural `genlCx` producer stores it in CxUniverse for such a pair it does not merge,
justified by each route one way paired with each route back. While it is believed, the
producer builds no `genlCx` edge between the two, so neither context sees the other. See
[context-nat.md](context-nat.md#two-contexts-ordered-both-ways).

**Contradiction** ![tms](../.github/badges/cat-tms.svg): A believed `P` and
`(not P)` visible from a common context. A defeasible tie is a *represented
dilemma* — both sides stay believed at `:default` and the pair is reported by
`contradictions`, not arbitrated. See [nmtms.md](nmtms.md).

**`contradicts`** ![tms](../.github/badges/cat-tms.svg): `(contradicts (sentexHandle h1)
…)`, the stored form of a nogood: one argument per member, in content order, placed by
the settle at each of the nogood's **Vantage**s and justified by the members, the grounds
and the `genlCx` edges the placement is seen over, so retracting any of them takes it
OUT. Matchable and browsable like any sentex; `conflicts` and `contradictions` read their
reports off it. A dilemma or a conflict places a `contradicts` alone, and a nogood with a
unique weakest member places a **`defeat`** beside it. A `contradicts` naming a member
that is **Superseded** stays placed and is left out of the reports, and a report at a
context names only the `contradicts` that context believes and sees. See
[nmtms.md](nmtms.md#a-nogood-placed-as-a-conclusion).

**CxUniverse** ![kb](../.github/badges/cat-kb.svg): The root context, seen by every
context the topology wires in. It holds the **Upper layer**, loaded by
`core-context/load-into`, and is the target of `decontextualized_predicate`
justifications and of every `genlCx` edge. Sync locks its premises to the shipped
files. See [contexts.md](contexts.md#the-context-topology).

**CxWell** ![kb](../.github/badges/cat-kb.svg): The context that sees CxUniverse and
seven middle theories, not CxRealWorld (which sees CxWell) or the two opt-in theories;
the test-world's individuals and fables hang below it. See
[contexts.md](contexts.md#the-context-topology).

## D

**Declaration** ![kb](../.github/badges/cat-kb.svg): A sentex the engine interprets as a statement about the
*vocabulary* rather than about the world — `(arg parentOf 1 person)`, `(symmetric
marriedTo)`, `(genl dog mammal)`. Stored, believed and retracted like any fact, and acted on
besides. What each term of the engine's own grammar says about itself is written once in
`vaelii.impl.predicates`; what is done about it lives in the layers above. See
[predicates.md](predicates.md).

**`decontextualized_predicate`** ![kb](../.github/badges/cat-kb.svg): Metadata
deducing every `(P …)` and `(not (P …))` — asserted or rule-concluded — into CxUniverse, so the
fact is visible from every context instead of belonging to one. The target is
fixed, not named: the definitional checks are context-scoped and only cover the copy
when the stating context sees where it lands. `forced_decontextualized_predicate` is the
stronger variant that *stores* it there by force. See [contexts.md](contexts.md).

**Default rule** ![tms](../.github/badges/cat-tms.svg): A rule wrapped in
`set/defaultRule`, marking it defeasible. It fires from the same agenda as any
rule but confers `:default` justification strength. See [nmtms.md](nmtms.md).

**Defeasible** ![tms](../.github/badges/cat-tms.svg): Able to be withdrawn when
stronger or contradicting knowledge arrives. Default conclusions are defeasible
at the edges; monotonic content is not. See [nmtms.md](nmtms.md).

**`defeat`** ![tms](../.github/badges/cat-tms.svg): `(defeat (sentexHandle H))`, a
meta-sentex that removes `H` from belief at its own context and every context that
sees it, read at read time; it sweeps nothing. Only the engine derives one: a placed
nogood stores one for its unique weakest member, and a guard that holds below a firing's
placement stores one for the firing's conclusion, which removes that one firing. A
nogood's defeat is in force at a reader while one of its `nogood` justifications
convicts `H` with the classes that reader reads; a **Defeat-dependency cycle** is broken
in content order.
`assert` refuses `defeat` in any literal (`:derived-only`). Contrast **`except`**, which a
user asserts and which also sweeps the firings resting on `H` placed at or below it. See [nmtms.md](nmtms.md).

**Defeat report** ![tms](../.github/badges/cat-tms.svg): The report of a placed nogood
whose placements defeat one member: a clash report with `:verdict :defeat`, `:placed-in`,
`:loser` and `:winners`. `(conflicts kb {:defeats? true})`, the change feed's `:defeats`
and `argue`'s `:defeated-by` read it. Contrast a represented dilemma, which no placement
decides (**Contradiction**). See [nmtms.md](nmtms.md#observation-beats-expectation).

**Defeat-class** ![tms](../.github/badges/cat-tms.svg): The strength tier an IN
node sits at — exactly two, `:monotonic` > `:default`. A nogood is resolved by
defeating its strictly weakest member. See [nmtms.md](nmtms.md).

**Defeat-dependency cycle** ![tms](../.github/badges/cat-tms.svg): Two or more placed
`defeat`s, each of which rests, through a rule-derived `genl` edge or a guard
defeat's blocker, on a handle another one hides. The read walk keeps the defeat whose
loser is first in content order (`nm/compare-form` on sentence, then context) in force
and takes the others out of force for that read, and stores nothing. A cycle is not a
dilemma. See [nmtms.md](nmtms.md#a-defeat-dependency-cycle).

**Deferred literal** ![inference](../.github/badges/cat-inference.svg): A literal
whose position is operational, not logical, so canonicalization holds it in the
author's order: the thirty-two `sentex/deferred-predicates` (`evaluate`, `lessThan`,
`greaterThan`, `matchesPattern`, `different`,
`unknown`, the six value kinds, the six quantity comparisons, the five aggregation
operators, the four structure relations and the five structure predicates) and a
recursive rule's recursive literal. See
[canonicalization.md](canonicalization.md).

**`defnNecessary` / `defnSufficient` / `defnIff`** ![kb](../.github/badges/cat-kb.svg):
Tie a collection's membership to a defining condition on the member `?x`, expanded into
ordinary forward rules at assert. `defnNecessary` is member ⇒ condition, `defnSufficient`
condition ⇒ member, `defnIff` both. The companion rule is derived — justified by the
`defn*` fact alone — so retraction and belief follow it. A condition built from computed
predicates, which no stored fact can fire the rule on, is instead evaluated at query time
by `DefnSufficientProver`. Open-world: condition *absence* concludes nothing, though a
necessary that is positively violated proves `(not (Coll a))` at query time. See
[defns.md](defns.md).

**Delta** ![kb](../.github/badges/cat-kb.svg): A text KB holding what a fork wrote over
its base, each named handle written as a reference with its content digest:
`(export-text! fork dir {:delta? true})` writes one and `(load-text! kb dir {:merge? true})` reads one into
another KB. See [overlay.md](overlay.md#a-delta).

**Denotational term** ![kb](../.github/badges/cat-kb.svg): The logic sense of *term* —
an expression that denotes an entity: a symbol, a value such as a number or a string, or
a NAT. A variable denotes nothing by itself, so it is not one. Spelled in full wherever
the logic sense is meant, because plain **Term** is the vocabulary sense. A `reflection.txt`
collection too, `denotational_term`. See [nat.md](nat.md).

**Derived** ![tms](../.github/badges/cat-tms.svg): A sentex with at least one *valid* justification support — held IN by
resting on something rather than by having been written down. The complement
of **Asserted**, and a sentex may be both. See [nmtms.md](nmtms.md).

**`describe`** ![kb](../.github/badges/cat-kb.svg): Everything the KB holds about
one term, in one map, keyed by the term's own `term-role` — arity, the argument
declarations, the relation properties, the closures, the counts and the comment for a
predicate; the disjointness and the admitting predicates for a type; the types and
mention counts for an individual; the two `genlCx` closures for a context. Read from
the asking context's ancestor set, since a declaration and a grant are policies of the
context
that states them, and every list is truncated, carrying its own `:total` / `:exact?` /
`:sorted?`. The browser's term page renders it. See [api.md](api.md).

**Diagonal** ![inference](../.github/badges/cat-inference.svg): The pairs `(a, a)` of a
binary relation, where both arguments are one term. `ReflexiveProver` answers a reflexive
predicate's diagonal, `(P a a)` and `(P a ?y)` with `?y` bound to `a`, for a term P's
argument types admit. A QCN's `constraint` returns the algebra's identity on the diagonal
whatever is recorded there, and an STP's closed distance matrix reports a negative cycle
as a negative `d[p][p]`. Inheritance drops the diagonal of the reflexive `witness-terms`:
a claim stated at the very tuple a goal asks about licenses nothing. See
[inference.md](inference.md), [qcn.md](qcn.md), [stp.md](stp.md),
[inherit.md](inherit.md).

**`different`** ![kb](../.github/badges/cat-kb.svg): Provable exactly when no two
arguments share an equivalence class — negation as failure over the equality
closure, keeping the unique-name assumption. Unbounded-arity, ground-only, and
not assertible. See [equality.md](equality.md).

**Dilemma** ![tms](../.github/badges/cat-tms.svg): A placed nogood whose weakest
defeat-class is shared by several members and is defeasible. Every member stays believed
at `:default`, `contradictions` reports it, and a labeling decides it inside a context.
See [nmtms.md](nmtms.md) and [labeling.md](labeling.md).

**Direction** ![kb](../.github/badges/cat-kb.svg): Whether a rule chains
`:forward`, `:backward`, `:both`, `:forward-only`, `:lazy-forward` or `:inert` — the values
the `set/*Rule` wrappers and the `:direction` opt spell. `:forward` and `:both` are one class — forward +
backward — so a `set/forwardRule` rule answers backward goals too; `:forward-only`
(`set/forwardOnlyRule`) forward-chains but never backchains, the direction for a rule a
backward walk would cycle on; `:lazy-forward` (`set/lazyForwardRule`) backchains and
fires on no datum, and a forward join proves what it concludes. The record holds the
engines a direction names, in its `:engines` field (`#{:forward :backward}` for
`:forward`, `#{}` for `:inert`); a bare `implies` needs no wrapper and holds
`#{:backward}`, the tractable default, since forward chaining materializes a conclusion
per match. The chainers read the field. See [inference.md](inference.md).

**`discord_channel` / `DiscordChannelFn` / `discordChannelOf`** ![kb](../.github/badges/cat-kb.svg):
A Discord channel or thread is a `communication_channel` identified by its decimal-string snowflake.
`DiscordChannelFn` names the channel and `discordChannelOf` relates its snowflake
to the channel. A channel's identity does not establish its existence or
readability. See [contexts.md](contexts.md#the-context-topology).

**`discordAccountId`** ![kb](../.github/badges/cat-kb.svg):
`(discordAccountId P S)` states that person P is authorized to use the Discord
account whose ID is string S. A person can use several accounts, and an account
can be shared. The association grants no channel permission by itself. See
[contexts.md](contexts.md#the-context-topology).

**`discordChannelName`** ![kb](../.github/badges/cat-kb.svg):
`(discordChannelName C N)` states an observed name string N for Discord channel C.
Names can change and need not be unique. The GAF's context supplies its time.
See [contexts.md](contexts.md#the-context-topology).

**`disjoint` / `disjoint_metatype`** ![kb](../.github/badges/cat-kb.svg): Declare
types share no instance, closed under genl. A metatype's members are pairwise
disjoint by being consulted, not by storing the clique. Belief-following. A declaration
keeps its written strength, and a `:monotonic` denial defeats a `:default` one at the
denial's vantage. See [taxonomy.md](taxonomy.md).

## E

**Edge reading** ![inference](../.github/badges/cat-inference.svg): A stored `(q x)`
that a membership `(s x)` and a `genl` path from `s` to `q` with no `:monotonic` path
beside it conclude under the informant `edgeReading`, stored only while a membership
nogood of `x` climbs the path: beside a denial of `(q x)`, a membership a separation
holds apart from `q`, or deniers of every part of a cover of `q`. Those members undercut
it at either strength where a reader sees them believed. See
[inference.md](inference.md#an-edges-reading).

**Edge solver** ![asp](../.github/badges/cat-asp.svg): A `Solver` that decides a
`Program`'s contested assumptions, the defeasible members of its nogoods; known-true
content is fixed background and gets no atom. `local-solver` is the deterministic greedy
stub, and `edge-solver` the ASP backend. See [asp.md](asp.md).

**Effect** ![kb](../.github/badges/cat-kb.svg): What a rule's head is, the
`RuleSentex` field its head wrapper sets: `:derive` for a truth the rule concludes,
`:choose` for a `set/assumptionRule`'s choice, `:forbid` / `:penalize` for a
`set/hardConstraint` / `set/softConstraint` marker. Part of the rule's identity, so a
choice rule and its bare twin are two sentexes; only a `:derive` rule chains. See
[canonicalization.md](canonicalization.md#rule-wrappers-become-fields),
[solving.md](solving.md).

**Engines** ![kb](../.github/badges/cat-kb.svg): Which engines run a rule, the
`RuleSentex` field its direction wrapper sets: a subset of `#{:forward :backward :solve
:one-justification}`. `set/solveRule` adds `:solve`, `set/oneJustificationRule` adds
`:one-justification`, and a choice or constraint rule holds `#{:solve}`. A
re-assert joins two spellings by union.
See Direction, [canonicalization.md](canonicalization.md#rule-wrappers-become-fields).

**Entry point** ![kb](../.github/badges/cat-kb.svg): A public function knowledge
reaches the engine through: `assert` / `assert-rule` / `edit!`, the `check` family that
predicts them without storing, the CLI, and the daemon's op dispatch. Every entry point
runs the same checks, because a sentence one refuses and another stores leaves the KB in
a state no caller asked for, and `check` disagreeing with `assert` makes the prediction
worse than no prediction. See [api.md](api.md), [operations.md](operations.md).

**`equals`** ![kb](../.github/badges/cat-kb.svg): An equality relation feeding
the one equivalence closure, `sameAs` without OWL's individuals restriction. A
`functional` clash derives an `equals`. See [equality.md](equality.md).

**Equational rewriting** ![kb](../.github/badges/cat-kb.svg): An `(equals L R)`
carrying **variables**, oriented into a rewrite `L → R` by a reduction order so
normalization terminates. Stored and queried terms meet at one normal form, so
two spellings of a term reach the same answers without storing both. See
[equational.md](equational.md).

**Equivalence closure** ![kb](../.github/badges/cat-kb.svg): The cached partition
(member → class, class → members and representative) that `rewriteOf`, `sameAs`,
and `equals` all feed. Belief-following, content-keyed representative. See
[equality.md](equality.md).

**`eternal_predicate`** ![kb](../.github/badges/cat-kb.svg): The type of a predicate
whose tuples hold independently of time within a theory. A `(P …)` or `(not (P …))` stored
in a time slice is deduced into the context the slice slices when that context sees `P` a
member of `eternal_predicate` or of a type below it, so every slice of that context sees the
copy. See
[contexts.md](contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices).

**Evaluatable predicate** ![inference](../.github/badges/cat-inference.svg): A plain
Clojure fn wrapped as a computed prover by `add-evaluatable` — a *check* (every
argument ground, a truthy return is the predicate holding) or a *result-binding*
function (`:result` names an output slot the value binds), the generic form of the
built-in `lessThan` / `evaluate`. The fn is a value, never `eval` of KB data;
completeness 100 by default and guarded by `sole-prover`. Answers a direct `ask` /
`query` goal and, the node engine's leaf being the registry, joins and discharges a rule
antecedent under a `:max-depth`. See [inference.md](inference.md).

**`evaluate`** ![inference](../.github/badges/cat-inference.svg): Symbolic
evaluation — `(evaluate ?sum (+ 1 2))` binds `?sum` to 3 via a safe whitelist,
not `eval`. A deferred literal. See [inference.md](inference.md).

**`except`** ![tms](../.github/badges/cat-tms.svg): `(except (sentexHandle H))`, a
meta-sentex a user asserts to remove `H` from belief at its own context and every
context that sees it, and to sweep the firings resting on `H` placed there. An except
of an except takes it out of force (the meta-except cascade). Contrast **`defeat`**.
See [contexts.md](contexts.md#except-removing-belief-down-a-context-subtree).

**`exceptWhen`** ![inference](../.github/badges/cat-inference.svg): A wrapper
letting a rule state its own exception. For a binding the closed level-6 query
holds of, the rule *blocks* — it does not conclude, so there is nothing to
arbitrate. Undercutting defeat. See [exceptions.md](exceptions.md).

**Exemption** ![tms](../.github/badges/cat-tms.svg): The read walk's rule that a placed
nogood's own `contradicts` and `defeat`, which rest on the loser they hide, read that
loser at its network label when only the nogood's own reading hides it, so the
placement does not hide itself. Any other `defeat` of the loser hides them. An `except` of
the loser hides them at a reader that sees the except, and leaves the defeat in force in
the walk over the placed defeats.
See [nmtms.md](nmtms.md#a-nogood-placed-as-a-conclusion).

**`expression`** ![kb](../.github/badges/cat-kb.svg): The `reflection.txt` collection of written forms in this KB's own language, what a `(Quote …)` names — a symbol, a value, a variable, or a compound written from them. Below `linguistic`, and disjoint from `relation`, `context` and `language`, which an expression names rather than is. A natural-language sentence is `linguistic` but not an `expression`. See [taxonomy.md](taxonomy.md).

**Extent** ![backend](../.github/badges/cat-backend.svg): The set of sentexes at
a secondary root — a context, a functor, or an argument position — each set's
cardinality being its own stored count. See [indexing.md](indexing.md).

## F

**Facet** ![kb](../.github/badges/cat-kb.svg): One of the ten keywords a grammar term's `:facets` field holds —
`:cached`, `:derived`, `:migrates`, `:arbitrable`, `:reach`, `:query-only`, `:answers`,
`:retriggers`, `:convicts`, `:inert`. A closed vocabulary, so a facet cannot come to mean
whatever its first user assumed, and the term's class is read off it rather than off prose
written beside it. See [predicates.md](predicates.md).

**Feed (change feed)** ![tms](../.github/badges/cat-tms.svg): `watch` — a listener
called with the belief a settle added and took away, in `preview`'s entry shapes,
instead of an application re-asking. One settle is one event, so a batch is one
call; a **standing query** is a filter over the moved region and never a re-run of
its goal. Silent under `preview`, `recover` and `reindex`, and refuses a goal the
region cannot answer. See [feed.md](feed.md).

**`fixed_order_type`** ![kb](../.github/badges/cat-kb.svg): A type all of whose members sit at one metatype order. `type_type_by_order` partitions it, one member per order. The KB states three of the members: `type`, `metatype` and `meta_metatype`. See [taxonomy.md](taxonomy.md).

**Fluent** ![kb](../.github/badges/cat-kb.svg): A state of affairs that holds
over some stretches of time and not others — a cat asleep, a tortoise ahead. A fluent
is a **term**, a reified NAT like `(AsleepFn Whiskers)`, one constant per subject. An
event `initiates` one and `terminates` another. See [time.md](time.md).

**`forall`** ![inference](../.github/badges/cat-inference.svg): The universal, and
sugar rather than a mechanism: `(forall ?y (implies Body Head))` is ¬∃?y (Body ∧ ¬Head),
which in a closed world canonicalizes into the nested NAF
`(unknown (thereExists ?y (and Body (unknown Head))))`. The binder is local to it;
the vacuous case (no `?y` satisfies `Body`) reads true. See [naf.md](naf.md).

**Forced-monotonic set** ![tms](../.github/badges/cat-tms.svg): The predicates whose
literals go OUT only by retraction: never the loser of a nogood, and a denial of one the
loser of its negation nogood. A firing concludes one only when its rule's antecedents and
its matched literals are all forced-monotonic. The baseline
forced-monotonic set is the engine's own, which every context reads; a
`(forced_monotonic_predicate P)` stated in any context, CxUniverse's included, adds `P` to
the set at the contexts that see and believe the declaration. See [nmtms.md](nmtms.md#the-forced-monotonic-set).

**Fork** ![backend](../.github/badges/cat-backend.svg): `core/fork` — a private,
writable KB over another's stores. Reads resolve fork-first and fall through to
the base, writes land only in the fork, and the base is never written, so
several forks share one base and evolve independently. Implemented by the store
decorator in [overlay.md](overlay.md).


**Formula** ![kb](../.github/badges/cat-kb.svg): Recursively — a **Predication**,
a logical operator applied to formulas, or a quantifier binding variables in a formula. *Open* when it has free variables, *closed* when it does not, and a closed
formula is a **Sentence**. A `core.txt` collection too, `formula`. See [naming.md](naming.md).

**`formula` (ontology type)** ![kb](../.github/badges/cat-kb.svg): The collection of formulas, declared in `core.txt` and placed below `non_atomic_expression` in `reflection.txt`. `wff` and `ill_formed` partition it. The formula-stratum grammar sense is **Formula**. See [taxonomy.md](taxonomy.md).

**Forward chaining** ![inference](../.github/badges/cat-inference.svg): The
semi-naive fixpoint over one agenda for bare and defeasible rules alike. A new
fact fires rules keyed by its predicate and supertypes; a new rule joins over
existing facts. Each full match records a justification. See
[inference.md](inference.md).

**Frame** ![backend](../.github/badges/cat-backend.svg): The durable serialization unit — one
record as a positional vector behind a numeric tag, thawed past the LRU. The connective
forms a sentence is built out of are **Wrapper**s, not frames. See [storage.md](storage.md).

**`functional`** ![kb](../.github/badges/cat-kb.svg): `(functional P)` plus two
*symbol* values for one first argument derives `(equals V1 V2)`, justified by
both facts and the declaration. Two non-symbols are a nogood the settle decides. See
[equality.md](equality.md).

**`functional_at_instant`** ![kb](../.github/badges/cat-kb.svg): `(functional_at_instant F)`
— the fluent function `F` has at most one value for one subject at any single instant, the
per-instant counterpart of `functional` for a value carried as a fluent.
`vaelii.core/functional-at-instant-violations` reports a moment where two hold. See
[time.md](time.md#functionality-at-an-instant).

**`functionalInArg`** ![kb](../.github/badges/cat-kb.svg): `(functionalInArg P n)` —
`functional` generalized off its fixed argument 2: every argument of `P` except `n`,
taken together, fixes the filler at `n`. Same merge-or-nogood rule and same four arrival
directions; what it adds is a **composite determinant**, as in
`(functionalInArg namesObject 3)` for "one namespace and one path name one object".
`(functionalInArg P 2)` on a binary predicate is `(functional P)`, and a core.txt
forward rule concludes it from `(functional P)`. See
[taxonomy.md](taxonomy.md) and [equality.md](equality.md).

## G

**Generator** ![inference](../.github/badges/cat-inference.svg): A rule whose
consequent is a rule. A firing stores the inner rule as a derived sentex (a mint),
justified by the firing. See [generators.md](generators.md).

**`genl` / `genlCx`** ![kb](../.github/badges/cat-kb.svg): The two
transitively-closed relations — `genl` between unary types and between
predicates, `genlCx` between contexts. Cached as reflexive-transitive up/down closures, recomputed on
edge change, belief-following. See [taxonomy.md](taxonomy.md).

**`genlInverse`** ![kb](../.github/badges/cat-kb.svg): Binary `genl` with arguments 1 and 2 swapped. `(genlInverse P Q)` makes a stored `(P a b)` answer `(Q b a)`, read by the matching fan beside `genl`, and two of them in a row compose to `genl`. See [inference.md](inference.md#genlinverse-the-fan-with-the-arguments-swapped).

**Ground** ![inference](../.github/badges/cat-inference.svg): Containing no variables, `sentex/ground?`. A stored
non-rule sentence must be closed rather than ground (`checks/check-ground`, which reads
`sentex/closed?`): every variable in it is bound by a quantifier or sits inside a
`(Quote …)`. A rule's variables are implicitly universal, which makes it closed without
being ground. See [inference.md](inference.md).

## H

**Hand-kept table** ![kb](../.github/badges/cat-kb.svg): An enumeration written out
and kept in step **by hand**, as against a table derived from the declaration it
projects, which cannot drift from it. [predicates.md](predicates.md) refuses the first
kind wherever the declaration can derive the second: "an open field is a hand-kept list
again, with the same drift and none of the checking". A hand-kept table the declaration
cannot derive says so on its own docstring. See [predicates.md](predicates.md).

**Handle** ![backend](../.github/badges/cat-backend.svg): The integer id a stored
sentex or justification is referenced by, allocated in assertion order. Belief
tie-breaks never key on it, or arrival order would leak in. A handle names a sentex in
one KB only; between KBs a sentex is named by its stored content and digest
([overlay.md](overlay.md#a-handle-stays-in-its-kb)). See [storage.md](storage.md).

**Held namespace** ![backend](../.github/badges/cat-backend.svg): A namespace whose ns
symbol carries `:clojure.tools.namespace.repl/load false`. It defines protocols, records or
types, requires only held namespaces, and the development browser's reloader never
re-evaluates it, so a KB loaded before an engine edit keeps the classes its values are
instances of. See [web.md](web.md#working-on-it-lein-browser).

**`holdsAt`** ![kb](../.github/badges/cat-kb.svg): `(holdsAt F T)` — is fluent
`F` the case at instant `T`? Never stated and never stored: it is what inertia
derives from the events a narrative gives, and it is backward-only, since a fluent
holds at every moment between its start and its end. See [time.md](time.md).

**`holdsSince` / `holdsFor`** ![kb](../.github/badges/cat-kb.svg): `(holdsSince F T)` —
has fluent `F` held without a break from `T` up to an observation watermark of `F`?
`(holdsFor F D)` bounds the same stretch's length from below. Never stated: CxChange derives
both through `holdsSinceThrough`, which names the watermark the stretch reaches. See
[time.md](time.md).

**`hosted_object` / `hostedBy`** ![kb](../.github/badges/cat-kb.svg): A
`hosted_object` is an object that running software creates and holds, which people
act on through it. The kind is aspatial and causal, and therefore intangible and
disjoint from `hollow` and `person`. It stays one object while its content changes,
and that content is information it carries. `(hostedBy ?object ?system)` relates a
hosted object to the `running_software` that hosts it. See
[contexts.md](contexts.md#the-context-topology).

## I

**`ill_formed` (ontology type)** ![kb](../.github/badges/cat-kb.svg): The `reflection.txt` collection of formulas
that are not well-formed, so say nothing: some operator has the wrong number of
arguments, e.g. `(dog Muffet Rex)` for a one-place `dog`. With `wff` it partitions
`formula`. See [taxonomy.md](taxonomy.md).

**`implementationNote`** ![kb](../.github/badges/cat-kb.svg): A documentation sentex,
`(implementationNote <term> "…")`, that records how the engine or the KB text implements a
term, or where that implementation stops short. A sibling of `comment`, not a
specialization of it: `comment` carries what a term means, and an implementation note
carries how the meaning is carried out. No inference path reads it.

**IN / OUT** ![tms](../.github/badges/cat-tms.svg): A datum's support label in the JTMS,
one per datum for every context. A datum is IN when it is a premise or has a valid
justification and is not in the `:out` forced set, and OUT otherwise. Neither a `defeat`
nor an `except` moves its target's label, so an IN datum is not always believed
(**Belief**). See [nmtms.md](nmtms.md).

**`indeterminate_term`** ![kb](../.github/badges/cat-kb.svg): The extensible
category of terms that stand for some object without determining which. A skolem
constant is its built-in first member, read off the `SkolemFn` expression it was minted
from; a further kind joins with `(genl NewKind indeterminate_term)`. A member is not a
determinate filler for a `predAllSpecified` audit, and the unique-name assumption is
suspended for it until a merge identifies it. Membership is what the KB holds, not what a
prover infers on demand. See [predall.md](predall.md).

**Index (count-aware trie)** ![backend](../.github/badges/cat-backend.svg): The
trie a sentex is indexed by: its key tokens then context as the final
level, connective-free and α-renamed. Each node carries a count, a child-token
set, and the handles at that node. See [indexing.md](indexing.md).

**Inert** ![kb](../.github/badges/cat-kb.svg): One concept — inferential inertness — with two
applications, differing in whether the KB *believes* what it stores.

- An **inert rule** — `set/inertRule`, or `{:direction :inert}` — is believed,
  indexed and browsable, and chains in neither direction. It is a rule kept as
  **documentation**, written down where a reader looks for it while the code is what
  actually runs it. The shipped ontology holds one for each computation the engine does
  in code and names a rule for (the argument-type mints), and for each rule whose running
  would form a cycle or store one fact per value. An `implementationNote` on the term such
  a rule concludes states the reason, and the [sentex page](web.md) shows it. `genl`'s
  transitivity and the decontextualized-predicate lift are not rules: the `comment` on
  each predicate describes them
  ([defenses.md](defenses.md#an-inert-rule-records-transitivity-not-a-forward-rule)).
  Its own `:strength` is an ordinary class —
  there is no `:inert` strength, the two assertable classes being `:default`
  and `:monotonic`.
- An **inert sentex** — `core/assert-inert` — is stored, indexed and durable but
  **never a premise**, so it is never believed by anything: the primitive behind a
  solve's materialized labeling, a recorded truth value rather than a claim
  ([solving.md](solving.md)). It takes atoms and their negations; a **rule** is
  refused (`:not-indexable`): the entry point that indexes a rule is the one that
  creates it.

See [inference.md](inference.md) for the first and [solving.md](solving.md) for
the second.

**Inertia** ![inference](../.github/badges/cat-inference.svg): A state persists
until something ends it. The content of the shipped event calculus (`CxChange`): a
fluent an event `initiates` at one instant still `holdsAt` a later one exactly while no
event `terminates` it at a moment the KB does not place outside the two instants, which
inertia's `unknown` tests when the question is asked. Undercutting rather than
defeat, so a terminating event heard of later leaves no conclusion to arbitrate.
See [time.md](time.md).

**`injective_predicate`** ![kb](../.github/badges/cat-kb.svg): `(injective_predicate P)` — a **function
mark**: `P` is single-valued, one-to-one, and total on its declared domain, with nothing
said about reaching every member of its range. Derives `(functional P)` and
`(functionalInArg P 1)`, both enforced at the write, and `(predAllSpecified P D)` off
the `arg` declarations, audited on demand. See [taxonomy.md](taxonomy.md).

**`intangible`** ![kb](../.github/badges/cat-kb.svg): An entity with no mass — a region, a shadow, a number, a relation, a time. The complement of `tangible`, the two partitioning `thing`. An intangible entity may have a location: a region of space is `spatiotemporal` and intangible both. `aspatial` and `atemporal` are below it. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

**`intangiblePartOf`** ![kb](../.github/badges/cat-kb.svg): `(intangiblePartOf ?part ?whole)` says that one intangible is a component of another, e.g. a chapter of a book's text. `intangiblePartOf` is transitive, reflexive and below `partOf`, the twin of `tangiblePartOf` for things without mass; a part and whole of mixed kinds stay plain `partOf`.

**`ist`** ![kb](../.github/badges/cat-kb.svg): "Is true in" — `(ist Ctx S)`
finds-or-creates `S` in `Ctx` and returns its handle, and given to a read it asks `S`
in `Ctx`. Not stored as data. A rule is refused it in every position. See
[contexts.md](contexts.md).

## J

**JTMS** ![tms](../.github/badges/cat-tms.svg): The non-monotonic
justification-based truth maintenance system, governed by order independence and
locality — every relabel scoped to the affected region, tie-breaks keyed on
content. See [nmtms.md](nmtms.md).

**Justification** ![tms](../.github/badges/cat-tms.svg): The stored link from
antecedent handles + informant to a conclusion, carrying the strength it confers
and the bindings of the firing that produced it. A conclusion is IN if it has a
valid justification and is not defeated. The **record store** holds it; the JTMS
holds only the part belief is computed from (`jtms/graph-just`, which drops the
bindings). See [nmtms.md](nmtms.md).

## K

**`kb-diff`** ![kb](../.github/badges/cat-kb.svg): What two KBs disagree about, as
content: `{:added :removed :moved :belief-changed}`, keyed on the canonical sentence,
its context and its strength and never on a handle — so a KB reloaded from its own
text export diffs empty. `:moved` is one sentence in a different context and
`:belief-changed` one stored in both and believed in one, which is what a defeated
default reads as. Premises and derived sentexes alike, told apart by `:premise?`;
justifications, provenance and handles are not compared. See [api.md](api.md).

**Kind** ![kb](../.github/badges/cat-kb.svg): The EDN kind of a **Value** — `string`, `number` with
`integer` below it, `symbol`, `keyword`, `boolean`, `character`. Decidable from the value
itself, which is why the kinds sit in the `genl` lattice and why `quotedArg` is checked
and never entailed. See [argtypes.md](argtypes.md).

## L

**Labeling** ![asp](../.github/badges/cat-asp.svg): One optimal answer set of a
`Program`, written into a context: `do/labeling` commits one inside `Ctx` as `:monotonic`
copies, checked against the brave/cautious classification of the same dilemmas, and
`do/label` writes each as an inert context. See [labeling.md](labeling.md) and
[solving.md](solving.md).

**Lane** ![kb](../.github/badges/cat-kb.svg): A consumer of a declaration that is wired
per spelling and **fails silently** when a spelling is left out of it — the unit a Facet
names and a Mark family has to agree about. `facet-contract`'s `:lane?` says which facets
are ones: `:retriggers` is not, because a re-check posting is one line inside one Arm
rather than a wiring of its own, and `:query-only` and `:inert` are not, because a
classification of the whole term is nothing a family can differ about. The scale is a
subsystem's whole reading of the declaration — the merge lane, the arbitration lane. A
family joined to one in one spelling and not another is refused at namespace load as
`:family-lane`. See [predicates.md](predicates.md#refused-at-namespace-load).

**`lessThan` / `greaterThan`** ![inference](../.github/badges/cat-inference.svg):
Evaluable arithmetic comparators, unbounded-arity — a ground chain
`(lessThan 1 2 3)` is checked end to end. `greaterThan` is stored as reversed
`lessThan`. See [inference.md](inference.md).

**Levels** ![inference](../.github/badges/cat-inference.svg): The lookup-to-query
stack — eight levels (`lookup`), each adding exactly one mechanism to the one
below, from raw index handles to full backchaining. `escalate` finds the
cheapest level that answers. See [levels.md](levels.md).

**Literal** ![kb](../.github/badges/cat-kb.svg): A **Predication** or its
negation. What a `LiteralSentex` holds — the `:sentence` slot carrying the predication,
or `(not S)` for its negation, whose head `not` says which literal it is. A rule's
antecedent is a vector of literals. Also a `reflection.txt` collection, `literal`, in the
expression-kind lattice below `formula` — documentary, since
nothing in the engine classifies a compound by its shape. The `LiteralSentex` record is
the machine-stratum representation of a member of it. See
[canonicalization.md](canonicalization.md).

**LiteralSentex** ![kb](../.github/badges/cat-kb.svg): The sentex record for a
literal — a fact or its negation, a metadata declaration, or a query pattern —
holding only `[sentence context id strength]`. Split from `RuleSentex` so a
fact does not carry the rule-only slots. A *literal* is a signed predicate
application (a closed predication or its negation); the record admits either sign — a
negative literal's sentence is `(not S)` — so the name is `Literal`, not `Atomic`. See
[canonicalization.md](canonicalization.md).

**Locality** ![tms](../.github/badges/cat-tms.svg): The JTMS invariant that no
operation recomputes the whole graph — every relabel is scoped to the affected
region with the rest held fixed as a boundary. A least fixpoint over the region
equals the global one. See [nmtms.md](nmtms.md).

## M

**Mark family** ![kb](../.github/badges/cat-kb.svg): Spellings of one declaration that must move
together because more than one lane acts on them — `functional` and `functionalInArg`,
or the four argument constraints. Named once on each spelling so a third reaches every
lane at once; a family is not a storage kind, its spellings caching differently. See
[predicates.md](predicates.md).

**Membership fluent** ![kb](../.github/badges/cat-kb.svg): The fluent `(f subject type)`
of a binary fluent function `f` — the state in which `subject` is an instance of `type`,
initiated and terminated by events and read with `holdsAt`.
`vaelii.core/membership-fluent-violations` reports a moment where one subject holds two
types a declaration separates. See [time.md](time.md#membership-fluents).

**Meta-sentex** ![kb](../.github/badges/cat-kb.svg): A sentex whose sentence names
another stored sentex by `(sentexHandle H)`, as `except`, `exceptWhen` and `defeat` do.
See [api.md](api.md) and [exceptions.md](exceptions.md).

**`meta_metatype`** ![kb](../.github/badges/cat-kb.svg): A third-order type — its instances are metatypes, one order above `metatype` on the metatype-order ladder. See [taxonomy.md](taxonomy.md).

**Metatype** ![kb](../.github/badges/cat-kb.svg): A type of types — its members
are types themselves, reified under the `predicate` meta-ontology. A
`disjoint_metatype`'s members are pairwise disjoint. See [taxonomy.md](taxonomy.md).

**Metric time** ![qr](../.github/badges/cat-qr.svg): Numeric bounds on
durations and distances between instants, closed by all-pairs shortest paths
rather than by a composition table — a simple temporal problem, deliberately not
a relation algebra. `vaelii.impl.stp`, registered as `:metric-time`. See
[stp.md](stp.md).

**Middle context** ![kb](../.github/badges/cat-kb.svg): The context of one middle
theory, one file under `resources/kb/middle/`. Each sees CxUniverse, and CxWell sees the
seven that state `(genlCx CxWell <context>)`. See [contexts.md](contexts.md).

**Migration** ![kb](../.github/badges/cat-kb.svg): The equality-merge step that
gives every sentex containing a retired term a rewritten twin under the
representative, derived and justified by the original plus the equality, and
re-canonicalized rather than textually substituted. See [equality.md](equality.md).

## N

**Naming invariants** ![kb](../.github/badges/cat-kb.svg): The role conventions —
predicates camelCase at arity 2 and above, individuals CapitalCamelCase with underscores
and hyphens allowed, types snake_case (unary predicates) and senses, contexts
`Cx`-prefixed CapitalCamelCase with underscores and hyphens allowed, lexemes in the `lex`
namespace. `assert` rejects a bad name under the `:strict` policy. See
[naming.md](naming.md).

**NAT** ![kb](../.github/badges/cat-kb.svg): A non-atomic term `(F a…)` — a
function application denoting an entity. Two readings, by declaration. Under
`(reifiable_function F)` it denotes an object and is **reified** into an opaque
`nat/`-namespaced constant before it reaches the index. Under
`(unreifiable_function F)` it stays **structural**, a compound to be evaluated. Named
as a `core.txt` collection by `non_atomic_term`, below `non_atomic_expression` and
`denotational_term` in `reflection.txt`. See [nat.md](nat.md).

**`negates`** ![kb](../.github/badges/cat-kb.svg): `(negates P Q)` says no argument list
satisfies both relations, read down `genl` on both sides. Two tuples of one argument list
under the two sides are a **Nogood**, and a ground `(not (Q a …))` is answered from a
believed tuple of the other side. `disjoint` is the declaration for two types. See
[taxonomy.md](taxonomy.md#predicate-metadata).

**Negation as failure (NAF)** ![inference](../.github/badges/cat-inference.svg):
Closed-world negation. `(unknown S)` holds iff `S` is not derivable;
`(thereExists ?x S)` existentially closes and projects. Ground/closed only,
never stored, and a negative stratification edge in a rule body. See
[naf.md](naf.md).

**Nogood** ![tms](../.github/badges/cat-tms.svg): A set of sentexes IN in the network that
cannot all hold — a `(not X)` alongside an `X` wherever some context
sees both, a definitional clash, the three claims an `anti_transitive` chain forbids, or
two tuples a `negates` declaration rules out together.
Placed by `settle` at its **Vantage**s as a **`contradicts`**, with a **`defeat`** of the
weakest member where one is weakest on defeat-class; never thrown. See
[nmtms.md](nmtms.md).

**`non_atomic_expression`** ![kb](../.github/badges/cat-kb.svg): The `reflection.txt` collection of expressions
with parts, written `(op a…)` — an operator applied to arguments. `formula` and
`non_atomic_term` are below it and disjoint: a predication when `op` is a predicate, and
a **NAT** when it is a function. Documentary: no reader classifies a compound argument by
its shape, so an `arg` or `quotedArg` declaration naming it stores and convicts nothing.
See [argtypes.md](argtypes.md).

**`not`** ![kb](../.github/badges/cat-kb.svg): First-class negation. A `(not S)` is
stored with its one head `not`, double negation eliminated, and that head is the
literal's sign (`sentex/negative?`); the trie keys it under `:false`. See
[canonicalization.md](canonicalization.md).

**`nowhere_never`** ![kb](../.github/badges/cat-kb.svg): An entity in no space and at no time — below both `aspatial` and `atemporal`, and so neither physically nor mathematically located. An expression or a language is one; the line y=x is not, being located in the Cartesian plane. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

## O

**`observedThrough`** ![kb](../.github/badges/cat-kb.svg): `(observedThrough F M)` —
every event that initiates or terminates fluent `F` is stated up to the latest clock reading
on moment `M`, the fluent's observation watermark. `holdsSince` and `holdsFor` measure a
stretch to that watermark and never past it. See [time.md](time.md).

**Open predication** ![kb](../.github/badges/cat-kb.svg): A **Predication** in which a variable occurs free,
such as `(dog ?x)`: true or false only once the variable has a value, so never stored as a
fact. A `reflection.txt` collection too, `open_predication`. See [naming.md](naming.md).

**Operation log** ![backend](../.github/badges/cat-backend.svg): The file a
`:disk-snapshot` or `:pg-snapshot` KB opened with `:oplog?` records each outermost public write into, as
the call that made it — the operation's name, its arguments, and the clock, creator and
dynamic bindings the call reads beyond them (`vaelii.impl.oplog`). A write nested inside another appends no frame. A seal-class or
configuration call, an argument nippy cannot freeze, a change-feed listener's write, or a
record write outside every operation marks the log unusable until the next **seal**. A
restore replays the frames of the current generation over the images the seal wrote,
checking each replayed write against the record stored at its handle; an open with
`:oplog?` restores first and rebuilds from the records only when the restore declines.
See [storage.md](storage.md#the-operation-log).

**`or`** ![kb](../.github/badges/cat-kb.svg): The disjunction connective, legal in a
rule **antecedent** and nowhere else. It never reaches a stored sentence: the
rule is polycanonicalized into one rule per alternative, distributed to DNF and
capped at 16. A disjunctive *conclusion* is a choice rather than a derivation and
is written with `set/assumptionRule` ([solving.md](solving.md)); a disjunctive
*goal* is refused, a read normalizing to one conjunction. See
[canonicalization.md](canonicalization.md).

**Order independence** ![tms](../.github/badges/cat-tms.svg): The JTMS invariant
that the same knowledge asserted in any order yields the same beliefs — belief
is computed from state, and every tie-break keys on content, never on handle id.
See [nmtms.md](nmtms.md).

**`orthogonal`** ![kb](../.github/badges/cat-kb.svg): States three things together: the
two types are not disjoint, the first is not a `genl` of the second, and the second is not
a `genl` of the first. It does not say that anything is an instance of both, and it
exempts the pair from no separation. Symmetric. A separation of the pair a reader sees,
a `genl` edge between the two, or the one type named twice contradicts it. The clash is
read by strength: two `:default` statements are a dilemma, and a `:monotonic` separation
or edge defeats a `:default` declaration. It is also the declared witness of
the `:orthogonal` subsumption status. `siblingDisjointException` is a `genl` of it, so a
stored exception answers `(orthogonal a b)` and is read as one. See
[taxonomy.md](taxonomy.md).

## P

**`partitionedByType`** ![kb](../.github/badges/cat-kb.svg): `(partitionedByType ?whole ?classifier)` says that the members of a classifier partition a whole, e.g. `(partitionedByType tangible origin_type)` for `made` and `natural`. `(genl partitionedByType separatedByType)` lets the `separatedByType` rules place each member under the whole and separate every two members. No rule draws the coverage half, so a `covering` stated beside the fact carries it. See [taxonomy.md](taxonomy.md).

**`partOf`** ![kb](../.github/badges/cat-kb.svg): `(partOf ?part ?whole)` says that one thing is a part of another, of any kind. `partOf` is transitive and reflexive, both its positions declare `thing`, and the KB states that it is not antisymmetric. `tangiblePartOf`, `permanentPartOf`, `partOfRegion`, `subSituationOf` and `subintervalOf` are below it by `genl`, so a fact of any of the five answers `partOf`. A `partOfRegion` or `subintervalOf` tuple the RCC-8 or interval network entails answers `partOf` too, and a proper one answers `properPartOf`. Its proper reading is `properPartOf`. Every spec of `partOf` is reflexive or below `properPartOf`. See [taxonomy.md](taxonomy.md).

**Path consistency** ![qr](../.github/badges/cat-qr.svg): The fixpoint that
tightens a constraint network: for every triple, intersect the constraint on a
pair with the composition of the two constraints reaching it through the third,
until nothing narrows. A *greatest* fixpoint, so it removes rather than adds,
and it is order-independent. See [qcn.md](qcn.md).

**Pattern** ![inference](../.github/badges/cat-inference.svg): A **Formula** with `?x`
variables, which the engine matches against stored sentexes and does not take as a claim. Never stored as a non-rule
sentence — `checks/check-ground` refuses that — so a pattern reaches the engine only as a
goal or inside a rule. See [inference.md](inference.md).

**`permanentPartOf`** ![kb](../.github/badges/cat-kb.svg): `(permanentPartOf ?part ?whole)` says that one thing is a part of another that could not stop being one while both exist, e.g. a region inside a region. `permanentPartOf` is time-invariant, transitive and reflexive, both its positions declare `thing`, and it is below `partOf`. `partOfRegion` and `subSituationOf` are below it, and `tangiblePartOf` is not, since a wheel can come off a car. See [taxonomy.md](taxonomy.md).

**`physical`** ![kb](../.github/badges/cat-kb.svg): An entity with a location in the physical space of our universe. A region of physical space is physical; the line y=x, located only in the Cartesian plane, is not. Below `spatial`; `spatiotemporal` is below it. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

**Placement context** ![inference](../.github/badges/cat-inference.svg): Where a
forward-derived sentex lands — the maximal contexts that see the firing rule and
all its antecedent facts (`maximal-common-descendant-contexts`), where no `except`
hides one of them (`res/exception-aware-placements`). Possibly several, possibly none.
A placed nogood and a guard defeat take the same placement over what they read, and no
placement reads a `defeat`. See [contexts.md](contexts.md).

**Plan (conjunctive query planning)** ![inference](../.github/badges/cat-inference.svg):
The order a conjunction's literals run in. The generators split into blocks of
literals connected by shared variables; each block is ordered on the expected join size
under the bindings in hand (sideways information passing), and the blocks are ranked by
the transposition law, `s/(n−1)` descending. Deferred, waiting and recursive literals
are placed by readiness rather than by cost. The cost model reads the count-aware trie.
See [inference.md](inference.md#conjunctive-query-planning-vaeliiimplplan).

**Polarity** ![kb](../.github/badges/cat-kb.svg): Which of the two literals a
predication makes — positive, or negative under a `not`. Read off the head `not` of
the stored sentence (`sentex/negative?`) and kept in the index. **Not** belief, which is
IN/OUT and a separate question. See [canonicalization.md](canonicalization.md).

**Polycanonicalization** ![kb](../.github/badges/cat-kb.svg): Storing one written
rule as several, so a connective that is not about one rule never reaches a
record. Two causes: a conjunctive consequent splits per conjunct
(`(implies A (and C1 C2))`), and a disjunctive antecedent distributes per
alternative (`(implies (or A B) C)`); together they store the product. `assert`
returns the vector of handles whenever a rule expanded. See
[canonicalization.md](canonicalization.md).

**`positiveExample` / `negativeExample` / `borderlineExample`** ![kb](../.github/badges/cat-kb.svg):
The example vocabulary of `core.txt`. The second argument is the example as a quoted
sentence: `(positiveExample ip_address (Quote (ip_address "192.0.2.1")))` states a true
example of a term's usage, `negativeExample` a false one, and `borderlineExample` one
deliberately on the edge. The engine reads none of them. `curation_test` asks the quoted
sentence in the example's own context: a `positiveExample`'s must be provable there, a
`negativeExample`'s must not be (unknown is enough), and a `borderlineExample`'s is not
checked. The example names no sentex, so none of the three is
`target_following_predicate`. Each has a string sibling, `positiveExampleComment`,
`negativeExampleComment` and `borderlineExampleComment`, whose second argument carries
the example as text, for an example that is not a sentence the KB can state or prove.
See [predicates.md](predicates.md).

**`predAll` family** ![kb](../.github/badges/cat-kb.svg): The eight relations that
quantify one argument position of a binary predicate and fix the other, in three
classes. The *Instance* pair (`predAllInstance` / `predInstanceAll`) is a rule generator
and produces inference. The *Exists* four are inert records beside a sanctioned
placeholder functor, audited on demand for the members with no filler. The *Specified*
pair (`predAllSpecified` / `predSpecifiedAll`) is an on-demand integrity audit reporting
the instances with no determinate filler — binary, the filler's required type derived
from the predicate's own slot contract rather than restated, and a predicate with no
visible slot typing reported as an explicit declaration-contract gap. `typeAllSpecified`
is the Specified pair's counterpart for a classification: every instance must be believed
a member of some member of a classifier
([integrity.md](integrity.md#what-a-type-specified-finding-means)). See
[predall.md](predall.md).

**Predicate extent** ![backend](../.github/badges/cat-backend.svg): The count trie
`[:predicate-extent … [pred ctx]]` — every fact by functor, any arity, either polarity,
with the contexts that state one as its node's children — read via
`sentexes-with-functor` / `count-with-functor`, and scoped to a reader's ancestor set
through `sentexes-with-args`. See [indexing.md](indexing.md).

**Predication** ![kb](../.github/badges/cat-kb.svg): A predicate applied to terms — `(dog Muffet)`, `(P ?x)`.
The base of the formula ladder, and open or closed alike, since the definition says
nothing about variables. A `reflection.txt` collection too, `predication`, partitioned into
`open_predication` and `closed_predication`. See [naming.md](naming.md).

**Premise** ![tms](../.github/badges/cat-tms.svg): An asserted datum held IN
unconditionally (subject to defeat/supersession), as opposed to a derived
conclusion resting on a justification. Carries an assumption strength. See
[nmtms.md](nmtms.md).

**`properCounterpart`** ![kb](../.github/badges/cat-kb.svg): `(properCounterpart ?predicate ?properPredicate)` says that `(?properPredicate x y)` holds exactly when `(?predicate x y)` holds and `(?predicate y x)` does not. A core.txt generator generates the definition for each pair, and the proper tuple needs a believed denial of the reverse tuple, not its absence. The other half, a proper tuple denying the reverse plain one, is a rule stated once at a family's root. Declared of `partOf` and `properPartOf`, and of each parthood relation and its proper reading. See [taxonomy.md](taxonomy.md).

**`properPartOf`** ![kb](../.github/badges/cat-kb.svg): `(properPartOf ?part ?whole)` says that one thing is a part of another and the other is not a part of it. Irreflexive, transitive, `thing` in both positions and below `partOf`. `properTangiblePartOf`, `properSubSituationOf`, `properPartOfRegion` and `properSubintervalOf` are below it. See [taxonomy.md](taxonomy.md).

**`properSubSituationOf`** ![kb](../.github/badges/cat-kb.svg): `(properSubSituationOf ?part ?whole)` says that one situation is a part of another and the other is not a part of it. Irreflexive, transitive, and below `subSituationOf` and `properPartOf`.

**`properTangiblePartOf`** ![kb](../.github/badges/cat-kb.svg): `(properTangiblePartOf ?part ?whole)` says that one tangible is a component of another and the other is not a component of it. Irreflexive, transitive, and below `tangiblePartOf` and `properPartOf`. See [inherit.md](inherit.md).

**Provenance** ![backend](../.github/badges/cat-backend.svg): The per-handle open
map kept beside a record — `:creator` / `:created` and any application fields —
so the record shapes stay fixed. Belief never reads it. See
[storage.md](storage.md).

**Prover** ![inference](../.github/badges/cat-inference.svg): A registered
answering strategy declaring `applicable?`, `est-bindings`, a `cost` tier,
`completeness`, and `solve`. Transitivity, disjointness, the predicate metadata and the
evaluables are all provers; `add-prover` extends the set. **None of them expands a
rule** — which is what lets a closed-world reader run the registry from inside a relabel
loop, and what makes `ask`'s cost a property of the goal rather than of the rule graph.
See [inference.md](inference.md).

**Published set** ![tms](../.github/badges/cat-tms.svg): What `settle-finish` hands
`preview`, the consequence report and the change feed: the **Touched set** plus the
handles a placed `defeat` moves with no relabel. See
[nmtms.md](nmtms.md#the-published-set).

## Q

**Query** ![inference](../.github/badges/cat-inference.svg): `query` / `query?` — the
public entry point for answering a goal, returning binding maps. One dial: `:max-depth`
says how
far to expand rules, and without one the read answers from what the registry reaches and
expands nothing. There is no default depth, since a bound decides which derivations
exist. Takes a goal — a formula, open or closed — or a **vector** of them (joining on shared
variables) at any depth. The believed-literal *match* is `sentexes-matching`, which is a
different question and returns sentexes. See [api.md](api.md),
[inference.md](inference.md).

**Query context** ![kb](../.github/badges/cat-kb.svg): One of `CxEverything`,
`CxInference` and `CxNothing` — a `Cx…` symbol naming a **way of reading** rather than a
place, resolved at the read entry point and refused at `assert` and in the `genlCx`
slots. A variable context is the same reading as `CxInference`. See
[contexts.md](contexts.md#the-query-contexts-reading-modes-wearing-a-contexts-spelling).

**`quotedArg`** ![kb](../.github/badges/cat-kb.svg): An argument-type declaration on the
argument **as a term** — its EDN kind (`string`, `number` with `integer` below it,
`symbol`) checked against a syntactic type, the mention twin of `arg`. `(quotedArg
name_of_guy 1 string)` refuses `(name_of_guy 5)`; checked, never entailed. See
[argtypes.md](argtypes.md).

## R

**Range restriction** ![kb](../.github/badges/cat-kb.svg): The rule
well-formedness rule (`rules/check-range-restricted`) that every consequent
variable must also appear in the antecedent, so a conclusion binds nothing free.
A head existential `(exists ?y C)` exempts the variables it marks and nothing
else, so a deliberate `∃` is allowed where a typo is still caught. See
[inference.md](inference.md), [skolem.md](skolem.md).

**RCC-8** ![qr](../.github/badges/cat-qr.svg): The region-connection calculus
of 8 base topological relations between two regions — disconnected, externally
connected, partially overlapping, equal, and the two proper-part relations with
their converses. `vaelii.impl.space`, registered as `:rcc8`. See
[space.md](space.md).

**Reach** ![inference](../.github/badges/cat-inference.svg): The terms a preserved
argument position licenses a claim for: the closure of the goal's term at that position
under the union of the relations its `transitiveInArg` / `transitiveInArgInverse`
declarations name. A stored claim bears on a ground goal when its argument tuple lies in
the product of the reaches. See [inherit.md](inherit.md).

**Read walk** ![tms](../.github/badges/cat-tms.svg): What a belief-filtered read at a
context runs (`exc/defeat-hidden-fn`): over the asked handle's justification
ancestors, it forces OUT each target a **`defeat`** in force there names, and for belief
each target an **`except`** in force there names too, drops the
justifications a guard defeat covers, and reads the handle's label with
`jtms/region-in`. Its memo lives for one read. See
[nmtms.md](nmtms.md#a-nogood-placed-as-a-conclusion).

**Reasoning image** ![tms](../.github/badges/cat-tms.svg): The whole **reasoning state** a
`:disk-snapshot` KB writes beside its records (`vaelii.impl.reasoning-image`): the dense
network, the taxonomy, and the KB atoms recovery fills. The next open installs it in place
of `recover` when its manifest — the records' fingerprint, the **source identity** and the
belief policies — equals the KB's, and discards all of it otherwise. See
[storage.md](storage.md#the-reasoning-image).

**Reasoning state** ![tms](../.github/badges/cat-tms.svg): What a KB holds in memory to
answer from, as one `Reasoning` value in a volatile (`vaelii.impl.types.reasoning`): the
belief network, the taxonomy, and every atom a recover or a settle fills. Not a store —
`recover` rebuilds it from the records, as `reindex` rebuilds the index, and a **belief
image** is one written to a directory. See [storage.md](storage.md#the-reasoning-image).

**Record** ![backend](../.github/badges/cat-backend.svg): The stored shape of a sentex — a
`LiteralSentex` or a `RuleSentex` — as distinct from the knowledge it holds. See
[storage.md](storage.md).

**`recover`** ![backend](../.github/badges/cat-backend.svg): Rebuild the taxonomy
and JTMS from the durable stores after a restart, ending in a `settle` so belief
is applied consistently either side of a restart. See [storage.md](storage.md).

**Reference** ![kb](../.github/badges/cat-kb.svg): The sentence of a stored sentex,
written at a position a `quotedArg` or `quotedArgAndRest` declaration types
`sentex_handle_term`, or at one of a `target_following_predicate` that `(arg P n sentence)`
declares, as `(ist Cx S)` or a bare
`S` in the writing context. `assert` stores the sentex's
`(sentexHandle H)` in its place and refuses a reference no stored sentex answers
(`:unresolved-reference`). See
[canonicalization.md](canonicalization.md#a-reference-to-a-stored-sentex).

**Refusal** ![kb](../.github/badges/cat-kb.svg): An `ex-info` thrown instead of accepting —
at an entry point, or at a namespace load, carrying a `:type` keyword the caller
discriminates on.
The vocabulary is closed by hand: `type_contract_test` asserts every one, `refusal_types_test`
demands each be provoked by a test and looked up in a page, and
[troubleshooting.md](troubleshooting.md) is the index. Distinct from a `violations` entry,
which is filed and moves no belief, and from a Nogood, which is arbitrated rather than
thrown. A new `:type` is caller-visible vocabulary and owes a changelog entry; reusing
`:bad-table-entry` with a fresh `:mismatch` is the cheaper move, and the `:mismatch`
values are a closed vocabulary of their own, asserted beside the `:type` one. See
[troubleshooting.md](troubleshooting.md).

**Region (relabel scope)** ![tms](../.github/badges/cat-tms.svg): The forward consequence closure
of what changed — the scope a relabel is confined to, with everything outside
held fixed as a boundary. See [nmtms.md](nmtms.md).

**Region (spatial)** ![qr](../.github/badges/cat-qr.svg): A region of space — what
RCC-8's eight base relations hold between. A declared collision with the JTMS one, and
nothing else. See [space.md](space.md).

**Reified constant** ![kb](../.github/badges/cat-kb.svg): The opaque symbol a
ground **NAT** is minted as, `nat/a…` in argument position and `cx/a…` in a context slot,
named by a hash of its expression. Its **bookkeeping** is its `natFormula` map plus what
the mint wrote about it: the materialized result types, the `genlResult` edges and the
correspondence projection.
A **placeholder** is the constant minted for an application of a function with a
corresponding predicate. A `:monotonic` value retires it by a merge, and beside a
`:default` value its uses take **copies**, derived restatements with the value in its place. A constant is an **orphan** when every stored sentex naming it is its
own bookkeeping or a record the argument-type entailment derives off that bookkeeping
alone, and the orphan sweep then retracts it. A constant is **writer-spelled** when a
premise in CxUniverse maps it to an expression whose content name is another constant; a
term operation restates its map as written. See [nat.md](nat.md).

**`reindex`** ![backend](../.github/badges/cat-backend.svg): Rebuild the index store
(the trie, secondary roots, rule index, exception re-check index, and term index)
wholesale from the
records, then recover — the repair for a stale on-disk index layout. See
[indexing.md](indexing.md).

**`relation`** ![kb](../.github/badges/cat-kb.svg): The common parent of
`predicate` and `function` — every operator that may be applied to arguments. The two
specializations remain disjoint: a predicate holds or fails; a function denotes or
evaluates to a value. See [taxonomy.md](taxonomy.md#relations-and-arity-policy).

**Relation algebra** ![qr](../.github/badges/cat-qr.svg): `{:universe :identity
:compose :converse}` — the base relations, the diagonal, the composition table
and the converse map. A parameter to one engine rather than a reasoner of its
own, which is why a new calculus is a table and a prover. See [qcn.md](qcn.md).

**Representative** ![kb](../.github/badges/cat-kb.svg): The elected head of an
equivalence class — the head of the `rewriteOf` chain, else the lexicographically
smallest symbol. Content-keyed, so it cannot depend on arrival order. See
[equality.md](equality.md).

**Rete / TREAT** ![inference](../.github/badges/cat-inference.svg): The opt-in
alpha network that keeps facts in RAM indexed by argument value, answering a
non-trigger antecedent's join by hash lookup instead of a trie rescan. Off by
default behind `chain/*matcher*`. See [inference.md](inference.md).

**`rewriteOf`** ![kb](../.github/badges/cat-kb.svg): A directional equality —
`(rewriteOf P D)` marks `D` deprecated and migrates onto `P`. It names the
representative and, being about spelling, may relate any terms. See
[equality.md](equality.md).

**Rule index** ![backend](../.github/badges/cat-backend.svg): The predicate index
keying rules by their antecedent *and* consequent predicates — both sets
complete whatever the direction — so "what could conclude P?" is answerable
without a scan. See [indexing.md](indexing.md).

**RuleSentex** ![kb](../.github/badges/cat-kb.svg): The sentex record for an
implication: `[context id strength]` and the rule-only slots `[antecedent consequent
varmap engines defeasible effect]`, and no `sentence` —
`sentex/sentence-of` builds the `implies` form from the antecedent and consequent. Indexed
additionally by antecedent/consequent predicates. See [inference.md](inference.md).

**Run file** ![kb](../.github/badges/cat-kb.svg): A `.vae` file of KB forms in the text KB
format and directives written as EDN tags (`#base`, `#context`, `#include`, `#show`,
`#truth`). `lein cli run` runs one. See
[operations.md](operations.md#run-files).

## S

**`sameAs`** ![kb](../.github/badges/cat-kb.svg): The OWL equality over
individuals — reflexive, symmetric, transitive — feeding the one equivalence
closure; neither name is deprecated. See [equality.md](equality.md).

**Scenario** ![qr](../.github/badges/cat-qr.svg): One concrete arrangement
consistent with a network — a single base relation per pair, where the network
holds sets. Found by backtracking search over the tightened network, and a
function of the facts alone, so it is repeatable.
`core/qualitative-scenario` / `qualitative-scenarios`. See
[scenario.md](scenario.md).

**Scoped defeat** ![tms](../.github/badges/cat-tms.svg): A nogood's member a placed `defeat`
hides. Every defeat is scoped: the member keeps its IN label in the network, and a reader
at or below the nogood's **Vantage** where the defeat is in force does not believe the
loser or whatever rests only on it. See
[nmtms.md](nmtms.md#a-defeat-is-scoped-to-its-vantage).

**Seal** ![backend](../.github/badges/cat-backend.svg): The point an **operation log**
starts again from (`vaelii.impl.seal`): the index image and the reasoning image, written
together, then a `seal.nippy` naming the new generation, the records watermark and the
two fingerprints the images carry, then the log truncated to a header for that
generation. A restore installs the images against the seal's fingerprints and replays
only frames of its generation. `vaelii.core/seal` takes one on the caller's cadence. See
[storage.md](storage.md#the-operation-log).

**Secondary roots** ![backend](../.github/badges/cat-backend.svg): The three
single-level index roots the trie's left-to-right narrowing cannot supply —
context `[:context-root]`, functor `[:predicate-extent]`, and argument-position
`[:argument-root]`.  The context root is a set whose cardinality is its own count; the
other two are count tries ending in the context. See [indexing.md](indexing.md).

**`seeAlso`** ![kb](../.github/badges/cat-kb.svg): A curation cross-reference —
`(seeAlso a b)` points a reader from term `a` to term `b`. **Directional**: the reverse is
a separate assertion, never an implied one. Documentation vocabulary beside `comment`,
read by a browser and by no inference path. See [predicates.md](predicates.md).

**Semi-naive** ![inference](../.github/badges/cat-inference.svg): The forward-
chaining evaluation strategy — only newly-derived facts trigger the next round
of rule firings, rather than rejoining the whole KB each pass. See
[inference.md](inference.md).

**Sentence** ![kb](../.github/badges/cat-kb.svg): A closed **Formula** — one with no free variables.
Every stored sentex holds one: a non-rule sentence must have no free variable
(`checks/check-ground`), and a rule's variables are implicitly universal. A
possibly-open goal is a **Pattern**, not a sentence. The `:sentence` slot keeps the
readable form for display and matching. A `core.txt` collection too, `sentence`. See
[canonicalization.md](canonicalization.md).

**Sentex** ![kb](../.github/badges/cat-kb.svg): The unit of knowledge — a
*sentence* plus the *context* it holds in. Every sentex is in exactly one
context; a rule is a sentex too. See [contexts.md](contexts.md).

**`separatedByType`** ![kb](../.github/badges/cat-kb.svg): `(separatedByType ?whole ?classifier)` says that each member of a classifier is a subtype of a whole and that no instance of one member is ever an instance of another, at any time. It claims no coverage, so an instance of the whole in no member violates nothing. A core.txt generator places each member under the whole, a core.txt rule concludes `(disjoint_metatype ?classifier)`, which separates every two members, and `(genlInverse separatedByType typeGenl)` answers each fact as `(typeGenl ?classifier ?whole)`. `(genl partitionedByType separatedByType)` makes every partition by a classifier a separation by it. See [taxonomy.md](taxonomy.md).

**`settle`** ![tms](../.github/badges/cat-tms.svg): The post-chaining fixpoint
that relabels belief, resolves each nogood on defeat-class, and re-evaluates
queued `exceptWhen` exceptions until the blocked set stops moving. See
[nmtms.md](nmtms.md).

**`sibling_disjoint`** ![kb](../.github/badges/cat-kb.svg): Marks a collection so its
`genl`-specializations share no instance pairwise, unless one is a genl of the other —
the `disjoint_metatype` clique keyed off the genl closure, consulted not stored,
belief-following, and raising contradictions through the same JTMS/ASP path as
`disjoint`. Covering is out of scope. See [taxonomy.md](taxonomy.md).

**`siblingDisjointException`** ![kb](../.github/badges/cat-kb.svg): Exempts one pair of
types from the separation marks — a `sibling_disjoint` parent, a `disjoint_metatype`, a
`partition` or `separating` declaration — pair-local and read at the reader. A stated
`disjoint` is no mark, so a `disjoint` over the pair or over a supertype of each
contradicts it. Symmetric. `core.txt` states
`(genl siblingDisjointException orthogonal)`: an exception states an `orthogonal` pair, and
a `genl` edge between its two types is a clash of the orthogonal it entails. The exemption
is the exception's alone; an `orthogonal` exempts nothing. See
[taxonomy.md](taxonomy.md#disjointness).

**Sideways information passing** ![inference](../.github/badges/cat-inference.svg):
Costing each conjunct under the bindings the already-chosen literals will
produce, so the plan reflects the fan-out a literal actually runs with. See
[inference.md](inference.md).

**Sign** ![qr](../.github/badges/cat-qr.svg): One of the three values
`SignNegative` / `SignZero` / `SignPositive` a quantity takes — jointly
exhaustive and pairwise disjoint over the reals, so a *set* of them is a
constraint and its complement a refutation. `signOf` states one;
`qualitativeSum` / `qualitativeDifference` / `qualitativeProduct` compute with
them, and `greaterInMagnitudeThan` settles the one ambiguous entry in the
addition table. See [sign.md](sign.md).

**Skolemization** ![inference](../.github/badges/cat-inference.svg): Replacing
a rule conclusion's existential variable with a term built from the variables
the antecedent bound, so the same binding names the same witness twice and a
re-derivation does not mint a second one. See [skolem.md](skolem.md).

**Solve rule** ![asp](../.github/badges/cat-asp.svg): A rule wrapped
`set/solveRule`, which a `do/label` solve runs as a normal rule `h :- body`. The solve
grounds it forward over the atoms that can become true — the ground choice heads and what
earlier firings concluded — and hands each ground instance to the solver, which decides
per answer set which derived atoms hold. Nothing a firing concludes is stored. The
rule's direction wrappers say how it runs in base. See
[solving.md](solving.md#solverule--a-derived-atom-inside-a-solve).

**Source identity** ![backend](../.github/badges/cat-backend.svg): The digest of
the engine definitions that derive belief (`vaelii.impl.source-identity`). It covers the
top-level forms reachable from `open-kb`, `recover` and the write entry points that derive
belief in a session (the `:replay` writes), each symbol resolved through its namespace's `ns` form, plus the forms
that run without a direct call: methods, protocol extensions, records and forms that define
no var. Each form is read with comments, docstrings and reader positions removed, and the
jar names of the libraries the engine namespaces load are included. A **reasoning image** is installed only
by a build whose source identity equals the one the image was written under. An `import!`,
`clear!` or `load-text!` is outside it: what each leaves is records, which the image's
records fingerprint covers. See [storage.md](storage.md).

**`spatial`** ![kb](../.github/badges/cat-kb.svg): An entity with a location in some space — physical space, or a mathematical one such as the Cartesian plane, where the line y=x is located though it has no location in the world. `spatial` and `aspatial` partition `thing`, and every argument of the spatial calculi is declared at `spatial`. See [space.md](space.md).

**`spatiotemporal`** ![kb](../.github/badges/cat-kb.svg): An entity with a location in physical space and time — a physical object, a region, a place. Below both `physical` and `temporal`, and so below `spatial`. By definition the intersection of `physical` and `temporal`; `core.txt` places it by `genl` edges, so a thing stated `physical` and `temporal` is not concluded `spatiotemporal`. See [space.md](space.md).

**Spurious miss** ![backend](../.github/badges/cat-backend.svg): A miss of a
derived-state row whose recompute returns the value a write retired: the write retired
an entry whose inputs it did not change. Counted while the derived-state instrument runs.
See [caches.md](caches.md#spurious-misses).

**Stratification** ![inference](../.github/badges/cat-inference.svg): The
well-formedness rule that a rule set must have no cycle through negation — `wff`
refuses an `exceptWhen` (or a `genl`/`genlCx` edge) that closes one. A
purely positive cycle is ordinary recursion. See [exceptions.md](exceptions.md).

**Strength** ![tms](../.github/badges/cat-tms.svg): The assumption strength of a
premise / the class a justification confers — exactly two, `:monotonic` >
`:default`. It propagates from the antecedents: a conclusion is never stronger
than what it rests on. See [nmtms.md](nmtms.md).

**`subSituationOf`** ![kb](../.github/badges/cat-kb.svg): `(subSituationOf ?part ?whole)` says that one situation is a part of another. `subSituationOf` is transitive, reflexive and below `permanentPartOf`, and its proper reading is `properSubSituationOf`. A part's time is within its whole's time, and two situations sharing a time are not thereby parts of one another.

**Subsumption (rules)** ![inference](../.github/badges/cat-inference.svg): One rule
covering another — a substitution σ making the covering rule's antecedents a subset of the
covered rule's and its consequent the covered rule's conclusion, so it fires wherever the
covered rule does and concludes at least as much. Predicate-genl aware in both halves and
in opposite directions: an antecedent is covered by one on a *spec*, a consequent covers
one on a *genl*. A reading (`kb-quality`'s `:subsumption`), never a rewrite — nothing is
retracted. See [quality.md](quality.md); the matching-time relation it is built out of is
[inference.md](inference.md)'s predicate subsumption.

**Subsumption status** ![kb](../.github/badges/cat-kb.svg): The relationship of one type
to another in the genl hierarchy, as `subsumption-status` classifies it: `:genl` (the
first type is a subtype of the second), `:spec` (the converse), `:coextensional` (each is
`genl` the other), `:disjoint` (provably no shared instance), `:orthogonal` (a stated
`orthogonal` or `siblingDisjointException`, or a shared instance or a shared subtype not
provably empty, with neither subsumption nor disjointness),
`:unknown` (none of these is provable), or `:inconsistent` (two or more of them at once).
`disjointness-audit` runs the classification over every unordered pair of the types
visible from its vantage context (default `CxWell`, so no opt-in theory's type is
swept), leaving out each `genl` node for which `relation?`
answers true there (a stored arity of two or more), and its
`:unknown` pairs are the candidates for a missing `disjoint` or `orthogonal` declaration.
See [taxonomy.md](taxonomy.md).

**Subsumptions (justification)** ![tms](../.github/badges/cat-tms.svg): The
`[sub super]` predicate pairs a rule firing matched a fact to a literal through, stored on
its justification under `:subsumptions`; absent for a firing that matched every literal on
its own key. Two firings that pair the same facts with different literals differ in them,
so they are two justifications. See [nmtms.md](nmtms.md).

**`successorTypeOrder`** ![kb](../.github/badges/cat-kb.svg): `(successorTypeOrder ?lower ?higher)` says that `?higher` is the next order up the metatype-order ladder from `?lower`, e.g. `(successorTypeOrder type metatype)`. `core.txt` states `(genlInverse successorTypeOrder typeGenl)`, so each fact answers the `typeGenl` goal with its arguments swapped. That edge is one inference path. Its functional marks are a second path, enforced by the generic functional chain, not by name. The irreflexive mark is read by the irreflexive check, which convicts a self tuple. See [taxonomy.md](taxonomy.md).

**Superseded** ![tms](../.github/badges/cat-tms.svg): The TMS state an equality
merge puts a stale spelling in — stored but not believed and not matching,
subtracting from reported belief rather than forced OUT, so its justified twin
survives. A superseded datum stays IN in the network and fires no rule, and a nogood
naming one keeps its placement. See [equality.md](equality.md).

**`surjective_predicate`** ![kb](../.github/badges/cat-kb.svg): `(surjective_predicate P)` — a **function
mark**: `P` is single-valued, total on its declared domain, and onto its declared range,
with nothing said about one-to-one. Derives `(functional P)`, enforced at the write, and
the `(predAllSpecified P D)` and `(predSpecifiedAll P R)` requirements off the `arg`
declarations, audited on demand. See [taxonomy.md](taxonomy.md).

**Swap edge** ![inference](../.github/badges/cat-inference.svg): An edge of the signed
closure that flips its parity bit: a `(genlInverse P Q)` edge, or either direction of an
`(inverse P Q)` declaration. A predicate reached over an odd number of swap edges is read
with arguments 1 and 2 exchanged. See [inference.md](inference.md#genlinverse-the-fan-with-the-arguments-swapped).

**Symmetric arguments** ![kb](../.github/badges/cat-kb.svg): A ground fact of a
symmetric predicate stores with its arguments sorted, so both orders dedup to one
sentex; a pattern is never reordered, and order-insensitive lookup probes both
orders at match time. See [canonicalization.md](canonicalization.md).

## T

**Tagged rule** ![inference](../.github/badges/cat-inference.svg): A rule wrapped in
`set/oneJustificationRule`, whose `:engines` hold `:one-justification`. A forward firing
of a tagged rule places nothing when a stored justification of the same rule for the
same conclusion covers it. See
[inference.md](inference.md#a-rule-that-stores-one-justification-per-conclusion).

**`tangible`** ![kb](../.github/badges/cat-kb.svg): An entity with mass — and so, necessarily, a location in space and time: below `spatiotemporal`. `tangible` and `intangible` partition `thing`. See [taxonomy.md](taxonomy.md#the-three-partitions-of-thing).

**`tangiblePartOf`** ![kb](../.github/badges/cat-kb.svg): `(tangiblePartOf ?part ?whole)` says that one tangible is a component of another, e.g. an engine of a car. `tangiblePartOf` is transitive, reflexive and below `partOf`, and its proper reading is `properTangiblePartOf`. `partType` is its type-level reading. See [inherit.md](inherit.md).

**Taxonomy** ![kb](../.github/badges/cat-kb.svg): The in-memory cache of the
`genl` / `genlCx` closures, the equality partition, the predicate metadata,
and the disjointness caches, reconciled each `settle`. Each reads the network's labels,
and a scoped read filters each supporter through the **Read walk**. See
[taxonomy.md](taxonomy.md).

**Term** ![backend](../.github/badges/cat-backend.svg): A name in the KB's vocabulary — what
the term index is keyed by and the term-name set holds. The logic sense is
spelled **Denotational term**. See [indexing.md](indexing.md).

**Term head** ![backend](../.github/badges/cat-backend.svg): The plain symbol heading a
term: the term when it is one, the functor of an application of one, and none for a
variable, a number or an application of a variable (`sentex/term-head`). Two terms whose
heads differ unify in no argument order, so the rule index files a rule under its consequent
arguments' heads and a goal reads only the rules its own heads do not exclude. See
[indexing.md](indexing.md#3-the-rule-index).

**Term index** ![backend](../.github/badges/cat-backend.svg): The inverted index
`[:term-index term] -> #{handles}` over every indexable subterm of a sentex's
connective-free content, so any sentex is findable by any term it contains
(`find-sentexes`). Numbers, strings, and variables are dropped. Every *symbol* is a
key at every depth; a ground **compound** is one between `*min-indexed-depth*` and
`max-indexed-compound`, and outside those it costs `find-sentexes` a narrowing on its
atoms plus a verify rather than a key. See [indexing.md](indexing.md).

**Term-name set** ![backend](../.github/badges/cat-backend.svg): The set of *names*
the term index is keyed by — the KB's vocabulary — held as one index key beside the
postings, so `terms` / `term-count` / `find-terms` cost the size of the vocabulary
rather than a walk over every record. A name enters with the first sentex to mention
it and leaves with the last. See [indexing.md](indexing.md).

**`termsRelated`** ![kb](../.github/badges/cat-kb.svg): A curation grouping —
`(termsRelated t1 t2 …)`, unbounded-arity, saying the named terms form one cluster so a
reader meeting one is pointed at the rest. Documentation vocabulary beside `comment` and
`seeAlso`, read by `describe`'s definitional block and by no inference path. See
[predicates.md](predicates.md).

**`thereExists`** ![inference](../.github/badges/cat-inference.svg): The
existential closer — `(thereExists ?x S)` projects `?x` out, so
`(unknown (thereExists ?x S))` reads "there is no `x` such that S". A conjunctive
`S` is joined, so one witness satisfies all of it. A standalone positive one
desugars to `S`'s conjuncts with `?x` a local matched variable. See
[naf.md](naf.md).

**`thing`** ![kb](../.github/badges/cat-kb.svg): The root of the `genl` type
hierarchy. A type need not reach it: arity, not a `genl` path, makes a unary predicate a
type ([naming.md](naming.md)). See [taxonomy.md](taxonomy.md).

**Touched set** ![tms](../.github/badges/cat-tms.svg): The handles the JTMS relabelled,
created or took OUT since the last `reset-touched!` (`jtms/touched`, `touched-in`,
`touched-new`, `touched-down`, `touched-up`, and the `-touched-out` protocol method), which `settle` clears when it finishes. A superset of the
handles whose belief moved. See [nmtms.md](nmtms.md) and
[defenses.md](defenses.md#the-touched-set-is-a-superset-not-the-flip-set).

**`transitiveInArg`** ![kb](../.github/badges/cat-kb.svg): `(transitiveInArg P n R)`
licenses carrying a claim about `P`'s *n*-th argument across an `R`-related pair,
along `R`'s arrow: a stored `(P … W …)` and `(R W A)` give `(P … A …)`, as Cyc's
`transitiveViaArg` does. `transitiveInArgInverse` carries it against the arrow — what
makes "the part of a wooden table is wooden" derivable from `tangiblePartOf` without a rule per
predicate. See [inherit.md](inherit.md).

**Transitivity** ![kb](../.github/badges/cat-kb.svg): `genl` and `genlCx` are
transitive through cached closures rather than rules, and a `(transitive P)` predicate
through metadata-driven provers. See [taxonomy.md](taxonomy.md).

**Trend** ![qr](../.github/badges/cat-qr.svg): Whether a quantity is falling,
steady or rising — the *sign* of its rate of change, stated as `(trendOf Q S)`.
Not a second theory: `(derivativeOf R Q)` names the rate, and the trend is that
rate's sign read at the other end of the edge, a constraint running both ways.
See [sign.md](sign.md).

**`type`** ![kb](../.github/badges/cat-kb.svg): A first-order type — its instances are individuals, `(dog Muffet)`. The base of the metatype-order ladder, below `metatype`. See [taxonomy.md](taxonomy.md).

**`type_type_by_order`** ![kb](../.github/badges/cat-kb.svg): The `disjoint_metatype` that partitions `fixed_order_type`, one member per order of type. The KB states three of the members: `type`, `metatype` and `meta_metatype`. See [taxonomy.md](taxonomy.md).

**`typeGenl`** ![kb](../.github/badges/cat-kb.svg): Higher-order `genl` — `(typeGenl ?classifier ?genl)` says every instance of `?classifier` is a spec of `?genl`. The rule stating its meaning is inert (the implementationNote on `typeGenl` in `core.txt`). Two paths read a `typeGenl` fact, both stated in `core.txt`: `transitiveInArgInverse` carries it down `genl` in argument 1, and `(predAllSpecified typeGenl at_least_metatype)` audits it. The `genlInverse` edges from `separatedByType` and `successorTypeOrder` answer a `typeGenl` goal from their own facts. See [taxonomy.md](taxonomy.md).

## U

**Undercutting** ![inference](../.github/badges/cat-inference.svg): A rule or a
licence does not conclude for one binding, and nothing is arbitrated. An `exceptWhen`
query or an `unknown` antecedent that holds places a guard defeat on the firing, whose
conclusion stays stored and is not believed. A more specific stated claim undercuts an
inherited `:default` one: the prover reads nothing from the general claim for that
binding, and a forward firing over it is stored with a guard defeat. Contrast **`defeat`**,
which takes a sentex that holds out of belief. See [exceptions.md](exceptions.md) and
[inherit.md](inherit.md).

**`underlying-body`** ![kb](../.github/badges/cat-kb.svg): The body a sentence's
`not` wrappers enclose, whatever its polarity — the *content* question, where
`positive-body` answers the *constraint* one and is nil for a genuinely negative
sentence. What a belief-reading re-check trigger has to key on, since a defeat
stores and removes nothing. See [aggregate.md](aggregate.md).

**Unification** ![inference](../.github/badges/cat-inference.svg): Matching a
pattern against a sentence, binding variables — `unify` / `substitute`, both
handling a dotted rest pattern `(?pred . ?args)`. Type-aware: a sub-predicate or
subtype fact satisfies the antecedent. See [inference.md](inference.md).

**Unique-name assumption (UNA)** ![kb](../.github/badges/cat-kb.svg): Distinct
symbols denote distinct things until an equality sentex says otherwise —
preserved even under the equality closure and made provable by `different`.
Suspended for every name of an indeterminate term's class: a stated
`indeterminate_term` membership holds through a merge, and a merge lifts a skolem's
exemption. See [equality.md](equality.md).

**`unknown`** ![inference](../.github/badges/cat-inference.svg): The negation-as-
failure prover — `(unknown S)` holds iff `S` is not derivable over the level-6
prover list. A conjunctive `S` is **joined**, so its conjuncts may share a
quantifier's variable. Ground/closed only and never stored. See [naf.md](naf.md).

**Unmentioned** ![inference](../.github/badges/cat-inference.svg): A predicate a goal
names that no stored sentex and no registry prover mentions. `query-status`, `why-not`'s
sentence arity and the first step of `ask-within` / `prove-within` report one under
`:unmentioned`, with `:stored-in` the contexts that store it out of the reader's view or
`nil` when the KB names it nowhere. The test is of stored vocabulary, not belief. See
[troubleshooting.md](troubleshooting.md#a-query-answers-nothing).

**`unrepresented_term`** ![kb](../.github/badges/cat-kb.svg): An `expression` with no further decomposition — a string, a number, a keyword, a boolean, or a character, the five partitioning it. See [taxonomy.md](taxonomy.md).

**Upper layer** ![kb](../.github/badges/cat-kb.svg): The upper ontology: every file
under `resources/kb/upper/`, loaded into **CxUniverse** as one batch. `core.txt` is the
vocabulary the engine interprets, `interface-rules.txt` the `args`→`argAndRest` twin
rule, and each other file is one domain.
A vocabulary KB holds the upper layer alone. See [contexts.md](contexts.md#the-context-topology).

## V

**Value** ![kb](../.github/badges/cat-kb.svg): An EDN scalar written in argument position —
a string, a number, a character, a boolean. It denotes itself, which is why its **Kind**
answers both argument readings. See [argtypes.md](argtypes.md).

**Vantage** ![tms](../.github/badges/cat-tms.svg): A most general context that sees every
member of a nogood, and for a definitional clash its grounds too, with no `except`
hiding one of them. The settle places the nogood's **`contradicts`**, and the
loser's **`defeat`**, in each vantage. A reader at or below a vantage reads the
placement with its own classes, and a member a defeat in force there hides is that
reader's **Scoped defeat**. See [nmtms.md](nmtms.md#a-defeat-is-scoped-to-its-vantage).

**Variable** ![kb](../.github/badges/cat-kb.svg): A `?x` symbol standing for an unknown. Canonically renumbered
(`?var0`, `?var1`, …) in a stored rule, with the author's spelling kept in
the **Varmap**. A variable inside a `(Quote …)` is part of the quoted form and is not free
in the sentence around it. A `reflection.txt` collection too, `variable`. See
[canonicalization.md](canonicalization.md).

**`variable_order_type`** ![kb](../.github/badges/cat-kb.svg): A type whose members may sit at any metatype order — individuals, types, or metatypes alike. Contrast `fixed_order_type`. See [taxonomy.md](taxonomy.md).

**Varmap** ![kb](../.github/badges/cat-kb.svg): A rule's map from its canonical
variables (`?var0`, `?var1`, …) back to what the author wrote, so
`sentex/originalize` can restore the original names for display. Facts carry
none. See [canonicalization.md](canonicalization.md).

**View** ![kb](../.github/badges/cat-kb.svg): What a context sees: the believed sentexes
asserted in it or in a context of its `genlCx` ancestor set, less what an `except` hides
from it. A read answers from the view of its **view context** (`:view-context` in
`belief-status`'s answer). "CxB's view", a context's own view and the joint view of two
contexts (what a context below both sees) all name this sense, and no other structure in
the tree is called a view. See **Visibility (genlCx up-closure)** and
[contexts.md](contexts.md).

**`violations`** ![inference](../.github/badges/cat-inference.svg): The
accumulating ledger of conclusions *dropped* on the derivation path — a failed
arg / disjoint / functional check, a placement-less firing, or a derived
cycle through negation — recorded rather than thrown. Three groups drop nothing
and report: the two that say bounded work did not cover everything —
`:context-edge-exposure-truncated`, filed eagerly from an assert rather than
a settle, over merges a `genlCx` edge's ancestor set did not reach; and
`:genl-edge-revival-truncated`, over merges a revived `genl` edge's subtree walk did not
reach; a `:non-confluent` pair of equations; and the provers' own —
`:aggregate` for an extent that will not reduce, and `:qualitative-inconsistency`,
`:metric-temporal-inconsistency` and `:sign-inconsistency` for a conflicted region, whose
`:sentence` is the `(contradicts …)` placed over it. An entry about a term, a pair or a
budget carries no `:sentence` or `:context`, and a `:post-join-ambiguous` entry carries a
`:context` with no `:sentence`. Every kind, with the
`:detail` keys each carries, is listed in the set of tables in `core/violations`'
docstring, which `violation_kinds_test` checks against the sources. See [inference.md](inference.md),
[nmtms.md](nmtms.md).

**Visibility (genlCx up-closure)** ![kb](../.github/badges/cat-kb.svg):
Which sentexes a context sees. Context `C` sees a sentex stored in a context of its
`genlCx` ancestor set. Seeing a sentex's context is one condition of **Belief** at `C`, so
a context believes nothing it does not see. Constraint checks and matching read only what
`C` sees. See [contexts.md](contexts.md).

## W

**`wff` (ontology type)** ![kb](../.github/badges/cat-kb.svg): The `reflection.txt` collection of well-formed
formulas: every relation, function and connective in one has as many arguments as its
arity allows, and every quantifier binds a variable. With `ill_formed` it partitions
`formula`. Not the **WFF (well-formedness)** checks, which are the engine's. See
[taxonomy.md](taxonomy.md).

**WFF (well-formedness)** ![kb](../.github/badges/cat-kb.svg): The structural
checks `assert` runs before storing — that `genl`/`genlCx`, `disjoint`,
`arg`, and the equality relations are shaped right and acyclic, plus rule
stratification. See [naming.md](naming.md).

**`why` / `why-not`** ![tms](../.github/badges/cat-tms.svg): Introspection.
`why` returns the justification graph of a believed handle down to premises, each
handle once; `why-not`
explains a stored datum its own context does not believe (`:defeated` / `:withdrawn` /
`:superseded` / `:unsupported`)
or a blocked conclusion. `why-not`'s `{:nearest n}` answers the one case with nothing
stored to explain: it runs a bounded backward search and names the rules that came
closest, with the antecedents each is still missing. See [nmtms.md](nmtms.md),
[api.md](api.md).

**Wrapper** ![kb](../.github/badges/cat-kb.svg): A connective or marker form enclosing a sentence rather than asserting
of it — `not`, `and`, `implies`, the `set/*Rule` family, `exceptWhen`, `ist`.
`nm/literals` descends the wrappers to reach the literals. Storage's serialization unit
is a **Frame**, which is a different thing. See [naming.md](naming.md).
