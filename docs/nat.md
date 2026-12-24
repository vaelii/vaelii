# Non-atomic terms (NATs)

- **Covers:** how a function-application term reifies to an opaque constant before
  the index sees it, or stays structural when it does not.
- **Not here:** minting a deterministic constant for a rule's existential head →
  [skolem.md](skolem.md); comparing two structural measure terms →
  [quantity.md](quantity.md).
- **Assumes:** sentex, context, taxonomy, predicate metadata →
  [glossary.md](glossary.md).

A **NAT** is a function-application term `(F arg…)` that *denotes an entity* —
`(FruitFn AppleTree)`, `(CapitalOf France)`, `(QuantityFn 5 Meter)`. A stored sentence has
no first-class function terms; every stored token is atomic. NATs
are supported by **reification**, and functions split by declaration into two kinds.

- `(reifiable_function F)` — **object-denoting**. A ground `(F a…)` is a **reified NAT**: it
  reifies to an opaque `nat/`-namespaced constant `K` *before it reaches the index*,
  so the reified NAT autoindexes exactly like a hand-minted symbol.
- `(unreifiable_function F)` — **evaluated / interpreted**. The application stays a
  **structural NAT** — `(QuantityFn 5 Meter)` keeps its magnitude and
  unit readable for a downstream prover; it is never minted.

## The strategy: reify before the index

A reifiable NAT is replaced by an atomic constant on the write path, so:

- the trie key is unchanged — `(color K Red)` keys `[color K Red]`, K one token;
- `sentex/index-terms` is unchanged — K is an ordinary symbol subterm;
- the reified NAT autoindexes, is retrieved, and is retracted exactly like any symbol.

Indexing nested compounds structurally is the alternative
([defenses.md](defenses.md#a-nat-is-reified-before-the-index-rather-than-indexed-structurally)).

## The data model — all ordinary stored facts

Nothing here is a KV side table. Every mapping is a normal sentex in
**CxUniverse**, so it rides `put-sentex`, the functor / argument roots, and the
inverted term index like any other fact.

| Fact | Meaning |
|------|---------|
| `(reifiable_function F)` / `(unreifiable_function F)` | F's kind — a **predicate-metadata mark** (`vaelii.impl.taxonomy` `:reifiable` / `:unreifiable` prop), belief-following like `transitive`/`symmetric` |
| `(natFormula K E)` | the constant↔expression map: constant `K` denotes NAT expression `E`. The reverse (`K → E`) index; `E → K` is the inverted term index |
| `(rewriteOf T E)` (compound `E`) | NAT `E` reifies to the existing real term `T` instead of a fresh constant |
| `(result F T)` / `(genlResult F T)` | F's output types — materialized on mint as `(T K)` / `(genl K T)` |
| `(resultArg F n)` | F's output is an instance of the type the application's argument `n` names — derived over each `natFormula` fact as `(a_n K)` ([argtypes.md](argtypes.md#a-type-another-argument-names-argarg)) |
| `(functionCorrespondingPredicate F P N)` | F and P state one relationship: `(F a…) = V` exactly when P holds of `a…` with `V` at argument `N` |
| `(functionCorrespondingBinaryPredicate F P)` | `(functionCorrespondingPredicate F P 2)`: P is binary, the argument first and the value second |

`natFormula` and `rewriteOf` are **quoting predicates** (`nat/nat-quoting-predicates
= #{natFormula rewriteOf}`): their expression argument is a verbatim NAT payload that
must not itself be reified or type-checked as a term.

`(rewriteOf T E)` overloads the equality/deprecation `rewriteOf`, discriminated by
shape: a **symbol** second argument is term equality (the equality partition — see
[equality.md](equality.md)); a **compound** second argument is a NAT reify-to-term
declaration. The equality integrate arm and `wff/equality-problems` both skip the
compound shape for the partition, so it never enters the closure. The integrate arm
caches one whose `T` is an argument of a ground `E` as the rewrite rule `E → T`
([equational.md](equational.md#part-b--schematic-equational-rules)), which reaches an
application left as a term.

## Which mark a function gets

`reifiable_function` and `unreifiable_function` describe two mechanisms — minted into a
constant, or left structural for a prover to compute. The criterion between them is
**boundedness of the application space**.

Reifying stores one opaque constant per distinct application and keeps it, so it is safe
exactly when the applications are bounded: `(CapitalFn Freedonia)` is one constant per country,
and an `AdultFn`-shaped function one per individual. A function whose arguments range over
a continuous or open-ended domain is not, and takes `unreifiable_function` instead —
`(QuantityFn 5 Meter)`, `(QuantityFn 5.001 Meter)` and every magnitude between them run
over the reals, so a constant apiece is a store nothing bounds. That is why `QuantityFn`
and `QuantityIntervalFn` are unreifiable, and why a **measure function is never reifiable
however atomic its value reads**: reifying `(QuantityFn 5 Meter)` would also hide the
magnitude and the unit a prover reads.

Both marks classify: `(reifiable_function F)` and `(unreifiable_function F)` each say F is a
`function`, which is what `(disjoint function predicate)` — derived from the partition
of `relation` — reaches, and `(partition function reifiable_function unreifiable_function)`
makes the two marks exclusive: a function is one or the other. The choice changes where a
declared result type is *stored*, not whether it holds — a reifiable application carries
`result` materialized on its constant, an unreifiable one is typed from the declaration at
check time, and the two say the same thing about the same function.

## The reifiable-function presence check

A function's kind is metadata cached in the taxonomy, so the per-sentence presence check —
"does the KB declare any function that reifies?" — is a free **in-memory set read**
(`nat-read/any-reifiable-functions?` ⇒ `seq` of the `:reifiable` props),
belief-following and needing no mtime cache. A KB that declares none pays one set read per assert / query for
the argument reify. The maintenance a minted constant owes (the orphan sweep, the
collision merge, the structural `genlCx` producer) reads `nat/any-reified-constants?`,
which adds one O(1) `natFormula` functor count when the set is empty, since a context
slot mints a `cx/` constant with no declaration ([context-nat.md](context-nat.md)).

## Write path

`assert` runs `maybe-reify-nats` **before `expand-consequent`, WFF and the constraint
checks**:

- every **ground, reifiable** NAT subterm `(F a…)` is replaced by its constant `K`
  (an existing one via dedup, else a fresh mint) — inner args reified first, then the
  outer NAT;
- the expression `E` a constant is named and found by has its own arguments in the order
  `F`'s `symmetric` and commuting marks give them (`nat-read/sorted-expression`), so both
  spellings of a commuted application reify to one constant. Where some reader does not
  believe one of those marks, a reader sorts by the marks it believes
  ([A reifiable mark moving](#a-reifiable-mark-moving)). The associative, idempotent,
  meet and distinct arms are not applied, since they can change an application's arity.
  A row naming such a constant records the sentence as written, unreified
  (`integrate/spellings-key`), and a rule firing records its conclusion unreified too;
- the walk descends into nested non-NAT literals (rule bodies, conjuncts). A literal's
  head that is itself a ground reifiable application reifies as an argument does
  ([An application as a sentence's predicate](#an-application-as-a-sentences-predicate));
  a symbol head, every quoting-predicate argument and a `modal_predicate`'s
  proposition stay opaque. A stored `(believes Ann (likes Tom (FruitFn Apple)))` keeps the
  application, and the read entry points leave it as written in a goal, so the belief
  projection reifies it in the agent's context
  ([belief.md](belief.md#where-the-barrier-sits-and-what-it-covers));
- a **vector** is descended element by element, and every element of it. A vector in a
  sentence is a list of forms rather than a literal — an `exceptWhen`'s conjuncts, a
  `thereExists`'s binders — so it has no head predicate to hold opaque and no element
  to skip. That is what puts an exception's query in the same spelling as the fact it
  is about, and the cost of stopping at one is not a missing answer: an exception that
  cannot be answered does not hold ([exceptions.md](exceptions.md)), so the rule fires
  unguarded and nothing says so;
- **unreifiable NATs are left structural** — never minted.

Reify-**before**-WFF is required. The raw compound `(FruitFn AppleTree)` in an
argument slot is not indexed, and `disjoint-problem` skips it — the term index never
posts the raw NAT's constituents, which would pollute it (`sentex/index-terms` descends
into ground compounds). The minted constant `K` carries the materialized `result`
types, so it is an atomic term every check reads like any symbol.

The **argument** checks do not skip it. `args-problem` and `genls-problem` read a
compound through its function's declared result — see [Typing an application that is
never minted](#typing-an-application-that-is-never-minted) below, which is what makes
one declaration bind both classes of function.

### An application as a sentence's predicate

A ground application of a function whose `result` is a predicate type can stand as a
literal's head. `((GeneticKinFn siblingOf) Ann Bob)` reifies its head to the constant that
`(genl (GeneticKinFn siblingOf) siblingOf)` and `(arg (GeneticKinFn siblingOf) 1 organism)`
reify their argument to. The fact, the `genl` edge and the argument declaration therefore
key on one predicate. A `rewriteOf` target replaces the head as it replaces an argument.

The naming check runs after the reify and reads the `nat/` constant, which passes in
functor position. `check` and `assert-inert` mint nothing, so they read a head with no
constant as the `nat/` constant `constant-for` names for it (`nat/heads-for-check`). The
application-input check reads a head application's inputs before the reify, as it reads
an argument application's. A compound head that does not reify is refused `:naming`
([naming.md](naming.md#literals-wrappers-and-arguments)): an application of a function no
`reifiable_function` mark names, or one holding a variable.

`mint-nat!` allocates the opaque `K`, asserts `(natFormula K E)` at `:monotonic` strength,
materializes the result types (`(T K)` per `result`, `(genl K T)` per `genlResult`), and
returns `K`. A reified NAT's identity is structural, not defeasible. Each result type is
justified by the map and its declaration under the informant `result` or `genlResult`,
not stored as a premise, so it leaves with the last declaration or with the map. Its
class is the one the justification confers: a `:default` declaration gives a `:default`
type (`nat_test/a-materialized-result-type-is-no-premise-and-rests-on-its-declaration`).
A type a caller stated as well keeps its premise mark beside the justification.

A `(T K)` membership is **placed**, not stored in CxUniverse. Each believed `(result F T)`
places its own membership, wherever it is stored and whichever context wrote the
application, so the placements are a function of the stored declarations. The mint places
the membership in `(CxTimeFn monad time)`. The monad is the declaring context's. The time
is that context's time (`cxTimeOf`), read from the declaring context; the value's
existence is not part of the placement. A declaration whose context states no time places
the membership in the declaring context's monad itself. A read of the membership checks
the value's existence at the reader
([time.md](time.md#reading-a-membership-through-the-values-existence)): a read before the
value exists answers unknown and a read after it answers true. A bound stated in a
context the declaring context does not see still bounds a reader that sees that context,
and does not bound a sibling reader that does not. A read at the declaration's monad
answers true where the value has a visible non-empty bound, because the monad's time
overlaps every time. A read in a slice inside the value's existence answers true, and a
read outside it answers unknown. A copy a lift stores places nothing of its own. The
eternal lift copies a declaration stated in a slice into the context the slice slices
([contexts.md](contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices)),
and the declaration places its membership in the slice alone. A `(genl K T)` edge stays in
CxUniverse, because a type edge is not bounded by a value's existence.

The declaring context's time is decomposed into its **unbroken pieces** and the mint
places one membership in each. A `TimeIntersectionFn` gives the pairwise meet of its
factors' pieces. An `intermittent_time` gives its stated `partOf` pieces, and any other
time is one piece. Two pieces the calendar or the point order shows disjoint have no meet,
so an empty placement time places no membership and mints no slice. A read in a piece
answers true where the value's existence overlaps it and unknown where the existence
misses; a read in a gap answers unknown, because no placement names the gap.

`re-place-result-types!` reconciles the stored memberships with the placements the current
state gives. It stores the new placements before it drops the justifications of the old
ones, so a store that throws leaves the old memberships. It runs for the constants a write
or a retraction moves. A declaration moves its function's constants. A context time, or a
`genlCx` edge from the declaring context or a context above it, moves the constants that
context declares. A `partOf`, an `intermittent_time` or a fact the point order reads a
link from (`startOf`, `endOf`, an interval relation) moves the constants whose declaring
context's time names a time it names. It moves those of a time that time is part of, and
of a time it starts or ends, as well. A link between two points neither of which bounds
such a time re-places nothing, even where a chain of links through it orders two pieces.
A bound (`startDate`, `endDate`, `birthDate`, `timeOf`) moves no membership: it changes
the read's answer, not the stored row. A bound a rule concludes re-places nothing when it
arrives.

The map is asserted with chaining off unless a `resultArg` of `F` is
declared ([defenses.md](defenses.md#the-mints-natformula-fact-does-not-chain)). `assert`
stores synchronously, so a second occurrence of `E` in the same sentence dedups against
the first; a `(rewriteOf T E)` declaration short-circuits the mint to the real term `T`.

A named target used independently of its generated metadata takes a supported
`natFormula` map, result and correspondence facts without minting another identity.
`named-application/sync!` places
them where the unique visible rewrite and the use meet. Structural result declarations
are read globally; a correspondence declaration must also be visible there. These are
derivations, not the mint's independent type premises: their own support can leave, and
an alias-first asserted tuple still names `T` after the alias is withdrawn. Generated
facts and their dependent consequences establish no new demand; a separate premise or
finite independent proof does. Ordinary derivation admission still applies, including
the restriction on forced-monotonic outputs. This adds no intrinsic forced-output
producer. Its map is derived from the visible alias and independent use, not a global
premise, and requires no result or correspondence declaration. Nested applications
in a projection use ordinary conclusion reification. Their maps witness the meaning of
an independently used inner value; intrinsic map/type premises are not demand roots.
The proof read excludes those seeds, not independent justifications of the same row,
and never changes the live premises. As in orphan detection, an identical reassertion
of an intrinsic type premise has no separately represented origin. A premise or
justification arriving, leaving, or becoming blocked queues demand again even when
another derivation keeps its row believed. A network-owned, queue-only listener
records the changed handles and departing sentences; the normal correspondence drain
walks their dependent handles and discovers affected targets. A ground literal that
states no reified constant's map, `genlCx` edge or rule syncs only the rows storing it.
A rewrite, a declaration, a merge, a map or a rule syncs every row naming the target. A
justification `sync!` adds queues no demand for its own target's equality class, whose
proof read excludes it. The listener does not open a write report, inspect proof regions
during a network mutation, or observe a read-copy network.
Both ordinary writes and a deferred batch's closing settle bind the listener.
Compound-binding presence is a counted, belief-following taxonomy mark, so a write
beside no active compound binding does no discovery read.
Independent proof alternatives are checked at each output reader, including the
guard-covered justifications of a row another proof keeps believed. Distinct demand
facts remain distinct supports even when they are `genl` edges: this producer reconciles
its exact support sets, rather than treating those facts as alternative routes of one
ordinary rule firing. Ordinary rule route replacement is unchanged.

`K` is **named by the content of `E`**: `constant-for` hashes `E` with SHA-256, takes the
first 96 bits, and encodes them base62 behind a one-letter scheme tag — `nat/a<17
base62>` for an object NAT, `cx/a…` for a context one (`nat-scheme-tag`). So the same
expression reifies to the **same** constant in any process and after any rebuild, as the
skolem digest ([skolem.md](skolem.md)) names its witnesses. Two dumps that minted the same
NAT hold the same `(natFormula K E)` fact and merge by deduplication, and a re-mint after
an orphan sweep resolves to the constant it had before. The base62 digits keep `K` within
the argument naming convention (`naming/argument-problem`). The leading letter keeps the
name a readable token, since a digit-leading name is not one, and it versions the scheme:
a later hash or encoding change is `nat/b…`, and old constants keep their names
([defenses.md](defenses.md#a-reified-constant-is-named-by-its-content-in-base62)).

## Derivation path

The forward chainer stores a rule's conclusion itself rather than through `assert`, and it
reifies the same way. `chain/place-conclusion` replaces every ground reifiable NAT in a
fired conclusion with its constant before it stores anything (`reify-conclusion`). A stored
rule's consequent keeps its applications as written ([A rule or a goal that names an
open application](#a-rule-or-a-goal-that-names-an-open-application)), so a firing's
bindings make each one ground and this pass mints it, with or without a correspondence.
A generator's generated rule goes through this pass too, so a ground application in its
antecedent is spelled with the constant the facts it matches are stored under.

- An application that already has a term resolves to it — a `rewriteOf` target, a
  `not_assertible` corresponding predicate's computed value, or the minted constant —
  through `nat-read/reify-existing`, which mints nothing. A value a stored corresponding
  fact names is not one of these: the conclusion names the application's constant, and
  the value reaches it through `chain/sync-values!` ([The corresponding
  predicate](#the-corresponding-predicate)).
- An application with no term is checked before it is minted. The placement's own checks
  run over the conclusion under `checks/*entry-mints?*`, which reads the application as
  the constant a mint would give it, the reading `check` uses (below). A conclusion those
  checks drop is dropped with nothing minted, so no constant is left behind whose one use
  was never stored. The `equals` and `sameAs` check reads the application as a symbol
  under the same binding (`special/equality-wff-problems`), so
  `(implies (linkedQuad ?a ?b ?c ?d) (equals (PairFn ?a ?b) (PairFn ?c ?d)))` mints both
  applications and stores the equality between the two constants, as `assert` of the
  ground sentence does. An admitted conclusion is minted by `mint-nat!`, and the placement
  then runs its checks again over the reified sentence; that second pass draws the
  argument-type entailments on the constant.
- The mint writes what `assert`'s mint writes: the `natFormula` map and the materialized
  result types, as premises in CxUniverse at `:monotonic`, and the settle places the
  correspondence projection off the map. The constant's name is the expression's content, and its bookkeeping is
  the same whichever path named the application first.
- A mint is a full assert and can refuse. A firing does not throw mid-fixpoint
  ([nmtms.md](nmtms.md#definitional-constraints-on-the-derivation-path)), so a refused
  mint drops the conclusion and is recorded in `core/violations` as `:mint-refused`, with
  the refusal's own type under `:refusal`. A firing has no batch to roll back, so the
  bookkeeping the mint wrote before the refusal stays stored, and no removal names that
  constant for the region sweep to collect. A correspondence projection whose argument
  fails its predicate's `arg` declaration is not a refusal: the projection is stored and
  held, as a convicted firing is
  ([argtypes.md](argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)),
  and the conclusion stands. The mint
  runs under `*defer-settle?*`, as a skolem witness's mint does ([skolem.md](skolem.md)):
  the fixpoint settles once when it finishes. The seeds the mint's asserts chain from join
  the running fixpoint's agenda, and no run starts inside the firing
  ([inference.md](inference.md#forward-chaining)).

**The derived conclusion is a use of the constant, and the bookkeeping does not rest on
the firing.** The conclusion is justified like every other firing; the map and the result
types are premises. The map is one map: it says what the constant denotes, independent of
which firing named it, so it is stored in `CxUniverse` and belongs to no one derivation.
Which constant an expression resolves to depends on the merges the reader sees (Read path,
below). When the derived use goes — its antecedent retracted, or the settle's sweep
deleting what it solely supported — the removal reaches the orphan sweep through
`integrate/*removed-sink*` like any other removal (Rename and remove, below), and the
constant is collected once nothing but its own bookkeeping names it. An asserted use keeps
it, and a derived use keeps it after the asserted one goes. A re-derivation after a
collection mints the same name, so derive-then-assert, assert-then-derive and a derivation
retracted and restated all store the same sentences.

**A recursive consequent mints to the term-nesting bound.** `(implies (num ?x) (num
(SuccFn ?x)))` from `(num Zero)` mints `(SuccFn Zero)`, then the application of `SuccFn` to
that constant, and so on. A constant's nesting is its expression's, so the n-th constant
nests n deep, and each conclusion nests one level deeper than the fact it rests on. The
write stops at `:max-term-depth` ([inference.md](inference.md#forward-chaining), 8 by
default), having minted 8 constants. With `(result SuccFn num)` each mint stores `(num K)`
as a premise at derivation depth 0, and the bound ends the write at the same 8, because
it reads the terms and not the derivation
(`chaining_contracts_test/a-recursive-mint-ends-at-the-term-nesting-bound`).

**A backward proof mints nothing.** `prove` and `query` store no conclusion. A backward
rule's consequent stays as written, as a forward rule's does, while a goal is respelled
through the correspondence, so the rule answers no goal over the application or its
constant: `(implies (bears ?t ?o) (grownIn (FruitFn ?t) ?o))`, read backward, answers
nothing for `(grownIn K ?o)` or `(grownIn (FruitFn AppleTree) ?o)`, and answers
`(grownIn ?f ?o)` with `?f (FruitFn AppleTree)`, the application as written. Read forward,
the same rule stores `(grownIn K Orchard)`, which both goals find
(`nat_test/an-open-application-reads-through-the-corresponding-predicate-in-every-order`).

## Typing an application that is never minted

A reified application arrives at the definitional checks as its constant, typed by the
`(T K)` / `(genl K T)` the mint materialized. An **unreifiable** function has no mint,
so its application stays a compound all the way to the checks — and a compound holds no
type membership and can hold none, a membership being asserted of a name.

So the argument checks read the *function's* declaration instead. `(arg P n T)` reads
`(result F T')` — what an application of `F` **is** — and `(genlArg P n T)` reads
`(genlResult F T')` — what it is a **kind of**. The two are never crossed.

`(resultArg F n)` adds to what an application **is** the type its own argument `n` names,
so `nat/result-types` takes the application rather than its function: `(resultArg PickFn
1)` types `(PickFn dog)` a `dog` and `(PickFn cat)` a `cat`. A minted constant takes the
same type as a derived `(dog K)`, which the argument entailment draws over its
`natFormula` fact in every arrival order
([argtypes.md](argtypes.md#a-type-another-argument-names-argarg)).

**A term a prover hands back is minted no more than one somebody typed, and is no
orphan.** `(startOf (YearFn 2000) ?i)` binds `?i` to `(InstantFn 2000 1 1 0 0 0)`, an
unreifiable NAT the calendar clock computed from the year's fields
([time.md](time.md)) — and computing it writes nothing: no `natFormula` row, no
materialized result type, no handle, so there is no orphan question to ask about it and no
retraction that could take it back. It is a value in a binding map and lives exactly as
long as the answer does. Asserting a sentence that *contains* one is an ordinary assert,
and `(result InstantFn time_point)` in `time.txt` is what types it there — the same one
declaration binding the computed term and the typed one.

**A goal reads the same declaration.** `provers/ResultTypeProver` answers `(T (F a…))`,
the application ground, when a result type of the application
(`nat-read/visible-result-types`, so a `resultArg` position counts) reaches `T` through
the `genl` edges visible from the asking context. `(time_point (InstantFn 2026 10 6 0 0
0))` holds by `(result InstantFn time_point)`, so a backward rule with a `(time_point ?w)`
antecedent fires for an `InstantFn` term
(`nat_test/a-goal-reads-the-result-type-of-an-application-that-is-never-minted`). The
answer is not complete (50): a function that declares no result is open-world. When the
result type is existence-bounded at the asking context, the prover also requires the
context's time to overlap the application's visible existence factors
(`existence/existence-visible?`, [time.md](time.md#reading-a-membership-through-the-values-existence)).
No visible bound is no restriction, and a type that is eternal or not existence-bounded
is unaffected. A forward rule's type antecedent reads the declaration and the same
existence check, over the applications the KB mentions
([inference.md](inference.md#a-type-an-applications-function-declares)).

```clojure
(v/assert kb '(unreifiable_function QuantityFn) 'CxUniverse)
(v/assert kb '(result QuantityFn measure) 'CxUniverse)
(v/assert kb '(arg needs_dog 1 dog) 'CxUniverse)

(v/assert kb '(needs_dog (QuantityFn 5 Meter)) 'CxUniverse)
;; refused: (QuantityFn 5 Meter) must be a dog — QuantityFn results in a measure
```

Four things fix what that reading is and is not.

- **It is a claim about the function, not about the application.** `(result
  QuantityFn measure)` says every `(QuantityFn m u)` denotes a measure. The term has no
  stored membership and can acquire none, so the check and a goal both read the
  function's declaration.
- **Open-world, one level out from the symbol reading.** A function that declares no
  result exempts every application of it, exactly as an unclassified symbol exempts
  itself, and a declared result the asking context cannot place under `thing` is
  evidence the lattice cannot judge. Only a declared result that visibly reaches `thing`
  and visibly fails to reach the demanded type convicts.
- **Context-scoped, like every definitional check.** The declaration is read from the
  asking context's vantage, so a context that cannot see it is not refused by it. That
  is where the check parts company with the **mint**, which reads globally: a mint
  materializes into `CxUniverse`, where every reader sees the result, and what a term
  denotes is not a thing a reader may vary. `nat/result-types` and
  `genl-result-types` carry both arities for exactly that split.
- **One declaration, one verdict.** Under the constraint reading, `(result F measure)`
  refuses the same sentence whether `F` is reifiable or unreifiable — through the constant
  in the first case and through this reading in the second. On the assert path a
  reifiable function's application never reaches this arm, since it is minted first.

**`check` reads a reifiable application as the constant `assert` would mint.** `check`
writes nothing, so it mints nothing. An application that already has a term a write
would store (`nat-read/reify-existing`) is checked as that term. One that has none is read under
`checks/*entry-mints?*`, with its function's result types standing where the minted
constant's memberships would. Under assertive argument types ([argtypes.md](argtypes.md))
the demand then refuses only a result type the taxonomy separates from the demanded type,
with `:disjoint`, which is what the entailment `assert` draws over the constant refuses; any
other result type is admitted, as `assert` admits it and mints the demanded type. The
checks do not read what a rule would conclude of the new constant.

What an application is *given* is a separate reading from what it denotes: each input is
checked against the function's own argument declarations, for a reifiable function before
the mint replaces the application with its constant
([argtypes.md](argtypes.md#relation-wide-declarations-and-the-runtime-boundary)).

A **quoting predicate's** argument is left alone: `(natFormula K (FruitFn AppleTree))`
and a compound-argument `(rewriteOf T E)` carry the expression as a verbatim payload
rather than as a term used in that position, so typing it by what the function yields
would type a quotation by its referent. That is also where the reading would otherwise
cost a mint something — `mint-nat!` writes one `natFormula` per constant.

A **quoting function's** argument is a mention as well. `Quote` and `Quasiquote` are the
quoting functions, fixed by the engine (`sx/quoting-functors`) rather than declared, so
no KB can add one or take one away. The reify pass does not reify a NAT nested in their
argument: `(Quote (FruitFn Apple))` mints against the literal `(FruitFn Apple)`, not
against that NAT's own constant, and a read resolves against the same literal. A
quotation names its syntax, and reifying the nested NAT would collapse two quotations
whose payloads' referents merge onto one mention. The argument is held opaque to an
identity merge in the congruence walk too ([equality.md](equality.md)).

`disjoint-problem` is the check that still skips a compound. Its `:opposing-handle` is
the conflicting *membership's* handle — what `settle` weighs the pair by — and a result
declaration is not a membership of this application: pairing them in a nogood would let
one application's assertion defeat a claim about the whole function.

## Read path

Before matching, a query goal's ground reifiable NATs are reified to their
**existing** constant (dedup, never mint). An unknown (never-minted) NAT resolves to
the reserved `nat-read/no-match` sentinel, which can never be a real constant — so an
unknown-NAT query returns empty without minting. `no-match` names no term: a literal
holding it at a term position, as an argument or inside an application at any depth, is
read by the stored-fact prover alone (`res/names-no-match?`), so `(different (FooFn Xa Xb)
Zed)`, `(different (BarFn (FooFn Xa Xb)) Zed)`, `(equals ?x (FooFn Xa Xb))` and `(genl
(FooFn Xa Xb) ?y)` answer nothing. A sentence position (a construct's argument such as
`unknown`'s, or a `formula` position) holds a literal of its own, which its prover
reads: `(unknown (tagged (FooFn Xa Xb)))` holds. A positive equation goal
(`res/equation?`) reads a never-minted application as written
(`nat-read/reify-existing`), and the equality closure answers it by identity and congruence: `(equals (FooFn Xa Xb) (FooFn
Xa Xb))` holds, and `(equals (FooFn Xa Xb) (FooFn Xc Xd))` holds only in a context that sees
`(equals Xa Xc)` and `(equals Xb Xd)`. A never-minted application of a quoting function
stays as written in every goal, because a mention names its own syntax: under
`(reifiable_function Quote)`, `(different (Quote Bar) (Quote Baz))` holds for two
quotations stored only as a `modal_predicate`'s proposition.

It is wired at every read entry, and the enumeration is the whole of the guarantee:
`sentexes-matching`, `ask`, `prove`, `query`, the anytime `ask-within` /
`prove-within`, and levels 6 and 7 of the lookup stack ([levels.md](levels.md)), which
are the two that claim to be the engine's own dispatch. One shared step
(`quasiquote/prepare-goal-for-read`) does it for all of them, because the failure mode when
an entry omits it is not a wrong answer but an **empty** one — the compound is matched
against a store that holds a symbol, and nothing comes back, which is
indistinguishable from a KB that was never told.

Two paths resolve a NAT the same way — dedup, never mint — without being query reads,
through `nat-read/resolve-for-read`, which answers nil when a NAT was never minted rather
than a sentence carrying the `no-match` sentinel. Each resolves the NAT to the term a write in its
context stores, the application's own constant and not a value a corresponding fact
names, so a lookup of the compound finds the row `assert` stored. `handle-of` reads the
constant `ist` stored. `assert-inert` stores the resolved
sentence, so an inert record keys on the constant every read reifies to instead of a
compound no read finds, and refuses a NAT this KB never minted (`:unminted-nat`) — it
never mints, since a `natFormula` is a belief-carrying write this entry point does not do.
`canonical-sentex` resolves before it canonicalizes, so its content identity agrees with
`handle-of`; a NAT with no minted constant has no canonical stored form yet, and the
compound stands.

### A NAT resolves under the reader's merges

A read resolves an expression for the context it reads from, and a write for the context
it stores in (`CxUniverse` for a caller that names none). `nat-read/map-rows` reads the
map from every context, so a reader that does not see `CxUniverse` still finds the constant a mint
stored there. The merges applied to the expression are the ones the reader sees. A
`natFormula` row answers when its expression, normalized under the reader's merges, is the
expression's normal form there, and either the row is stated (a premise, superseded or
not) or the reader reads it (`res/visible-supporter-fn`). A row the reader reads is
believed there: IN, stored in a context the reader sees, and removed by no `except` or
`defeat` in force there, of it or of a handle it rests on. A migration twin is not stated, so it answers only where its merge is
visible. A write, in either namespace, reads only a stated row of
the expression as written (`dedup-constant` with `write?`), with no class spelling and no
twin. A write through a merged argument therefore names the constant of its own spelling,
minted if none is stated. The collision repair joins that constant to the twin's while the
merge holds ([Rename and remove](#rename-and-remove--keeping-the-11-invariant)). Once the
merge is retracted, each fact answers at the application it was written through, in every
arrival order
(`nat_test/a-fact-written-through-a-merged-argument-answers-at-its-own-application-once-the-equality-goes`).
A firing's conclusion is a write, so it names its application's own constant, and the
equality migration moves it onto the representative. A firing spelled through a twin would
rest on the merge without naming it, and an equality derived from that firing would hold
the twin IN after the merge's own support leaves
(`nat_test/a-firing-spells-an-application-with-its-own-constant-so-a-retracted-merge-leaves`). The stated rows are probed once per spelling the reader's
equality classes give each symbol argument (`class-spellings`), one spelling when no
argument has merged. A compound `(rewriteOf T E)` target is read the same way
(`rewrite-target`), except that a stated row answers only where the reader sees its
context: `(rewriteOf Fredville (CapitalFn Freedonia))` in `CxStory` resolves the application in
`CxStory` and below, and not in `CxUniverse` or a sibling of `CxStory`. A use of a
constant `K` minted for the expression before such a reader saw the `rewriteOf` takes
the merge `(rewriteOf T K)`, derived from the `rewriteOf` and the use and placed where
their contexts meet, wherever `T` is the target the placement reads; the equality
migration folds the use onto `T`. `chain/sync-values!` places it as it places a
`:monotonic` value's merge ([below](#the-corresponding-predicate)): the `rewriteOf`'s
arrival, a use of `K` and a `genlCx` move queue `K`
(`nat_test/a-compound-rewriteof-reads-the-same-in-every-order-of-rewrite-use-and-edge`).
With `(sameAs Apple Pomme)` in `CxUniverse`, a reader that does not see
`CxUniverse` leaves `(FruitFn Pomme)` unresolved; with the merge in the reader's own
context, `(FruitFn Pomme)` resolves to the constant minted for `(FruitFn Apple)`.

## The corresponding predicate

An ontology that reifies `CapitalFn` usually also has `capitalCityOf`, and the two are one
claim written twice. `(functionCorrespondingPredicate F P N)` says so: `F` maps
`a₁ … a_M` to `V` exactly when `(P a₁ … a_{N-1} V a_N … a_M)` holds. `N` is 1-based
over `P`'s arguments and always stated, so `(functionCorrespondingPredicate StreetCornerFn
streetCornerOf 1)` makes `(StreetCornerFn Xing North)` the `Lot` of
`(streetCornerOf Lot Xing North)`.

The common case is a binary predicate with the value second, and
`(functionCorrespondingBinaryPredicate CapitalFn capitalCityOf)` states it. A `core.txt` rule
concludes `(functionCorrespondingPredicate CapitalFn capitalCityOf 2)` from it, and the engine
reads only the ternary. `CapitalFn` is an example a KB would declare, and the upper
ontology ships `GeneticKinFn` and `ChosenKinFn` the same way, beside `geneticVersionOf`
and `chosenVersionOf` in `resources/kb/upper/kinship.txt`.

A function has at most one value for each argument tuple, so its corresponding predicate
has at most one thing at the value position. A `core.txt` rule concludes
`(functionalInArg P N)` from each `(functionCorrespondingPredicate F P N)`, so
`(capitalCityOf Freedonia Fredville)` beside `(capitalCityOf Freedonia Libertyville)`,
both `:monotonic`, merges `Fredville` and `Libertyville`
(`correspondence_functionality_test/two-values-of-a-corresponding-predicate-name-one-thing`). A predicate that holds of one argument with
several things, such as `motherOf`, has no corresponding function.

Two `functionalInArg` marks constrain the ternary. A function and predicate pair has one
position (`functionalInArg` at 3), and a predicate and position have one function
(`functionalInArg` at 1). Two positions for one pair are a `:functional` nogood, and
`try-assert` refuses the second
(`nat_test/two-positions-for-one-function-and-predicate-collide`). The declaration is
forced-monotonic, so neither side of the nogood loses and both stay believed. Two
functions for one predicate and position collide the same way
(`nat_test/two-functions-for-one-predicate-and-position-collide`). One function may still
correspond to several predicates, and the rest of this section says how each reader
reads them.

It is read in **both** directions, and that is the point: a KB told only one of the two
spellings can otherwise reason with only that one.

- **value → term.** A write or a firing that names `(CapitalFn Freedonia)` stores the
  application's own constant `K`, whatever value the corresponding facts name. A believed
  `:monotonic` `(capitalCityOf Freedonia Fredville)` reaches `K` through the merge `(rewriteOf Fredville
  K)`, which `chain/sync-values!` derives from the fact and the declaration (the table
  below). The equality migration then restates each use of `K` as `Fredville` where the fact is
  visible, and the restatement rests on the fact, so a retraction of the fact's premise
  takes the restatement OUT and leaves the use of `K`. The stored set and the belief after
  that retraction are the same whichever of the fact and the use arrives first
  (`nat_test/a-monotonic-value-reaches-the-application-s-constant-and-leaves-with-its-premise-in-every-order`).
  A value only `:default` facts name reaches the uses of `K` as copies (below). A read in
  a context that sees a `:monotonic` value resolves the application to that value before
  the dedup probe (`nat-read/correspondence-value`, which reads the class off each fact's
  handle). A read of an application nothing minted resolves to the one value the visible
  facts name, whatever its class.
- **term → value.** When no value is known, the mint proceeds and the constant is
  **projected** back onto the predicate: `(capitalCityOf Freedonia K)`, derived from the
  declaration and `K`'s `natFormula` map under the `functionCorrespondingPredicate`
  informant and placed where CxUniverse and the declaration's context meet
  (`res/exception-aware-placements`), as a firing is placed. So the placeholder answers
  `capitalCityOf` questions instead of being a term nothing says anything about. The
  alternative — minting the constant and leaving the predicate unstated — makes the
  placeholder invisible to every question the predicate answers. The projection is
  placed after the mint stores the result types, since the projected literal is
  arg-checked against them; a projection an argument declaration convicts is stored and
  held, as a convicted firing is, and the argument-hold refresh releases it. Each
  declaration that yields one projected sentence adds its own justification to that
  sentence, and two predicates yield two sentences. A projection is dropped with the last
  of its supports. Each map of `K` projects its own expression's arguments: a merge's twin
  `(natFormula K E2)` derives the projection of `E2`'s arguments onto `K`, which leaves
  with the merge
  (`nat_test/a-projection-rests-on-the-map-it-is-spelled-from-so-a-retracted-merge-leaves`). Correspondence maintenance also reads a stated, network-IN mint map
  while a merge supersedes it, as `nat-read/map-rows` does. Otherwise the merge would
  retire its map, and maintenance would withdraw that same merge for lack of the map.
  Removing the premise still withdraws its support.

A corresponding predicate marked `not_assertible` ([naf.md](naf.md)) has no stored facts,
and a prover answers it. An application of its function resolves to the one ground value
the prover registry binds at the value position. The prover solves that value in the
reader's or writer's context (`nat-read/correspondence-value`), and nothing is minted
while it exists. `CxMonadOfFn` is the shipped case
([time.md](time.md#a-context-at-a-time-cxtimefn-and-the-monad)). The resolution is order
independent only where the prover's answer is fixed once the application can be written.

`cxTimeOf` is assertible, so a written `(CxTimeOfFn c)` mints the application's own
constant and a stored `(cxTimeOf c V)` reaches it through the merge when `V` is a plain
symbol. A calendar time is an `unreifiable_function` application and stays structural;
`chain/value-entries` requires `(symbol? v)` and `res/values-of` skips a sequential value,
so the merge does not carry it and the application keeps its constant. That is the
recorded limit: `(CxTimeOfFn c)` answers by its constant in every arrival order, while
`(cxTimeOf c ?t)` answers the calendar time the author stated. A write reads the map's
stated rows (`nat-read/*stated-maps?*`), and a read reads the believed ones, so a merge
that restates the map, such as a meet's rewrite
([canonicalization.md](canonicalization.md#a-meet-a-stated-inclusion-absorbs)), moves
what a read answers and leaves what a write stores.

**The two meet at the merge, and that is what makes the order stop mattering.** Three
things can arrive in any order — the application, the fact naming its value, the
declaration — and each of the three landing last has an arm:

| Last to arrive | What happens |
|---|---|
| the application | mints `K`, which the visible value reaches as the next two rows say: a merge from a `:monotonic` value, copies from a `:default` one |
| a `:monotonic` fact | `(rewriteOf V K)`, derived from the fact and the declaration and placed where their contexts meet, retires the placeholder there, and the equality migration folds every use of `K` — its `natFormula` map included — onto `V` |
| a `:default` fact | each fact and each rule naming `K` takes a copy with `V` in `K`'s place, derived from the use, the fact and the declaration and placed where the three contexts meet; nothing is merged, so `K`'s own sentexes stay believed. Under the correspondence's `functionalInArg` mark the pair is no collision: no `equals` and no nogood joins `K` and `V` ([equality.md](equality.md#functional-infers-equality-instead-of-throwing)) |
| the declaration | each constant already minted for `F` is projected, then merged with or copied onto its value as the two rows above say |
| a use of `K` | takes its copy beside each visible `:default` value, as the `:default` row says |

The copies and the merges are derivations `chain/sync-values!` places
(`nat_test/a-default-value-reads-the-same-in-every-order`). A write that names `K` or a
value fact queues the constants it moves (`nat-read/note-values`, behind
`nat-read/values-reachable?`, two functor counts), and so does a settle, over the handles
whose labels moved, the facts a stored or removed defeat moved with no relabel, and the
facts and uses an `except` that arrived or left hides or shows
(`nat_test/a-default-value-whose-rival-is-defeated-or-excepted-takes-its-copy-in-every-order`,
`nat_test/a-use-whose-except-is-retracted-takes-its-copy-in-every-order`).
Each queued constant is brought to what the stored declarations, facts and uses owe: a
wanted derivation missing is placed and an owned justification no longer wanted is
dropped. A chaining run inside a write a throw takes back (`chain/*drop-covered?*` false:
`core/preview`'s batch and each `chain/*rollback-scope*` write) places the missing
derivations and drops nothing. It queues each constant that owes a drop back for the
settle, because a rollback restores no record below the write's mark
(`chaining_contracts_test/a-stopped-run-that-re-decides-a-value-copy-leaves-the-kb-as-it-found-it`,
`nat_value_maintenance_test/a-preview-re-chaining-a-rule-guarded-on-rewriteOf-hands-back-the-named-facts-at-their-handles`).
The settle chains from what it places, except
under a `{:chain? false}` write, which places the derivations and chains nothing from them.
The cost is linear in the uses of the queued
constant and reads no other constant's uses
(`lein perf --only default-value-beside-uses`). A copy rests on its fact, so a defeat of the fact
takes every copy OUT through ordinary labels
(`nat_test/a-default-value-defeated-takes-every-copy-out`). A copy's strength is capped by
its antecedents as a firing's is. A copy of a forced-monotonic sentence over a `:default`
fact is convicted void, and an equality sentence naming `K` takes no copy. A fact
re-asserted `:monotonic` brings the merge, whose migrated twins dedup onto the copies and
add a justification to each. A re-assert never lowers a class, so the way back is a
retraction and a `:default` assert: the merge leaves with the fact, and the copies are
derived again
(`nat_test/a-default-value-made-monotonic-and-default-again-ends-where-it-started`).

**A value applies where it is visible.** A read resolves an application to the value the
corresponding facts visible from the reading context name, each spelled under that
context's merges (`nat-read/correspondence-value`). A
merge or a copy is placed only where the placement context reads exactly one value beside
the placeholder, through the one correspondence the merge or copy was drawn from
(`chain/sync-values!`), decided over the believed facts that context sees. With
a single visible `(capitalCityOf Freedonia Fredville)` in `CxStory` and a write of
`(CapitalFn Freedonia)` in `CxUniverse`:

| The fact's class | A write in `CxStory` | The placeholder minted in `CxUniverse` | A goal in `CxStory` naming the application or `K` |
|---|---|---|---|
| `:monotonic` | stores `K`, restated as `Fredville` under the merge | retired in `CxStory` by `(rewriteOf Fredville K)`; `CxUniverse` reads `K` | reads `Fredville`, the representative |
| `:default` | mints `K` | stays; each use of `K` has a copy naming `Fredville` in `CxStory` | reads both spellings, `K` and `Fredville` |

Both hold in every arrival order, a `genlCx` edge included
(`nat_test/a-value-in-a-context-retires-the-placeholder-there-alone-in-every-order`). A
context that does not see the fact reads `K` alone
(`nat_test/a-context-that-does-not-see-a-default-value-reads-the-placeholder-only`). The
goal's second spelling is a second lookup: `res/visible-matches` answers a goal naming a
reified object constant with the matches of the goal spelled with the one value outside
`K`'s class the reading context sees (`res/copied-values`), behind the declaration
functor count. A copy rests on the use, so no copy runs from `V` back to `K`. A merge's
restatement of a corresponding fact is no second value for a context that reads the
original and the restatement as one term. A `genlCx` edge stored, removed or relabelled
queues the constants named by what the contexts of its `:gained-below` set store
(`special/note-moved-values`): a placement the move creates or retires has an ingredient
there, since a set of ingredients in `super`'s ancestor set has its placement at `super`
or above already.

The merge is a `rewriteOf`, so `V` represents the class
([defenses.md](defenses.md#a-placeholder-is-retired-by-rewriteof-not-equals)). A minted
constant is `:opaque` to `wff`'s same-role check — the naming invariants are conventions
over names a person *chose*, and what a reified NAT denotes is settled by its materialized
result types — so merging one into an individual is the intended move, not the import bug
that check catches.

**Several believed declarations for one function decide nothing at the mint.** Two
correspondences are two different claims about what `(F a…)` denotes, and choosing
between them would have to key on a handle, which belief may never do — so neither is
read and the application mints as if none were declared. The mint is projected through
each declaration, which also picks nothing
(`nat_test/two-declarations-for-one-function-decide-nothing`). A rule and a goal read
through every one ([below](#a-rule-or-a-goal-that-names-an-open-application)). The same
for a value: `correspondence-value` answers only when the context reads exactly one, and
a context reading two values beside a placeholder neither merges nor copies it. The same for a `rewriteOf` target:
`rewrite-target` answers nil when the believed `(rewriteOf T E)` declarations name two
targets, and two declarations of one target are one answer.

**A declaration respells where the reader sees it.** A rule's stored row reads the
declarations its own context's `genlCx` ancestor set holds, and a goal reads the ones its
reading context's ancestor set holds. A rule also reads each declaration its context
does not see at the contexts that see both: the spelling is stored at the maximal common
descendants of the rule's context and the declaration's (`res/exception-aware-placements`),
justified `respell` by the rule and the declaration, as a firing is placed. A rule stored
in `CxUniverse` beside a declaration in `CxSide` is held in `CxUniverse` and respelled in
`CxSide`; a goal read in `CxUniverse` answers nothing. A declaration an `except` hides
from a reader is not read there (`res/visible-declarations` asks `exc/hidden-fn`): a rule
below the except stays as written and held, and a goal below it reads no value through the
declaration. A `genlCx` edge stored, removed or relabelled re-spells the rules that apply
a function a declaration in the moved contexts declares, and, when a moved context stores
a rule, the rules of every declared function (`special/move-families`,
`chain/reconcile-corresponded!`): the `:held` rules applying
the function and the rules a correspondence of it respelled, with no read of its facts
or constants
(`nat_test/a-correspondence-respells-a-rule-where-its-context-meets-the-declarations-in-every-order`). A query
context or a variable context reads every declaration through a predicate variable, so
each reader matches the declarations it sees. The value side reads the declarations the
context sees as well: read-mode reification looks up an application's value through the
declarations its context sees (`res/correspondence-of`). A write names its own constant;
correspondence maintenance reads the declarations to place a projection, merge or copy
where the declaration is seen.

The declaration is read through the **index**, not a taxonomy cache. The read path
consults it beside the `rewriteOf` and dedup lookups; write-side maintenance reads the
declarations for queued constants. A KB declaring none pays one O(1) functor count per assert
(`res/any-corresponding-predicates?`). Nothing to integrate means nothing for `recover`
to rebuild — a correspondence works across a restart because the declaration is a
stored fact and always has been; `recover` holds the rules below again
(`checks/force-stored!`). It bites only for a `reifiable_function`: an undeclared
function's application is a raw compound the reify pass never visits.

### A rule or a goal that names an open application

The engine does not pattern-match a function application in an antecedent or a goal.
`res/kb-sentex`, the constructor every store and lookup builds a sentex through, respells a
rule whose antecedents hold an open application `(F a…)` of a `reifiable_function`, or of
a data-structure constructor ([A data structure is a structural term](#a-data-structure-is-a-structural-term))
(`res/respell-applications`). The application becomes a variable `?v`, and the literal
the correspondence makes equivalent to it, `(P a… ?v)` with `?v` at the declared position,
joins the antecedents. Inner applications are respelled first, and one application
written twice is one variable. The consequent stays as written, for every rule kind,
except that an application an antecedent names takes that antecedent's variable:

```clojure
(implies (tagged (FruitFn ?t)) (ripe (FruitFn ?t)))
;; is stored as
(implies (and (fruitOf ?t ?fruit) (tagged ?fruit)) (ripe ?fruit))

(implies (bears ?t ?o) (grownIn (FruitFn ?t) ?o))
;; is stored as written
```

An `equals` literal one of whose sides is an open application is the corresponding
literal itself, with the other side at the value position: `(equals ?food (FruitFn ?t))`
is `(fruitOf ?t ?food)`, in a rule and in a goal, and searches no equality.

A goal's open application of a function with a `symmetric` or commuting mark reads the
corresponding literal in every argument order the marks allow (`res/goal-alternatives`),
since the mint states the projection of the sorted expression. A pattern over a
`natFormula` or `rewriteOf` payload is probed in every argument order of the payload
(`res/nested-probes`), so `(natFormula ?k (PairFn Bea ?x))` and `(holds (PairFn Bea ?x))`
both read the constant of `(PairFn Ada Bea)`
(`nat_test/an-open-pattern-reads-a-commuted-application-in-either-order`).

The variable is named for the function, its `Fn` suffix dropped and its first letter
lowercased, with a hash of the application appended where the rule uses the name already.
Canonicalization renames it with the rule's other variables, so the two spellings store
one handle, and `why` and the browser show the predicate form. The DFS prover, the node
engine and rete read the stored rule, so none of them matches an application. A forward
rule concluding about an application mints it at each firing
([Derivation path](#derivation-path)); with a correspondence, the mint's projection states
the value through the corresponding predicate. A backward rule concluding about an
application answers no goal over it (Derivation path).

A function with several believed correspondences gives the rule one spelling per
correspondence, and a rule applying several such functions one per combination
(`res/rule-respellings`). The row keeps the spelling that reads each function's
content-least correspondence, so both written spellings still store one handle. Each
other spelling is stored beside it, justified `respell` by the rule and the declarations
it reads (`chain/sync-rule-respellings!`), so the rule answers through the union of its
correspondences and a declaration leaving takes its spelling with it. A read picks no
correspondence, so the union is order independent.

A rule whose antecedents apply a function its context sees no correspondence of is stored
as written and held in the `:held` forced set (`nat/held-application?`, written by
`checks/force-sentex!`): it stays IN in the network, so the spellings resting on it at
the meet contexts hold, and it is not believed, so it fires nothing and its application
is never matched as written ([nmtms.md](nmtms.md#the-forced-monotonic-set)).
A rule whose antecedents hold a variable-functor application, `(tagged (?fn ?t))`, is held
the same way ([What reification does not cover](#what-reification-does-not-cover)), except
where the compound sits in a sentence position (`res/formula-position?`). An application
inside an `unknown`, `thereExists`, `forall`, `exists`, `ist` or aggregate antecedent is not
respelled, so a rule holding one is held too. A quoting function's argument and a quoting
predicate's payload are mentions, neither respelled nor held. A generator's consequent
rule is not read: the rule it generates is respelled or held when it is stored.

A `modal_predicate`'s proposition is a mention on every path. An application in it stays
as written in an antecedent, a consequent and a goal, holds no rule, and is minted by no
firing ([Write path](#write-path)); the agent position is read as a term. So
`(implies (believes ?a (likes ?a (FruitFn ?t))) (fanOf ?a ?t))` is stored as written,
needs no correspondence, and matches the stored `(believes Ann (likes Ann (FruitFn
Apple)))`. A rule concluding `(believes Bob (likes Bob (FruitFn ?t)))` from `(tagged
(FruitFn ?t))` stores the application in the conclusion although its antecedent gives
`(FruitFn ?t)` a value, so the derived belief and the asserted one are one sentex
(`nat_test/a-modal-proposition-keeps-its-applications-as-written-on-every-path-in-every-order`).
Projecting the proposition into the agent's context is `BeliefProjectionProver`'s
([belief.md](belief.md#where-the-barrier-sits-and-what-it-covers)). `ist` and every other
sentence position are not mentions. An `ist` sentence holds in its context, so a ground
application in it is reified as one in a sentence stored there, and a rule holding an open
one is held as above. A fixed application in any other sentence position is respelled:
`(holdsIn ?c (tagged (FruitFn ?t)))` under `(arg holdsIn 2 sentence)`.
`kb-integrity` reports each function a held rule applies with no correspondence
([integrity.md](integrity.md#what-an-uncorresponded-function-finding-means)).

The hold does not read a consequent. A variable-functor application in a consequent fires,
and the firing mints the application its bindings make. An application in a consequent's
sentence position, `(believes Ann (grownIn (FruitFn ?t) ?o))`, is stored as written in
the conclusion, as `assert` stores it. An `unknown` consequent fires, and each conclusion
is dropped as `:not-well-formed` and filed in `violations` under the rule's handle, with
or without an application in it.

The rule follows the correspondence in both directions:

| The correspondence | The rule |
|---|---|
| arrives, the first its context sees | is respelled in place, leaves the `:held` set, and the settle joins it |
| arrives beside another | adds its spelling, which the settle joins; the row moves to the content-least spelling |
| leaves, another still believed | takes its spelling away, and the firings it made with it |
| leaves, the last its context sees | returns the row to its written spelling, held again |

`assert` records a respelled rule's written spelling on its row (`integrate/spellings-key`,
the record a permuting mark keeps), and the move back restores it. A row holding premise
assertions in two spellings splits, each assertion returning to its own spelling. The rows
are found as a reifiable mark's are (`chain/reconcile-reified!`), and through the antecedent
index of each predicate a declaration of the function names (`nat/corresponded-rules`).
A declaration stored or removed, asserted or concluded by a rule, queues the move on
`:respell` at the integration and removal choke points (`special/note-correspondence-move!`),
and the settle runs it, so every arrival order stores the same rule
(`nat_test/a-binary-correspondence-respells-a-rule-in-every-order`).
A stored declaration whose label a settle moves, as a void firing concluding it turns
valid or a valid one void, queues the move from the settle's touched set
(`special/note-relabelled-correspondences!`,
`nat_test/a-concluded-correspondence-respells-a-rule-as-its-firing-turns-valid-or-void-in-every-order`).
An `except` of a declaration arriving or leaving, or a `genlCx` move that shows or hides
one, queues the rules that read the declaration below the except's context or the edge's
sub (`special/note-excepted-correspondence!`). A rule is respelled there when a maximal
common descendant of its context and the declaration's sees that context
(`chain/reconcile-excepted!`,
`nat_test/an-except-of-a-correspondence-hides-it-from-the-rules-and-goals-below-it-in-every-order`).
A move that changes a rule's antecedents or its hold drops the firings the rule made in
the spelling it left, with the drops it filed in `violations`, and a rule left believed
fires again. A rule whose consequent names an open application is dropped and fired again
at every move, so its conclusions are minted under the marks and correspondences believed
after the move
(`order_independence_test/a-late-reifiable-declaration-re-spells-a-stored-rule-and-re-fires-an-application-head`).
A rule that concluded `(able ?x (SkillFn ?x))` before `SkillFn` was reifiable
therefore stores the conclusion and the constant the declaration arriving first makes.

The sentence positions a variable-functor rule's hold reads move the rule the same way. An
`arg`, `argN` or `quotedArg` declaration typed `formula` or under it, and a `genl` edge
putting a declared type under `formula`, stored or torn down, re-decide the rules with an
antecedent or a consequent on the declaration's predicate that hold a variable-functor
application (`nat/formula-declared-predicates`, `nat/formula-position-rules`). The move is
the row move above with the hold re-read (`chain/reconcile-formula-positions!`): a rule
left held keeps no firing, a rule left believed fires again, and a rule that also applies
a fixed function moves between its written and respelled spellings. `(implies (holdsIn ?c
(?p Rex)) (heardOf ?c ?p))` is held beside no declaration and believed beside `(arg holdsIn
2 sentence)`, whichever arrives first
(`nat_test/a-formula-declaration-releases-a-held-variable-functor-rule-in-every-order`).
An `arg`, `argN` or `quotedArg` declaration on `stored` or `monotonic` re-decides the
rules reading through a `(stored S)` or `(monotonic S)` antecedent. The rule index files
that antecedent under `S`'s key (`rules/antecedent-key`), and `nat/formula-position-rules`
reads the term index for either wrapper to find the rule
(`nat_test/a-formula-declaration-of-stored-releases-a-rule-reading-through-it-in-every-order`).
A negated antecedent `(not (p …))` files under `[:not p]` (`rules/antecedent-key`).
`nat/formula-position-rules` reads that bucket beside `p`'s, so a declaration on `p`
re-decides a rule with a negated antecedent on it
(`nat_test/a-formula-declaration-releases-a-negated-antecedent-rule-in-every-order`).

A goal is respelled before it is answered (`res/goal-alternatives`). A function with one
believed correspondence reads its predicate: `prove (grownIn (FruitFn ?t) ?o)` asks
`[(fruitOf ?t ?fruit) (grownIn ?fruit ?o)]`, and its answers bind `?fruit` too. A function
with several reads the declaration and a predicate variable, so the goal answers through
each correspondence and merges the answers:

```clojure
(favoriteFood Ann (FruitFn ?tree))
;; with fruitOf and producesFruit both declared, asks
[(functionCorrespondingPredicate FruitFn ?fruitPredicate 2)
 (?fruitPredicate ?tree ?fruit) (favoriteFood Ann ?fruit)]
```

A variable-functor application reads every function's declarations the same way:
`(favoriteFood Ann (?fn AppleTree))` asks `(functionCorrespondingPredicate ?fn
?fnPredicate 2)`, `(?fnPredicate AppleTree ?fnValue)` and `(favoriteFood Ann ?fnValue)`,
and binds `?fn` to the function. Declarations putting the value at different positions
are different literal shapes, so the goal runs one conjunction per distinct position and
merges their answers, each projected onto the variables every conjunction binds:
`(owns Bob (?fn Xing North))` answers `?fn StreetCornerFn` from
`(functionCorrespondingPredicate StreetCornerFn streetCornerOf 1)`,
`(streetCornerOf Lot Xing North)` and `(owns Bob Lot)`. A variable-functor compound in a
position an `arg`, `argN` or `quotedArg` declaration types as a `formula`
(`res/formula-position?`), or in a construct's argument, is a sentence pattern and is not
expanded: `(believes Ann (?p Rex))` matches `(believes Ann (dog Rex))`. An `and` goal is
read as its conjuncts.

`prove`, `provable?`, `query` and their bounded forms merge the conjunctions. The readers
that report on one search, `query-status`, `abduce`, `search-tree`, `compare-tacticians`
and `prove-within`, refuse a goal that needs more than one with a `:shape` refusal
(`quasiquote/prepare-conjunction-for-read`). A goal applying a function with no
correspondence answers nothing: the application is replaced by `nat-read/no-match`. A
**ground** application in a goal keeps the
[read path](#read-path)'s reify, which resolves it to the constant, value or `rewriteOf`
target the KB holds for it; with a correspondence the respell reaches the same term
through the projection or the value's fact. `ask` reads one sentence and expands no rule,
and a stored fact holds a constant rather than an application, so an open application in
an `ask` goal finds nothing.

## A data structure is a structural term

`resources/kb/upper/structure.txt` declares four collection constructors. Each is an
`unreifiable_function` and an `unbounded_arity_function` with `arityMin` 0, so a ground
application stays a structural term whose elements a reader sees, and `(ListFn)`,
`(SetFn)` and the others are the empty structures. The term marks
([canonicalization.md](canonicalization.md)) give each kind its canonical spelling:

| kind (type) | term | order | repeats | marks |
|---|---|---|---|---|
| list (`list`) | `(ListFn a b b)` | content | kept | none |
| multiset (`multiset`) | `(MultisetFn a b b)` | sorted | kept | `commutativeInArgAndRest` |
| set (`finite_set`) | `(SetFn a b)` | sorted | dropped | `commutativeInArgAndRest`, `distinctInArgAndRest` |
| map (`map`) | `(MapFn (EntryFn k v) …)` | sorted | dropped | as a set |

So `(SetFn b a a)` and `(SetFn a b)` are one sentex, `(ListFn b a)` and `(ListFn a b)` are
two, and `(SetFn a (SetFn b c))` keeps its inner set as one element. `EntryFn` is binary,
keeps its order and builds a `map_entry`, and `(argAndRest MapFn 1 map_entry)` refuses a
`MapFn` argument that is not one, so `(MapFn 1 2)` is refused `:arg-type`. An entry is a
pair rather than a collection, so `map_entry` is disjoint from `data_structure` and the
four types below. The four types sit under `data_structure`, under `nowhere_never`, and
a `separating` declaration holds them apart: `(SetFn 1 2)` and `(MultisetFn 1 2)` are two
structures with the same elements. `data_structure` is disjoint from `logical`,
`linguistic`, `quantitative` and `syncategorematic`: the structure is a value a term
denotes, and the written term is linguistic.

Four relations read a structure, with the structure last and the outputs first, as
`evaluate`'s are:

| relation | holds when |
|---|---|
| `(elementOf ?x ?s)` | `?x` is an item of a list, an element of a multiset or set, or an entry of a map |
| `(cardinalityOf ?n ?s)` | `?s` has `?n` elements, a multiset counting each repeat |
| `(multiplicityOf ?n ?x ?s)` | `?x` occurs `?n` times: counted in a list or multiset, 1 or 0 in a set or map |
| `(valueAt ?v ?k ?s)` | `?v` is a map's value for key `?k`, or a list's item at position `?k`, counted from 1 |

Each constructor declares a corresponding predicate at position 1, so the structure comes
first, since a variadic tail has no fixed last position: `(listOf ?list . ?items)`,
`(multisetOf ?m . ?elements)`, `(setOf ?set . ?elements)`, `(mapOf ?map . ?entries)` and
`(entryOf ?entry ?key ?value)`. Each states its argument 1's type, `list` to
`map_entry`, though core.txt's correspondence rule derives it from the constructor's
`result`: a stated constraint holds if the rule or the `result` moves
([oe-principles.md](oe-principles.md#no-silent-side-effects)).

`provers/StructureProver` answers all nine, authoritative, and `wff` refuses each as a
stored fact (`wff/structure-problems`), so a structure's elements are read from its term
and never materialized:

- **A relation needs its structure ground.** An open `?x` binds one element of each
  equality class the asking context reads, in the order the term holds them; a map's
  elements are its `EntryFn` entries.
- **A map gives each key one value.** A ground `MapFn` term with two entries under one
  key and different values is refused at the write (`:not-well-formed`,
  `checks/term-shape-problem`). The check compares by identity, so two keys a later
  `sameAs` merges stay stored. A context that sees the merge reads a map giving that key
  both values: `valueAt` answers each, and `cardinalityOf` counts both entries.
- **Equality is read in the asking context.** A ground element, key or value is compared
  in that context's normal form, as `different` is (docs/equality.md). A set's
  cardinality counts its elements' equality classes and a map's its entries', and a
  multiset's multiplicity counts `A` twice in `(MultisetFn A B)` where `(sameAs A B)`
  holds. The term marks compare by identity, since one
  sentex serves every context, so `(SetFn A B)` stays two arguments after `(sameAs A B)`
  and `cardinalityOf` reads 1 for it from a context that sees the merge.
- **A corresponding predicate reads both ways.** Ground elements bind the structure to the
  canonical term: `(setOf ?s 2 1 2)` binds `(SetFn 1 2)`. Over a ground structure the
  element arguments are patterns, ground, open or compound, matched by the kind's own
  equality: a list's and an entry's in order; a multiset's each taking one occurrence; a
  set's or a map's each naming an element, two of them the same one if they unify with it.
  Without a dotted rest the patterns name every element; with one the rest binds the
  elements none names, in canonical order. So `(setOf (SetFn 1 2) 1 2 ?x)` binds `?x` to 1
  and to 2, `(setOf (SetFn 1 2 3) 2 . ?r)` binds `?r` to `(1 3)`, and
  `(multisetOf (MultisetFn 1 2 2) 2 ?x ?y)` binds `1 2` and `2 1`. `v` open patterns
  answer up to `m^v` ways over `m` elements.
- **A pattern inside a structure is read through its corresponding predicate.** An open
  application of the five constructors (`sx/structure-functions`) in a rule's antecedent
  or in a `prove` or `query` goal is respelled as a `reifiable_function`'s is
  ([A rule or a goal that names an open application](#a-rule-or-a-goal-that-names-an-open-application)):
  `(implies (holds ?k (SetFn 1 2 ?x)) (outOf ?k ?x))` is stored as
  `(implies (and (holds ?k ?set) (setOf ?set 1 2 ?x)) (outOf ?k ?x))`, so it answers `?x`
  1 and 2 over a stored `(SetFn 1 2)`, and 3 over `(SetFn 1 2 3)`. The added literals run
  ahead of the rule's own deferred literals, a structure's before the structure inside
  it, so `(SetFn (SetFn ?a) ?b)` reads the outer set first and a `(lessThan ?x 5)` after
  the pattern tests the `?x` it bound. A deferred literal keeps its structure as written:
  `(elementOf ?x (SetFn . ?xs))` matches nothing, and computes from the set its bindings
  build. A backward rule's head
  stays as written, so the goal `(qq (SetFn Bx Pp ?x))` reads `[(qq ?set) (setOf ?set Bx
  Pp ?x)]` against a head `(qq (SetFn ?y Qq Bx))` in any argument order. `ask` reads one
  sentence, so it matches an open structure application as written, over the argument
  arrangements a stored fact can hold at the length written
  ([canonicalization.md](canonicalization.md#compounds-below-the-literal-sorted)):
  `(SetFn 2 ?x)` finds a stored `(SetFn 1 2)`, and `(SetFn 1 2 ?x)` does not.

All nine are in `sentex/deferred-predicates`, so a forward rule computes them after the
antecedents that bind their inputs (`chain/solve-deferred`). A relation's inputs are its
structure. A corresponding predicate's are its elements, or its structure where the other
antecedents bind the structure and not every element (`sentex/deferred-input-vars` under
the bound variables), so a rule builds a structure from a rest variable:

```clojure
(implies (and (intersection ?c . ?types) (elementOf ?t (SetFn . ?types)))
         (genl ?c ?t))
```

concludes a `genl` edge for each type of an intersection at any arity, and a rule that
binds a structure reads its elements through the corresponding predicate. A dotted
literal with a concrete functor
matches stored facts of every length: `candidate-handles` reads the functor's extent and
`unify` binds the rest (`structure_test/a-dotted-pattern-matches-stored-facts-of-every-length`).

## Display / export

`nat/expand-expression` reverses the map, recursively rebuilding a reified constant
back to its functional expression — `(color (FruitFn AppleTree) Red)`, never a raw
`nat/` symbol. Non-reified NAT content is returned unchanged (same identity); only
reified NAT-bearing forms are rebuilt.

**A constant is never what a reader sees.** It is an implementation of term *identity*
— a `nat/`-namespaced hash is not a name anybody wrote — so a display layer resolves
it, and `vaelii.core` carries the pair that lets one: `reified-term?`, a pure test on the
reserved namespace that adds no work on a KB that has minted none, and
`term-expression`, **one hop** of the map. One hop rather than the whole expansion,
because a caller rendering each term individually — linking it, colouring it — recurses
and keeps every level addressable; `expand-expression` is the flat answer for a caller
that wants the form and not the parts. The browser does the former, showing the
expression with **bold violet parens** and the opening one linking to the constant's own page
([web.md](web.md), "A reified term is never shown as its constant").

## Rename and remove — keeping the 1:1 invariant

**Rename** is an equality assert, or a term operation. `rename-term!` and `merge-term!`
restate each premise through its NAT's expression and retract the original
([api.md](api.md#contract-notes-term-operations)), so the old constant's row goes with
its last use, under **Remove** below. A writer-spelled constant (`nat/writer-spelled?`)
is not restated through its expression: its map is restated as written, and a premise
naming it keeps the constant
(`term_edit_test/a-rename-reads-as-the-kb-written-with-the-new-name-in-every-order`).
The rest of this section is the equality.
`(rewriteOf MalusTree AppleTree)` retires
`AppleTree`; the equality **migration** ([equality.md](equality.md)) restates every
sentex naming it, including `(natFormula K (FruitFn AppleTree))`, whose rewritten twin
is `(natFormula K (FruitFn MalusTree))`. `K` stays **stable** — it is not the term
renamed — so nested NATs referencing `K` need no cascade. A rename can collapse two
NATs onto one expression. The collision repair (`nat/collision-merges`, behind the
reified-constant presence check) restores the 1:1 invariant: it merges each colliding
group's constants into its lexicographically-smallest survivor via a further equality,
which migrates their uses. A collision holds where a context sees both rows, so the
repair runs per context. It visits the contexts holding the rows most general first, and
derives each equality in the context that reads the collision. It skips a pair a visible
equality already merges. Each equality is derived under the informant `natFormula` from
the two rows and the `genlCx` edges its context sees them over. The merge therefore
holds while the collision does: retracting the rename takes out the twin row, then the
merge. Retracting a `genlCx` edge the merge rests on draws it again over a path that
remains, with each collision a merge it stores restates (`special/rederive-descended`;
`nat_test/a-collision-merge-holds-while-some-genlcx-route-to-its-rows-does`).
A merge derived in `CxQ` joins `(FruitFn AppleTree)` and
`(FruitFn MalusTree)` in `CxQ` alone, and `CxUniverse` keeps the two constants apart.
Three writes can join a collision, and each reads only the rows it can have joined. An
equality reads the rows naming its terms' classes, and a mint's `natFormula` the rows naming
its expression's merged arguments. A `genlCx` edge reads the rows stored in the contexts it
shows a reader under its lower context, and each row sharing a constant with one of them:
the twin migration restates at a reader. It also reads the rows naming a term that a merge
stated in those contexts, or one the edge derives, puts in play. To those it adds the rows
sharing an expression with any of them, so a row below the lower context that the edge
joins to no other row is not read (`lein perf`'s `genlcx-edge-over-formula-rows`). A mint's
`natFormula` also reads the rows of its expression as
spelled when a merge's twin is among them. A write mints beside a twin, and a rewrite of a
compound argument (a meet a stated inclusion absorbs) puts no symbol argument in an
equality class, so the merged-argument read misses the twin. A collision an import stored
stays until a caller asks `colliding-constant-groups`
([defenses.md](defenses.md#the-collision-merge-reads-the-merged-class-not-the-whole-map)).
The retired spelling stays a usable *question*: a goal naming the old term
goal-rewrites to the new expression and still resolves to `K`.

The invariant holds **per reify namespace**. An expression written in a context slot maps
to a `cx/` constant beside the `nat/` one its argument-position use maps to, and every
`E → K` read and the collision grouping take the namespace they want
([context-nat.md](context-nat.md#one-constant-per-expression-per-namespace)).

A collision can also run the other way — one constant mapped to two expressions — and
until the repair reaches it, **every reader of the map takes the same one**: the
content-least (`nat/authoritative-expression`, the choice `dedup-constant` makes on the
other side of the map). That is what keeps the orphan sweep coherent: `orphan?` decides
orphanhood against the expression `bookkeeping-handles` then computes the retraction set
from, so no verdict about one expression retracts records belonging to another. A merge
maps its representative to a second expression too, through the migration twin of the
other constant's map. A stated map answers ahead of a twin (`nat/denoted-expression`), so
a re-spell expands the representative to the expression it was minted for.

**Remove** is retraction. When the last stored use of a reified NAT goes, its `natFormula` map
and materialized types would dangle a raw `nat/` symbol — so `remove-orphaned-nats!`
(run after `retract!` and `edit!` behind the reified-constant presence check, suppressed
while already removing orphans)
collects every constant whose only remaining **stored** sentexes are its own bookkeeping.
Stored, not believed: a use sitting OUT revives when the defeat above it lifts, and an
inert use (a labeling's choice head) has no TMS node at all — either would dangle if a
sweep counted only belief, and re-reifying the expression would mint a second constant
beside the first. A
**correspondence projection** is bookkeeping for this: like a result type it states what
the constant *is*, and counting it as a use would make every placeholder immortal.

**Bookkeeping is decided by authorship, not by shape.** `K`'s own sentexes are its
`natFormula` map plus exactly the rows `mint-nat!` placed for it, in whichever context the
placement wrote each one to. A placed row is a `(T K)` or `(genl K T)` with a justification
under `result` or `genlResult` that has a map of `K` among its antecedents
(`nat/nat-bookkeeping-of?`). A row a caller stated with no such justification is a use. A
correspondence projection, derived from `K`'s map and a declaration
(`nat/projected-from?`), is `K`'s own too, and a merge `(rewriteOf V K)`, derived from a value fact and
a declaration, counts as a use. A record the argument-type entailment
derives off `K`'s own sentexes alone is `K`'s own as well (`nat/entailed-from?`), and
leaves with them. Two such records are a membership an argument declaration on
`natFormula` or a `resultArg` of `F` derives off the map, and the `(predicate K)` the
declaration on `genl` derives off a materialized `(genl K T)`. The test follows the
source of each justification, so a record entailed off such a record is `K`'s own too;
a record with one justification resting on a use, or a rule's conclusion, is a use.
Everything else naming `K` is somebody's
assertion whatever its arity — `(prime K)` is a claim about `K` exactly as `(noted Author
K)` is, and a sweep reading arity alone would retract the claim along with the constant.
The `natFormula` clause is tested first. A justification is read only for a row of the
shape `(T K)` or `(genl K T)`, so a constant a teardown collects, which has its map and
nothing else left, reads none. Retracting a `result` declaration after
the mint takes the materialized `(T K)` with it, and the uses alone then hold `K`
(`order_independence_test/a-retracted-result-declaration-reads-as-never-declared`).

**The answer is realized before the caller acts on it.** `bookkeeping-handles` decides
membership by re-reading `K`'s `natFormula`, and its caller retracts that map. A lazy
answer read after the map's retraction calls every later sentex "not bookkeeping" and
leaves it stored, naming a collected constant, in the term-index orders that yield the
map first. Both the per-constant set and the sweep's per-round orphan list are realized
before the round's first retraction.

**The sweep asks about the region the teardown removed, not about the KB.** A constant
becomes an orphan only when something that referenced it goes, so the candidates are the
constants the departing sentexes named (`orphans-named-by`), and each is settled by one
inverted-term-index read — `orphan?`, since a constant's uses, its map and its
materialized types are all sentexes naming it ([indexing.md](indexing.md)). What a
retraction costs is the size of what it removed, and a KB that has minted a hundred
thousand NATs the retraction is not about adds nothing to it.

**A use whose belief rests only on the candidates' own bookkeeping counts as theirs.** A
mark an eager reification reads can be derived again from the constant it minted:
`(unqualified_kinship_predicate p)` mints `(GeneticKinFn p)` and `(ChosenKinFn p)`, and
each map's correspondence projection, `(geneticVersionOf p K)`, gives the mark back
through `geneticVersionOf`'s argument declaration. `orphans-in-cycle` reads the candidates
jointly: with the bookkeeping of all of them forced OUT, `jtms/grounded-in-region`
labels their consequence closure, and a derived use it reads OUT is the candidates' own.
A candidate with a premise use, or a use believed without the bookkeeping, leaves the set,
and the test runs again over the rest. A retracted premise that stays believed removes
nothing, so `retract!` and `edit!` pass its handle as well, and the first round adds the
constants whose map its remaining support reaches (`support-maps`)
(`nat_test/a-mark-its-eager-mints-derive-again-leaves-with-them-in-either-order`).

**A `cx/` context constant is collected by the same sweep**, with its extent as one more
source of liveness: `orphans-named-by` reads a removed sentex's **context** beside its
sentence, and `orphan?` reads the extent, one O(1) `count-in-context`, before the term
index ([context-nat.md](context-nat.md#orphan-collection-a-context-is-a-place-as-well-as-a-name)).

The removals reach the sweep through `integrate/*removed-sink*`, the record the removal
choke point fills while a teardown runs, because they arrive from three places: the
dependency-directed sweep; the settle that follows it, where an exception that starts
holding blocks a justification and what it solely supported is deleted
([exceptions.md](exceptions.md)); and the orphan sweep's own retractions. The third is
how **the region grows with the fixpoint** — removing an orphan removes the `natFormula`
sentex holding its expression, so a reified NAT nested in that expression is a candidate
on the next round. A cascade is therefore found by the rule that found the first orphan,
and the loop ends on the round that removes nothing.

`preview`'s rollback is the one caller that asks the whole KB instead
(`orphaned-constants`): the batch it undoes runs with the settle sweep off
([preview.md](preview.md)) and reaches the orphan sweep at no point, so the claim it owes
— the KB is as it was found — is about all of it rather than about one teardown's region.

## A reifiable mark moving

The write path spells a sentence by the marks believed when it is written, so a
`(reifiable_function F)` mark that starts or stops holding after sentences naming `F` are
stored changes how those sentences would be written. The settle that follows the move
re-spells them (`chain/reconcile-reified!`), so the store holds what a KB told the same
sentences with the mark already in place holds:

| The mark | What the settle re-spells |
|---|---|
| arrives: asserted, derived, or revived from OUT | each stored ground application of `F` becomes its term, minted as `assert` mints it |
| leaves: retracted, or OUT | each use of a constant minted for `F` names the application again |
| is defeated or excepted at or above a use's context, so no reader of the use believes it | the use is spelled as written, and its constant is collected |
| is defeated or excepted below a use's context, so the use's readers disagree | the use stays as written, and the reified use is stored beside it, justified `respell` by the use and the mark |
| a `symmetric` or commuting mark of `F` is defeated or excepted below a use's context | the use names the constant of its written order, and the use naming the sorted constant is stored beside it, justified `respell` by the use and the mark |

The move is noted where the mark changes in the taxonomy (`special/note-permuting-moves!`,
beside the permuting marks), on the `:respell` queue the settle drains. A `symmetric` or
commuting mark on a reifiable `F` is noted the same way, at its arrival
(`integrate/commute-existing`) as at a leaving or a relabel, since `F`'s constants are named
by their expressions sorted. The region is read
off the inverted term index (`nat/respell-region`): every stored sentex holding an
application of `F`, and every use of a constant whose expression holds one, at any
nesting. A constant's own bookkeeping is not a use and does not move. A quoting
predicate's payload is a mention and does not move either. Each row is re-spelled by
expanding its constants and reifying again (`nat/respelled`), which is the write path's
own walk. A rule's antecedents move the same way: a rule whose antecedents hold an open
application of `F` is respelled through `F`'s correspondence or held, and a rule whose
consequent holds one fires again
([A rule or a goal that names an open application](#a-rule-or-a-goal-that-names-an-open-application)).
A settle that stores the readers' spellings of a new use, with no mark moved
(`[:reifiable-use F]`), fires no rule again: the rule's firings were placed under the
marks that hold.

- **A row moves in place** when no row holds its new spelling, keeping its handle,
  premise mark and justifications (`integrate/move-row!`, the move a late `symmetric`
  mark makes). Otherwise it folds into that row. A re-asserted use therefore dedups to
  the moved row instead of storing a second one.
- **A nested application is re-keyed.** A constant's name hashes its expression, and the
  expression holds its inner applications already reified. A use stored while the inner
  function was undeclared names the constant of the raw inner application. When the inner
  mark arrives, that use moves to the constant of the re-keyed expression, and the first
  constant is left with its bookkeeping alone.
- **A row is split by its recorded spellings.** When the written spelling an assertion or
  a firing recorded reifies to another constant than the row's own spelling does, as an
  application of `F` written unsorted does once `F`'s commuting mark leaves, each piece
  goes to the row its written spelling reifies to (`chain/reconcile-recorded-fact!`,
  `split-row!`). A row left holding no piece is retracted, and its conclusions are drawn
  again from the rows its pieces moved to.
- **A membership moved onto a constant withdraws the mints it makes redundant.** Each
  unary row on the constant is asked the withdrawal question
  (`chain/note-moved-memberships!`), as `recover` asks of every stored mint, so the mark
  arriving after the facts leaves the store a recover leaves
  ([argtypes.md](argtypes.md#pruning-what-the-kb-says-more-specifically--vaelii_prune_subsumed_mints-on)).
- **A firing's stored bindings are read re-spelled.** A firing records its bindings as
  they matched, so one placed before the mark arrived binds the application. The
  re-check that decides whether a firing is blocked reads each such binding as its
  constant (`chain/settled-bindings`), as it reads a merged term at its representative.
  A `recover` re-checks every firing, so it keeps the ones the running KB holds. A guard
  is asked at each reader with the bindings as that reader spells them
  (`chain/reader-bindings`, at the readers `chain/binding-readers` finds), so a reader
  that does not believe the mark reads the application its rows hold.
- **The constants the moved rows stop naming are collected** by the orphan rule of
  [Rename and remove](#rename-and-remove--keeping-the-11-invariant), over the spellings
  the rows moved off. A settle has no teardown entry point, so each bookkeeping handle is
  taken out through `integrate/take-out!`.

**A map that leaves while uses still name its constant re-spells those uses.** The region
walk reaches a constant only through its stored `natFormula` map, so a map retracted
before the mark would leave its uses spelled with a constant nothing expands. The teardown
that removes the map reads the expression off its removal record and re-spells each
remaining use, and each use of a constant whose expression names the departed one, with
the departed constant written as that expression (`chain/reconcile-stranded!`, run from
`nat-maintenance/collect-orphans!` before the orphan sweep). Under a believed mark the
use keeps its spelling and the constant is minted again, map included, under a new
handle. With the mark gone the use names the application. The mark and its maps
therefore leave the same store in any retraction order.

A reader that does not believe the mark reads no row naming a constant minted for `F`,
the mint and its result types included, and a reader that believes it reads no row holding
an application of `F` unreified (`res/without-unbelieved-spellings`). A reader reads no row
naming a constant whose expression the permuting marks it believes sort otherwise. A goal
is reified with the marks its reader believes (`nat-read/maybe-reify-for-read` given the
reader, `nat-read/sorted-by-at`). A firing names an application by the permuting marks the
readers of its placement context agree on, or by its written order where they disagree
(`chain/home-sorted-by`). The readers are found as for a permuting mark
([canonicalization.md](canonicalization.md#a-mark-a-reader-does-not-believe)), and a write
naming such an application queues the function for the settle (`nat/queue-split-uses!`).

The settle reaches stored rows, believed or not, so a use sitting OUT is spelled as the KB
spells it when its defeat lifts. A declaration written before any application finds only
its own declarations about `F`, and a KB declaring no reifiable function queues nothing.
A store recovered from rows written before this re-spelling existed keeps them, and
retracting the declaration and asserting it again runs the sweep. `recover` runs the sweep
for each reifiable function a `symmetric` or commuting mark holds of
(`nat/permuted-reifiable-functions`), so a use a store holds under the constant of an
application's written order moves to the sorted one's.

A `(result F T)` or `(genlResult F T)` asserted after constants were minted for `F`
materializes `(T K)` or `(genl K T)` on each of them, justified as the mint justifies it
when the declaration comes first (`nat/re-place-result-types!`). A mint's `(natFormula K E)` map, whose
`K` is the constant `E` names, gets the same `(T K)` or `(genl K T)` and the same
justification when it is asserted after the declaration, as a text KB's reload asserts it.

## Where it lives

- `vaelii.impl.nat-read` — below `provers`, so `BeliefProjectionProver` calls it: the
  detectors (`reified-nat-symbol?`, `reifiable-function?`, `reifiable-ground-nat?`), the
  `E → K` lookups (`dedup-constant`, `rewrite-target`, `correspondence-value`), the shared reify walk (`reify-in`), the read mode
  (`maybe-reify-for-read`, `reify-existing`, `resolve-for-read`), and `note-values`, which
  queues the constants a write or a relabel moves the values of. Reads through
  `resolution` and `reads`.
- `vaelii.impl.nat` — `held-application?`, the lookups `nat-expression`, `result-types` /
  `genl-result-types` and `corresponded-rules`, `expand-expression`, the write mode
  (`maybe-reify-nats`, `mint-nat!`), and the rename / remove / correspondence maintenance — the orphan questions among it
  (`orphan?` per constant, `orphans-named-by` over a region, `orphaned-constants` over
  the KB, `reified-nats-in` for the candidates), `collision-merges`, the merges a
  collision owes, and `re-place-result-types!`, the declared result. Reads the store,
  taxonomy and belief directly, and reaches assertion through `wiring/assert-sentence`.
- `vaelii.impl.resolution` — the correspondence reads (`correspondence-of`,
  `believed-correspondences`, `corresponding-values`), the second spelling a goal naming
  a placeholder reads (`copied-values`), and the respell of a rule's and a goal's open applications
  (`respell-applications`, which `kb-sentex` runs).
- `vaelii.impl.nat-maintenance` — the sequencing the write paths run around that:
  `reconcile-assert` once a sentence is stored (the collision merges, derived and
  re-chained, the result types a declaration, a map, a bound or a time moves, the correspondence derivations it moves, then the structural `genlCx` edges the fact entails and the merges
  those edges license) and `collect-orphans!` on the `retract!` and `edit!` sweeps, which
  re-places the derivations the removal moved and loops `remove-orphaned-nats!` to a
  fixpoint. The teardown entry point is an argument, so the
  engine requires nothing above it.
- `vaelii.core` — the reify call sites: the write-path reify at the head of `assert`,
  the read-path reify at the query entries, and one call into
  `vaelii.impl.nat-maintenance` per maintenance site.
- `vaelii.impl.chain` — `reify-conclusion`, the derivation-path reify `place-conclusion`
  runs on a fired conclusion, with the checks asked before the mint. It runs only when
  `nat/names-reifiable-nat?` holds, a walk that rebuilds nothing. Also `reconcile-reified!`, the
  settle's re-spelling when a reifiable mark or a correspondence moves, and
  `sync-values!`, the projections, merges and copies of the queued constants, and
  `reconcile-excepted!`, the re-spelling when an `except` of a declaration moves.
- `vaelii.impl.integrate` — `*removed-sink*`, the removal choke point's record of what a
  teardown took away, which is the region the orphan sweep runs over.
- `vaelii.impl.special` — the two function-kind prop marks, the correspondence's
  wff-only entry, the equality-arm skip for a compound-arg `rewriteOf`, `derive-merge`,
  which a merge is stored through, and `note-moved-values`, the constants a `genlCx` move
  queues. `note-correspondence-move!` queues the function of a declaration stored or
  removed, `note-relabelled-correspondences!` one whose label a settle moved, and
  `note-excepted-correspondence!` one an `except` moved.
- `vaelii.impl.checks` — `convicting-result-type`, the arm `args-problem` and
  `genls-problem` read a compound argument through ([argtypes.md](argtypes.md)), and the
  `force-sentex!` arm that writes the `:held` set from `nat/held-application?`.
- `vaelii.impl.quasiquote` — `prepare-conjunction-for-read`, the goal respell.
- `vaelii.impl.wff` — `function-decl-problems`, `correspondence-problems`, the
  `:opaque` role a minted constant carries through the same-role check, and the
  `equality-problems` waiver for a compound-arg `rewriteOf`.
- `resources/kb/upper/core.txt` — the seven NAT predicates, declared and documented.

## What reification does not cover

- **A commuted application's lookup reads a `natFormula` map at the sorted expression
  alone.** A `rewriteOf` payload is read in every order the marks allow
  (`nat-read/map-rows`), and a `natFormula` map is not, so a constant minted before the
  mark arrived is moved off rather than reused, and a map stated by hand unsorted names a
  constant no lookup finds. A corresponding fact is read at the sorted expression too, so
  under a corresponding predicate that does not commute a fact written unsorted names no
  value. A rule's open application reads the corresponding predicate in its written order
  alone, so `(implies (holds (PairFn Bea ?x)) …)` does not fire on `(holds (PairFn Ada
  Bea))`, whose projection is stated sorted.
- **An unreified NAT is indexed as written.** The structural trie walks into a stored
  application, and the term index keys a ground one whole beside each symbol and ground
  compound inside it ([indexing.md](indexing.md)), so `find-sentexes` on `(SetFn 1 2)`
  finds the facts holding that set. No index keys a number or a string inside one.
- **An existential rule head is not skolemized here** ([skolem.md](skolem.md)).
- **A term operation does not restate a `natFormula` map stated outside CxUniverse.** The
  respell reads a constant's map in CxUniverse only (`nat/nat-expression`,
  `nat/stranded-uses`), so `rename-terms!`, `merge-terms!`, `copy-terms` and
  `remove-terms!` refuse `:nat-map-outside-universe` when they reach such a premise
  (`term_edit_test/each-term-operation-reaching-a-map-outside-cxuniverse-is-refused`).
- **A rule's open application in an antecedent is read only through a correspondence.**
  With no believed `functionCorrespondingPredicate`, a rule whose antecedents apply the
  function is held inert and a goal applying it answers nothing
  ([A rule or a goal that names an open application](#a-rule-or-a-goal-that-names-an-open-application)).
  An application inside an `unknown`, `thereExists`, `forall`, `exists`, `ist` or
  aggregate condition is held with one too. One inside a `modal_predicate`'s proposition
  is matched as written, and only a stored belief spelled the same way answers it.
- **The respell reads the reifiable mark unscoped.** A reader that does not believe the
  mark reads the rule respelled.
- **No rule reads a variable-functor application in an antecedent.** A rule whose
  antecedents hold `(?fn a…)` outside a sentence position is held inert and fires nothing;
  only a goal expands one.
- **A backward rule's consequent does not meet a respelled goal.** A goal over an
  application, or over the constant minted for it, does not reach a backward rule whose
  consequent names that application.
- **A sentence position moves a rule only when its declaration or `genl` edge is stored
  or torn down.** A declaration a rule derives re-decides no rule as it arrives, and one
  hidden from a reader by an `except` re-decides none.
- **A variable-functor goal matches no stored compound.** `(likes ?x (?f Bob))` reads only
  the declared correspondences, so a structural application of an undeclared function
  stored as a compound term does not answer it.
- **An `unreifiable_function`'s application is computed, not reified.** A rule matches it
  as written, and the respell does not read it.
- **A forward rule's variable type antecedent reads a result type over mentioned
  applications only.** A `(time_point ?w)` antecedent answers an `(InstantFn …)` term that a
  believed stored fact mentions, and the firing goes with the last such fact
  ([inference.md](inference.md#a-type-an-applications-function-declares)). An application
  no stored fact mentions fires no forward rule. A backward rule and a goal read the
  declaration for any application.
- **A context that does not see `CxUniverse` reads no collision repair.** Its reads
  resolve an expression to the content-least constant it reads (A NAT resolves under the
  reader's merges), and the uses of the other constant do not answer there.
- **A spelling rename nested in a quoted compound reaches a reader only through a twin.**
  `class-spellings` varies the symbol arguments at the top level, so a reader that does
  not see `CxUniverse` does not resolve `(Quote (foo Muffet))` through a rename of
  `Muffet` stated in a context it sees.
- **A placeholder is retired in each context holding a `:monotonic` value, separately.**
  With `(capitalCityOf Freedonia Fredville)` in `CxA` and `(capitalCityOf Freedonia Libertyville)`
  in `CxB`, a context seeing both reads the placeholder as `Fredville` and as `Libertyville`, so
  it reads the two as one term.
- **A reifiable mark leaving does not re-spell a use whose application resolved to a real
  term.** A `rewriteOf` target, a correspondence value and a placeholder an equality
  retired stand where a KB that never declared the function holds the application.
- **A write takes the constant of a map already stated, and mints one otherwise.**
  `(likes Ann (FruitFn JanA))` stays under its mint when it and `FruitFn`'s mark both
  precede `(natFormula nat/Kk (FruitFn JanA))`, and a read of either spelling misses it.
- **A write takes the target of a `rewriteOf` already believed.** `(likes Tom (MotherFn
  Muffet))` written after `(rewriteOf Mary (MotherFn Muffet))` is stored as `(likes Tom
  Mary)`, and keeps that spelling once the `rewriteOf` is retracted.
- **A nested application is stored with its inner application reified at the write.**
  `(svpRel SvA (SvGn (SvFn SvX)))` is stored under the constant of `(SvGn nat/SvWf)` when
  `(natFormula nat/SvWf (SvFn SvX))` precedes the use or a mark, and keeps it when
  `SvFn`'s mark is retracted.
- **A reifiable mark arriving or leaving respells the stored rows.** The respell expands
  each `nat/` constant to its expression and reifies it again under the marks and maps
  believed then. `(svrRel SvC nat/SvWq)`, written by name, becomes `(svrRel SvC (SvFn
  SvA))` when `SvFn`'s mark is retracted.
- **A fact written while readers disagree on a mark stores one row per spelling, each
  resolved at the write.** A respell row `(svqRel SvB nat/SvWq)` stored for `(svqRel SvB
  (SvFn SvA))` stays after `(natFormula nat/SvWq (SvFn SvA))` is retracted.
- **A firing's conclusion is reified at the firing.** `(implies (svpRel ?x ?y) (svqRel ?x
  (SvFn ?y)))` on `(svpRel SvA SvX)` concludes `(svqRel SvA K)` for a mint `K` when it
  fires before `(natFormula nat/SvWq (SvFn SvX))` arrives. No merge joins `K` and
  the map's constant afterwards.
- **A write takes a map stated in a context the write's context does not see.** `(likes
  Ann (FruitFn JanA))` written in `CxUse` is stored as `(likes Ann nat/Kk)` when
  `(natFormula nat/Kk (FruitFn JanA))` is stated in `CxSib`, a sibling of `CxUse`. The
  respell and the orphan sweep read only the maps stated in `CxUniverse`.
- **Two writes of one fact in two spellings store one row.** `(svpRel SvA (SvFn SvX))`
  and `(svpRel SvA K)`, with `K` the constant minted for `(SvFn SvX)` written by name,
  return one handle. Retracting either write removes the row a KB holding only the other
  write keeps.
- **A retracted use leaves the rows a collision merge stored for its constant.** With
  `(likes Ann (FruitFn JanA))`, `(likes Bob (FruitFn JanB))` and `(equals JanA JanB)` in
  `CxP`, and the constant of `(FruitFn JanB)` the survivor, retracting Bob's use leaves
  that constant's map, Ann's twin under it and the copy of Ann's use in a context that
  excepts the equality. `nat/orphan?` counts the collision merge as a use of the
  constant.

The **measure-evaluating quantity prover** — measure comparison over a `dimensionOf` /
`conversionFactor` table — reads the structural measures an unreified application keeps. It lives
in [quantity.md](quantity.md).
