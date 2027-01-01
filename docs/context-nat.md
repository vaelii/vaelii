# Reified-NAT contexts and structural genlCx

- **Covers:** how a ground application in a sentex's context slot reifies to a
  **context** — a `cx/` constant a sentex can be stored in and a `genlCx` node — the
  argument declarations that type it, when a read names that context through the
  application, how a declared argument ordering makes one such context a computed **spec**
  of another with nobody asserting the edge, and when the orphan sweep collects one.
- **Not here:** object-denoting NATs, which reify to a `nat/` constant that is a *term* and
  never a context → [nat.md](nat.md); the `genlCx` closure the produced edges feed →
  [contexts.md](contexts.md); the lexical conventions the roles rest on →
  [naming.md](naming.md).
- **Assumes:** sentex, context, `genlCx`, reification, the `natFormula` map →
  [glossary.md](glossary.md), [nat.md](nat.md), [contexts.md](contexts.md).

A context is normally a `Cx`-prefixed name — `CxWell`, `CxUniverse`. A **reified-NAT
context** is denoted instead by a function application: `(CxTimeFn CxMonad (DatetimeFn
"2000"))` is "the year 2000, along the `CxMonad` dimension". The value of it is that the
context hierarchy can then be **computed**: `(CxTimeFn CxMonad (DatetimeFn "2000-01"))` is a
*spec* (sub-)context of the year — January 2000 is inside 2000 — so a fact asserted in the
year is visible from the month, and **nobody asserts that `genlCx` edge**. This is the
shape Cyc gives a context keyed by a term (its `MtTimeWithGranularityDimFn` and kin).

An object NAT is the other case: a `nat/` constant is a term, refused as a context by the
naming and `genlCx` well-formedness checks ([nat.md](nat.md)). A context NAT carries a
distinct namespace so that refusal stays exact.

## The representation: reify the outer function, keep the argument structural

**Position picks the namespace.** A ground application in a sentex's **context slot**
reifies — like any NAT, *before* the index sees it — to an opaque **`cx/`**-namespaced
constant, whatever is declared about its head:

```clojure
(assert kb '(holiday NewYear) '(CxTimeFn CxMonad (DatetimeFn "2000")))
;; stored: the sentex's context slot is a bare symbol  cx/a…
;; map:    (natFormula cx/a… (CxTimeFn CxMonad (DatetimeFn "2000")))
```

The write reads no declaration (`nat/context-application?`), so the stored set is a
function of the offered set: a fact stored before, after or without any declaration about
`CxTimeFn` lands in the same `cx/` context. A non-ground slot `(CxTimeFn CxMonad ?x)` is
refused for `:shape`, since the sentence alone shows it names no context, and so is a
query context.

**A read names the context through the application only while CxUniverse believes
`(result CxTimeFn context)`** (`nat/context-function-believed?`): the declaration that
`CxTimeFn`'s applications are contexts. `context` is the `core.txt` type, and `result` is the
ordinary result declaration ([argtypes.md](argtypes.md)), so one declaration says what the
function denotes in both positions. Otherwise the read refuses the slot for `:shape`, and
the message names the missing `(result CxTimeFn context)`. A fact stored while CxUniverse
does not believe the declaration is inert: the fact sits in its `cx/` context, a read
naming that constant answers it, and a read naming the application refuses until
CxUniverse believes the declaration.

The check reads the declaration in CxUniverse, the context every reader reads the slot's
`natFormula` map in ([nat.md](nat.md#what-reification-does-not-cover)). A declaration
stated in CxUniverse admits the slot. A declaration stated in any other context admits
no read, since CxUniverse sees no other context
([contexts.md](contexts.md#cxuniverse-is-the-implicit-root)), and an `except` or a denial
at CxUniverse hides the declaration (`res/supporter-visible?`). An `except` in a
sub-context leaves the declaration believed at CxUniverse, and the slot reads. The check
does not read the context the slot names.

Only the **outer** function reifies. Its arguments are left alone by the mint, so an
`unreifiable_function` argument — `(DatetimeFn "2000")` — stays **structural inside the
stored expression**, exactly as `(QuantityFn 5 Meter)` does in an object NAT
([nat.md](nat.md), reifiable vs unreifiable). That is what lets the producer below read the
time term's shape to decide containment: reifying it away would collapse `"2000"` into an
opaque atom and lose the very structure the ordering needs.

**The application's arguments are type-checked before it reifies.** `assert`, `assert-inert`
and `check` read the context function's `arg` declarations, and the `genlArg`, `quotedArg`,
`interArg` and covering forms beside them, at each argument position
(`checks/context-application-problem`). The declarations and the argument memberships are
read through the `genlCx` ancestors of the context the application reifies into: the
context itself once written, each context a believed `(contextArgGenlCx F pos)` places it
under, and CxUniverse. A declaration stated in a monad the slice is a subcontext of
therefore binds the slice's arguments, as a sentence's declarations bind it in the context
it is asserted in. The check runs over the spelling the slot reifies in
(`nat/context-form`). `(arg CxTimeFn 2 time)` therefore
refuses `(CxTimeFn CxStory CxStory)` and `(CxTimeFn CxStory 2000)` with `:arg-type`, while
`(CxTimeFn CxStory (YearFn 2000))` stores.

The check runs under the **constraint reading** whatever `VAELII_ASSERTIVE_ARG_TYPES`
says: a context application is not stored as a sentence, so no membership is derived from
an argument and no settle weighs one. A symbol argument is convicted by a believed type the
taxonomy separates from the declared one, and a value by its kind
([argtypes.md](argtypes.md#relation-wide-declarations-and-the-runtime-boundary)).

**A read naming an ill-typed application is refused too.** The declarations are re-read on
every read (`read-context`), so a fact stored in `(CxTimeFn CxStory CxStory)` before the
declaration arrived answers by its `cx/` constant and is refused `:arg-type` by the
application's name. Retracting the declaration gives the application's reading back. The
answer is the same whichever order the fact and the declaration arrive in; the stored set
is not, since `assert` refuses a write the declarations convict ([nmtms.md](nmtms.md),
"Order independence").

Reifying the outer function is what keeps **"a context slot is a bare symbol"** true
everywhere — the trie index, `sentexes-in-context`, `matches-visible`, the `genlCx` graph
nodes all key on a symbol, and none of them changes. The alternative, a compound in the
context slot, would touch every one of those; the reified constant is one token by the time
they see it.

### The `cx/` namespace carries the context role

Role-reading is **spelling-only** and never consults belief ([naming.md](naming.md)), so a
reified context cannot be marked a context by a `(context K)` fact a `context?` would have
to look up, and the mint writes none: a `(result F context)` is not materialized on a `cx/`
constant. It is marked by its **namespace**: `naming/context?` is true for a `cx/` symbol
as it is for a `Cx…` name, and false for a `nat/` object constant. `term-role` follows, and
so — because they call `context?` — do the two checks that refuse an object NAT:

- `wff/genlCx-problems` admits a `cx/` constant as a `genlCx` argument;
- `naming/problems*` admits it as a sentex's context slot.

`nat-read/reified-nat-symbol?` recognizes both namespaces (everything that asks "is this an
opaque reified constant" — display, the `K → E` lookup — wants both); `reified-context-symbol?`
and `reified-object-symbol?` are the discriminants where the kind matters (the orphan
sweep below).

### One constant per expression per namespace

The `natFormula` map is 1:1 **within** a namespace. One expression written in a context
slot and in argument position maps twice: to a `cx/` constant `K′` from the slot, and to a
`nat/` constant `K` from the argument when its head is a `reifiable_function`
([nat.md](nat.md)). Every read from expression to constant takes the namespace it wants
(`nat-read/in-namespace?`, which splits the map by `naming/context?`): `dedup-constant`,
`rewrite-target`, the collision grouping behind `collision-merges`, and the
applications a late `result` or correspondence declaration reaches. So the two constants
are no collision, and neither read resolves to the other's constant. A function that is no
`reifiable_function` leaves its argument-position application structural, as an
`unreifiable_function` does. A `rewriteOf` target resolves a context slot only when it is a
context by spelling, and a correspondence value never does: the value of a corresponding
predicate names an object.

**An argument-position application of a function declared `(result F context)` is a
context by content.** Its `nat/` constant `K` is minted with the result types every object
constant gets, so `(context K)` is stored and believed, and nothing refuses or contradicts
it: no stored disjointness separates `context` from what a `nat/` constant is, and a clash
read off the spelling is not placed. The constant is a term in a sentence, so the naming
check refuses it in a context slot and `wff/genlCx-problems` refuses it as a `genlCx`
argument. Nothing equates `K` with `K′`.

### Write and read are symmetric

The context slot is *not* on the sentence-reify walk — it is a separate argument to
`assert` — so `maybe-reify-context` reifies it explicitly: on the write path (`assert`,
minting) and on every read entry point (`ist-goal` and `contradictions`, dedup-only, never
minting, behind the declaration check above). A query scoped to `(CxTimeFn …)` therefore resolves to the same
`cx/` constant the write minted and meets the facts stored there. A read mints no context
for a never-seen application either. When the producer would order the application below
contexts that exist (`context-nat/unminted-supers`), the read runs over a read copy of the
KB whose taxonomy holds those computed `genlCx` edges from the content-named constant
(`kb/with-context-edges`), so a slice nobody wrote into sees what its supers see. The read
copy is held among the resident values under the change clock (`context-nat/unwritten-read`),
so the reads between two writes build one. The first read after a write reads the contexts
the slice could be ordered below at one declared position, the one where fewer context
NATs hold the terms it reads (`context-nat/above-candidates`). At a position no comparator
answers, it reads the contexts holding a term the position's sub-relations relate the
slice's term to. At a position a comparator answers, it reads the contexts holding a
calendar term containing the slice's time in each spelling (`datetime/containing-terms`), a
`DatetimeRangeFn` range, an `IntervalBeforeFn` or `IntervalAfterFn` time, a thing whose
start or end a link fact names
([time.md](time.md#the-order-over-time-points-vaeliiimplpoint-order)), or the other end of
a stored fact. It
reads each term at the position off the `:nat-argument` family
([indexing.md](indexing.md#the-natformula-arguments)), and each of the other two kinds off
the term index on its functor. `lein perf`'s
`context-nat-read-unwritten-slice-after-write` and
`context-nat-read-unwritten-slice-beside-monads` measure the read. Otherwise the application
resolves to the `no-match` sentinel, and the read is scoped to nothing and answers empty.
`assert-inert`, which never mints, resolves the slot the same way and refuses one with no
stored constant (`:unminted-nat`). `check` reads the slot as the `cx/` constant `assert`
stores in, the stored one or the one the expression's content names, and mints none
(`nat/context-for-check`), so `check` reports what `assert` refuses for a compound slot as
for a symbol.

A slot write takes its constant as an argument's write does, from a stated `natFormula`
row of the slot as written alone ([nat.md](nat.md#a-nat-resolves-under-the-readers-merges)).
A fact written through a merged slot therefore answers in the slice it was written
through once the merge is retracted, in every arrival order
(`context_nat_test/a-fact-written-through-a-merged-slot-answers-at-its-own-slice-once-the-equality-goes`).

### A slice of a slice folds by declaration

All three reify entry points read the slot in its `nat/context-form` spelling. Every
argument takes the store's canonical form (`sx/canonical-subterm` under `res/store-marks`),
so a commutative or meet application in the slot is sorted and absorbed as it is in a
sentence. Then each believed `(contextArgFold F p G)` folds an application of `F` whose
argument `p` is an application of `F`: the result keeps the inner application's argument
`p`, and each other argument becomes the `G` application of the inner and the outer
argument there. An inner `cx/` constant is read through its stated `natFormula` row,
never a merge's twin of it, so a slice of a slice whose meet a rewrite absorbs folds to
one spelling in either order (`nat/inner-application`). The fold
repeats until no declared position holds an application of `F`. `time.txt` states
`(contextArgFold CxTimeFn 1 TimeIntersectionFn)`, so `(CxTimeFn (CxTimeFn CxStory A) B)`,
`(CxTimeFn S B)` with `S` the `cx/` constant of `(CxTimeFn CxStory A)`, and `(CxTimeFn
CxStory (TimeIntersectionFn A B))` reify to one `cx/` constant. The spelling is decided
when the slot reifies: a `contextArgFold`, `contextArgCalendarSpelling` or term mark
declared after a slot was minted leaves that constant as it was minted.

### Two spellings of one calendar time name one context

A believed `(contextArgCalendarSpelling F p)` respells each calendar time in no zone at
argument `p` before the slot takes its canonical form (`datetime/calendar-spelling`). The
spelling is read off the time's extent, so it is a function of the expression alone:

| the time | its spelling |
|---|---|
| a whole year, month or day | `YearFn`, `MonthFn`, `DayFn` |
| a whole hour, minute, second or sub-second unit | `DatetimeFn`, every field zero-padded |
| an `InstantFn` moment, `(StartFn T)` or `(EndFn T)` of a term `T` with an extent, on a whole second | `InstantFn` |
| the same between two seconds | `(StartFn U)` of the coarsest unit `U` starting there |
| any other range | `DatetimeRangeFn` from the coarsest unit starting where it starts to the coarsest unit ending where it ends |

`time.txt` states `(contextArgCalendarSpelling CxTimeFn 2)`, so `(CxTimeFn CxStory
(DatetimeFn "2000-01"))`, `(CxTimeFn CxStory (MonthFn 2000 1))` and `(CxTimeFn CxStory
(DatetimeRangeFn "2000-01-01" "2000-01-31"))` reify to one `cx/` constant in every
arrival order, and its `natFormula` expression and `cxTimeOf` hold `(MonthFn 2000 1)`.
A meet in the slot sorts its arguments after they are respelled.

## The structural genlCx producer

`(contextArgSubrelation F pos R)` declares the ordering: two `F`-contexts identical except
at argument `pos` are ordered by the sub-relation `R` on that argument — the one whose
argument is `R`-**below** the other's is the spec, and `genlCx` the more general.

```clojure
(assert kb '(result CxTimeFn context) 'CxUniverse)
(assert kb '(unreifiable_function DatetimeFn) 'CxUniverse)
(assert kb '(contextArgSubrelation CxTimeFn 2 subintervalOf) 'CxUniverse)  ; arg 2 = the datetime
```

The upper layer's `time.txt` states all three, so a KB that loads it reads `CxTimeFn`
contexts with no declaration of its own ([time.md](time.md#a-context-at-a-time-cxtimefn-and-the-monad)).
It also states `(contextArgSubrelation CxTimeFn 1 genlMonad)`, so two applications that
differ only in the first argument are ordered by `genlMonad` between the two contexts
there. Two contexts that differ at several declared positions are ordered by the
**product**: the one whose every differing argument is below the other's is the spec, and
no third context differing from each at one position takes part. `(CxTimeFn CxA (MonthFn
2000 1))` is a spec of `(CxTimeFn CxB (YearFn 2000))` when `CxA` is `genlMonad`-below
`CxB`, whether or not `(CxTimeFn CxA (YearFn 2000))` exists. Two contexts that differ at a
position no declaration names are not ordered.
A function of the user's own takes the same declarations, stated by the user.

`(contextArgGenlCx F pos)` orders an `F`-context against its own argument instead of
against another `F`-context: every `F`-context is a spec of the context at argument `pos`.
`time.txt` states `(contextArgGenlCx CxTimeFn 1)`, so `(CxTimeFn CxStory (YearFn 2000))`
is a subcontext of `CxStory` and sees what the story states. The producer builds that edge
when a context is minted and when a declaration arrives, justified by the context's
`natFormula` map and the declaration, and a read of an unwritten application sees the
argument's context too. A symbol a believed hand-written `(natFormula K (F …))` in
CxUniverse names takes the same edge, which its `natFormula` justifies, so every context
`provers/slice-parts` answers `[CxStory T]` for is below `CxStory` in the `genlCx` closure.
Such a `K` takes no `contextArgSubrelation` pair, which orders `cx/` constants only. An
argument that is not a symbol, and `CxUniverse`, which every context sees already, get no
edge. The producer reads each map and declaration as its own context's placed defeats
leave it (`exc/unwithdrawn-own?`), so a placed defeat of either builds no edge. A defeat arriving after
the edge takes its map or declaration from belief with no relabel, and the producer drops
the edge's justification over it (`drop-departed!`). The defeat retracted, the producer
reads the map or the declaration as an arrival and builds the edge again
(`context_nat_test/a-denied-map-or-declaration-orders-no-context-until-the-denial-goes`).

**Two times whose own bounds order them store no edge.** `(CxTimeFn CxMonad (MonthFn 2000
1))` lies in `(CxTimeFn CxMonad (YearFn 2000))` by the two terms alone, and the taxonomy
answers that from its index of literal times
([taxonomy.md](taxonomy.md#the-index-of-literal-times)), so storage grows with the number of
slices and not with the pairs of them. The producer stores no edge for a pair the index
orders when one declaration is the pair's one reason (`indexed-pair?`), and decides nearly
every pair of literal times from their bounds with no route built (`pair-settler`). A second reason, such
as a stated `(subtimeOf (MonthFn 2000 1) (YearFn 2000))` beside a `subtimeOf` declaration,
stores the edge with each reason's justification, so a conclusion over the pair outlives
either one. So does a sentence that names the edge: `(except (genlCx K1 K2))` needs a handle,
so `assert` stores the computed edge first (`store-indexed-edge!`), and stating `(genlCx K1
K2)` adds the computed justification beside the premise. An edge stored that way carries its
computed reason, so it stays when the `except` or the premise goes and leaves with the
declaration or either `natFormula` map. What rested on the containment is rewritten to
rest on the edge (`chain/rest-on-stored-edge!`), so an `except` of the edge hides it.

`vaelii.impl.context-nat` reads the declarations and the context NATs of `F` from the
store, groups the contexts that agree on every undeclared argument, and for each ordered
other pair whose differing arguments each stand in a declared `R` **materializes** the `genlCx`
edge. Its justification names the two `natFormula` maps, the declaration at each differing
position and the evidence there, one justification per choice of declaration.
The edge is a **justified** derived sentex, made the way `special/deduce-lift` makes a
decontextualized copy — `find-or-create-sentex`, `special/derived-sentex-added` (which
reaches the `genlCx` closure and posts the re-check triggers), then a JTMS justification
under the `contextArgSubrelation` informant. It is **never a premise anyone asserted**.

Justified is the whole point: the edge belief-follows for free. Retract a context (its
`natFormula` map), the declaration, or — for the stored-fact oracle below — the `R`-fact,
and the ordinary JTMS relabel withdraws the edge and `sees?` flips. Nothing hunts it down,
and the taxonomy's depth/SCC potential and witness support are the derivation path's, not a
second mechanism ([contexts.md](contexts.md), the consumers).

**A computed edge widens what a merge can see, exactly as a stated one does.** A `genlCx`
edge is not only a visibility fact: it decides which sentexes an equality restates and
which pairs a `functional` / `functionalInArg` / `anti_symmetric` mark can reconcile
([equality.md](equality.md), the third and fourth arrival orders). Those three
reconcilers were written out at the assert entry point and at the rule-conclusion entry point and at no
third one, so a calendar edge posted the re-check triggers and ran no merge at all —
whether two fillers of one functional slot merged came down to whether the year's fact was
written before January existed (vaelii#56). The producer settles once it has built an
edge, and the settle's drain runs the sweeps for it as for an asserted or a concluded edge
([contexts.md](contexts.md#one-context-move)). The drain seeds chaining from the edge as
the write that minted the context asks (`nat-read/*mint-chains?*`), though the `natFormula`
map itself does not chain. A forward rule whose antecedents sit in two contexts therefore
concludes at a context minted below both after they arrive
(`context_nat_test/a-forward-rule-concludes-at-a-context-minted-after-its-antecedents`).
The producer is idempotent, and a
declaration or a revival re-runs it over every pair of a function's contexts; a second
route to an edge already believed moves no label and is no move.

**Every arrival order converges within eight levels of slice nesting**, the producer's
round cap below. Five things can arrive last, and each has an arm
(`reconcile-arrival`). A declaration arriving after the contexts sweeps every pair of them;
a context arriving after a declaration is swept when it is minted, over the pairs it is in,
each comparison through one of its points decided from the walk from that point
([time.md](time.md#the-order-over-time-points-vaeliiimplpoint-order), `lein perf`'s
`context-nat-mint-along-a-chain`);
a **link fact**, one the order over time points reads a link from (an instant order or
equality, a stated bound, an inclusion, an interval relation), pairs each context holding a time some
link's lower end reaches back to with each holding a time some upper end reaches forward
to, both ways (`reconcile-link`); every pair the fact can newly order through the walks
has one side in each. A side whose walk meets a calendar moment also pairs the other
side's contexts with the contexts a comparison of calendar fields can order against them
(`calendar-candidates`), since a time joined to the link through the calendar is not one
the walk reaches. For each of the other side's times, the walks from its start and end
give its calendar bounds per frame: a time inside it has its points between the earliest
moment the start reaches forward and the latest the end reaches back, and a time around
it starts at or before the latest moment the start reaches back and ends at or after the
earliest the end reaches forward. The calendar index
([indexing.md](indexing.md#the-calendar-index)) gives the context NATs' maps and the link
facts with a point in the months between the first two bounds, and in the months on the
side of the second two holding fewer. Two bounds in different frames give the months
beyond each bound in its frame, on the side holding fewer: a time inside whose start is
placed through local moments and whose end through UTC ones has a fact in both. A context
NAT's own map among them is a candidate,
and so is each context at a time a walk away from the calendar end of a stated link among
them reaches. The walks are shared with the comparisons of the pairs
(`point-order/with-memo`, `lein perf`'s `context-nat-instant-order-append` and
`context-nat-calendar-link-append`).

A time around a slice is read off the months on one side of its bounds, every month a
context NAT's map or a link fact names a point in up to the earlier bound or from the later
one, so that read grows with the months on the side it takes. A time inside a slice whose
two bounds lie in different frames is read the same way.
An `(R a b)` **evidence fact** arriving after both sweeps the pairs ordered `a` below `b` in
the functions declared to order by `R` (`functions-ordered-by`), which is the arm a
comparator dimension never needs and a stored-fact one cannot do without. A `genlCx` edge
from `a` to `b` is the evidence of the closure oracle below: it sweeps the pairs whose
argument at a `genlMonad`-ordered position is at or below `a` on one side and at or above
`b` on the other.

An arrival is an assert or a belief move. A write entry point binds
`special/*producer-moves*`, which collects the `genlCx` edges its settles' context-move
drain reads, the datums a settle pass revives, and each derived sentex by its functor.
Once the write has settled, `context-nat/reconcile-moves` reads the edges and the
believed sentences whose functor the producer reads (`declared-heads`). An
edge a rule concludes is therefore swept as an asserted one is, and so is a declaration or
an evidence fact a rule concludes or a retraction revives. The settle after a `formula`
declaration releases or holds a rule (`nat-maintenance/reconcile-formula-positions`) is read
the same way. A computed edge that leaves belief has its pair asked again both ways,
since a second route can hold it, and the edge kept a route the other way from building
([Two contexts ordered both ways](#two-contexts-ordered-both-ways)). A computed edge that enters belief
sweeps as an asserted one does: an edge from `k1` to `k2` orders a context whose argument
is `k1` below the one with `k2` there. Each level of nesting takes one more round, and the
producer reads the moves of at most eight settles per pass
(`nat-maintenance/max-producer-rounds`), and a write that also moves a `formula` position
runs a second pass. A pass that reaches the cap logs
`:vaelii.impl.nat-maintenance/producer-rounds`, and the slices nested below the last level
it ordered stay unordered. An `except` or a `defeat` a teardown removes gives its target
back with no relabel, so its target is read as an arrival.

A fact stored into a context that already exists creates no pair and sweeps nothing
(`lein perf`'s `context-nat-existing-context`), and a retraction that moves no context and
revives nothing reads no context NAT (`context-nat-retract-beside-slices`). A mint and an
edge read the contexts they can order off the `:nat-argument` family at the declared
positions. A mint reads, at the least
declared position no comparator orders, the contexts holding a term the closure or a stored
fact relates to its own (`context-nat-mint-beside-monads`), and then costs one oracle call
per differing position for each of them that agrees with it at every undeclared position;
a function whose every declared position a comparator orders has all of its contexts read.
An edge reads the contexts holding a term at or below its sub, and only when there are
some, those at or above its super (`context-nat-edge-beside-slices`). The maintenance hook sits beside the correspondence
reconcile at the tail of `assert` and behind the same presence check, `nat/any-reified-constants?`:
the in-memory `reifiable_function` marks, then one O(1) `natFormula` functor count, since a
context slot mints with no declaration. A KB that has minted nothing pays that count and
neither the hook nor the `any-context-declarations?` index read.

### Two contexts ordered both ways

`genlCx` is a partial order, so the producer builds no edge from `Ka` to `Kb` when the
stored edges already reach `Ka` from `Kb` (`tax/genlCx-stored?-global`), when the two are
one class (`kb/context-home`), or when CxUniverse stores `(contextsOrderedBothWays Ka Kb)`.
A `genlCx` edge that leaves releases each pair a path through it kept from building
(`release-suppressed`). There it reads the routes from `Kb` to `Ka` (`reconcile-pair`):

- Each route whose handles other than a declaration's are `:monotonic`, paired with each
  such route back, justifies `(equals Ka Kb)` in CxUniverse under the
  `contextArgSubrelation` informant, with both `natFormula` maps (`materialize-equality`,
  through `special/derive-merge`). The producer first drops its own edges between the two
  and its own `contextsOrderedBothWays`, and the equality joins their extents as a stated
  one does ([equality.md](equality.md#two-names-of-one-context)). The restatements the
  merge stores are re-chained before the producer's settle (`special/take-producer-seeds!`).
- With no such pair, a merge would rest on `:default` evidence, which
  [reference.md](reference.md#invariants-the-reference-states) invariant 8 refuses. Each
  route paired with each route back justifies `(contextsOrderedBothWays Ka Kb)` in
  CxUniverse, and the producer drops its edges between the two. The index of literal times
  gives no step between them either. Neither slice sees the other, in either arrival order.
- With no route back, the edge is built, unless the closure orders the pair the other way
  through a third context, which derives nothing.

The stored `contextsOrderedBothWays` carries the pair's state through the JTMS.
Retracting a handle of one of its justifications removes it or takes it OUT. A placed
defeat of one leaves it IN and withdrawn (`exc/unwithdrawn-own?`), and the producer then
builds the edges over the routes whose every handle is unwithdrawn. A teardown that removes
the sentence orders the pair again both ways (`reorder-pair`, from `reconcile-revivals`).
So does a settle that takes the sentence OUT or brings it back (`:departed` and `:arrived`,
read by `reconcile-moves`), and a defeat of a handle it rests on directly, which the
settle notes as `:departed`. The edge the remaining direction holds is built, and a supporter
restated or a defeat retracted brings the pair back to neither. A teardown that removes an
equality between two context NATs of one function, and a computed edge leaving belief
(`reconcile-edge-move`), order the pair again both ways too. A pair the closure orders the
other way or that a `contextsOrderedBothWays` names reads `pair-routes` once more for the
reverse direction. For each handle a settle took OUT or a defeat took from belief,
`reconcile-moves` reads its justifications and its dependents' in memory. It fetches the
record of the handle when the producer concluded it, and of each producer conclusion
justified on it directly, to find a `contextsOrderedBothWays`. The merge costs one
restatement per sentex stored in the retired context. `context_nat_test`'s
`two-contexts-ordered-both-ways-are-one-class-at-monotonic-and-keep-the-edge-a-route-holds`
checks both strengths, both arrival orders and the retraction of either direction, and
`a-default-pair-ordered-both-ways-sees-neither-way-until-one-route-goes` checks the
retraction and the defeat of an evidence fact, a declaration and a point-order link.

### The bounded R oracle — no proof inside the relabel loop

The producer feeds the `genlCx` closure, which a relabel loop reads, so it may **not** start
a prover search to decide `R` ([naf.md](naf.md)). `R` is resolved only by a **bounded**
oracle:

- a registered **pure structural comparator**, keyed on the sub-relation — the datetime
  ones answer `subintervalOf` between two calendar terms or ranges, and `subtimeOf` from an
  `InstantFn` moment into an interval, by reading their shape. A comparator that answers is
  the position's only route;
- for `subintervalOf` and `subtimeOf`, the **order over time points**
  ([time.md](time.md#the-order-over-time-points-vaeliiimplpoint-order)), between two times
  not both calendar ones. Each time is read as its start and end points, and a symbol also
  as a named moment, `[t t]`; an `InstantFn` moment is `[t t]` alone. `subintervalOf` holds
  when the upper time's start lies at or before the lower's and the lower's end at or
  before the upper's. `subtimeOf` holds of a moment at or after the upper time's start and
  before its end, since an interval is half-open, and only while the upper time is believed
  to have no gap. A time has none when it is a calendar term, or a member of
  `time_interval`, `uninterrupted_time`, `time_point` or a type below one, stated or
  through its function's `(result F t)` declaration (`unbroken-routes`). The membership,
  the declaration and the `genl` edges reaching the type are read as CxUniverse believes
  them, since the edge they support is stored there, and they support the route beside
  the paths. A membership stated in another context, the monad included, orders nothing
  (`temporal_capability_test/a-time-is-read-unbroken-only-by-a-typing-cxuniverse-believes`). A moment lies inside a time with gaps through a stated piece: each believed
  `(subtimeOf p b)` gives a route placing the moment below `p`, ending in that fact's
  handle. Each comparison is a `point-order/path`.
  The facts on the paths are the route's supporters, so retracting one withdraws the
  route. A stated `startOf` or `endOf` is a link equating the point with the moment, and
  the generated `start < end` of every thing leaves a time holding its own start whatever
  its end;
- else the **`genlCx` closure**, for `genlMonad`. A monad's time is `Forever`, so a monad
  that sees another is `genlMonad`-below it. `genlMonad` is `not_assertible`, so the closure
  is its one route. The oracle reads one path from the first
  argument up to the other, as the first argument sees it (`tax/reach-support`, which
  expands neighbours in name order), and the supporters of its edges justify the computed
  edge. The implicit edge to CxUniverse has no supporter, so the oracle orders no slice
  below a slice along CxUniverse through it, although `GenlMonadProver` answers `(genlMonad
  A CxUniverse)` true, and a read of a slice leaves CxUniverse out of the terms it looks
  up (`tax/context-routed-global`); and
- each **believed stored `(R a b)` fact**.

Each route that holds gives the edge its own justification (`r-evidence`), so the arrival
order of two routes decides none of them, and retracting one leaves the edge
believed under its handle. A comparator answer is a pure function of the two expressions,
already carried by the `natFormula` antecedents, so it contributes no extra supporter; a
stored fact contributes its own handle, so defeating it withdraws its route.

A backward rule answers a query and not the oracle. `time.txt`'s rules put
`(TimeIntersectionFn A B)` inside `A` and inside `B` by `subintervalOf` for a query; the
slice at the intersection is a spec of the slice at `A` through the order over time
points, which links a meet's points inside its arguments' under the `meetFunctionOf`
declaration ([time.md](time.md#a-slice-of-a-slice)).

## The calendar dimension

`vaelii.impl.datetime` is the first shipped dimension, and it reads **two spellings of one
interval**.

`DatetimeFn` is an `unreifiable_function` taking a reduced-precision **ISO 8601** string:
`"2000"` the year, `"2000-01"` its January, `"2000-01-15"` a day, down through hour,
minute, second and a fractional second of one to nine digits, `"2000-01-15T13:00:00.123"`
one millisecond. `YearFn` / `MonthFn` / `DayFn` are the **calendar constructors** over the
same three coarsest fields, written as numbers rather than as a string — `(YearFn 2000)`,
`(MonthFn 2000 1)`, `(DayFn 2000 1 15)`. Each takes one field per argument, coarsest
first, so **its arity is its precision** and there is no string to parse or to mis-parse;
each is unreifiable for the reason `DatetimeFn` is, since the fields are exactly what the
ordering reads and a minted constant would hide them.

Containment is **field nesting** — a more-precise interval is inside a less-precise one it
shares every field with, whichever spelling each was written in:

```
(MonthFn 2000 1)  ⊆ (YearFn 2000)     ; January is inside the year
(DayFn 2000 1 15) ⊆ (MonthFn 2000 1)  ; the day is inside January
(MonthFn 2000 2)  ⊄ (MonthFn 2000 1)  ; siblings nest neither way
"2000-01"         ⊆ (YearFn 2000)     ; the two spellings order against each other
"2001"            ⊄ "2000"            ; different year
"2000"            ⊄ "2000-01"         ; the year is the COARSER interval, so it contains the month
```

`subinterval?` reads each term to a vector of integer fields and tests prefix equality —
pure, total (it declines any term that is neither), and bounded, so the producer may call
it inside the settle loop. **One field vector for both spellings** is the whole of the
bridge between them: the comparator never learns which constructor it was handed, so
`(MonthFn 2000 1)` and `(DatetimeFn "2000-01")` name the same interval, and a KB told the
year one way and the month the other still orders the two contexts. Fields are numeric, so
`"2000-1"`, `"2000-01"` and `(MonthFn 2000 1)` are one month. Each digit of a fractional
second is one more field, so `"2000-01-15T13:00:00.123"` nests inside `".12"`, `".1"` and the
second. A fractional second takes the zero-padded spelling alone: `"2000-1-15T13:0:0.5"`
names nothing.

A `(DatetimeRangeFn FROM TO)` range and an `(InstantFn Y M D h m s)` moment are read by
extent. `datetime/extent` gives a range the half-open span from the start of `FROM`'s
interval to the end of `TO`'s, and none when that span is empty, and `subinterval?` tests
extent containment whenever either side is a range. `time.txt` also declares
`(contextArgSubrelation CxTimeFn 2 subtimeOf)`, whose comparator `instant-within?` places
a moment at or after an interval's start and before its end. It answers only for a moment,
so a pair of intervals has one comparator route. A time with a UTC offset or a
`ZonedDatetimeFn` zone is read by its UTC extent and ordered against absolute times only
([time.md](time.md#absolute-time-utc-offsets-and-named-zones)).

Three constructors and not six: a year, a month and a day are the granularities somebody
writes a holiday or a policy *for*, and each finer field is a spelling ISO already gives.
The three are declared in `resources/kb/upper/time.txt`, the upper file that owns time,
each with a `(result … time_interval)`, so a
calendar term is an interval and not an instant. That is also why it cannot stand in an
`instantBefore`, and why the moments it lies between are a separate term with a separate
constructor: see [What this does not cover](#what-this-does-not-cover).

## Orphan collection: a context is a place as well as a name

A context NAT is collected by the same sweep an object NAT is ([nat.md](nat.md), "Rename
and remove") — `remove-orphaned-nats!` on the `retract!` / `edit!` sweep, over the region the
teardown removed. The liveness question is what differs, because a `cx/` constant is
somewhere sentexes *are* as well as something sentences name. It is orphaned when all
three of these are empty:

- **its extent** — nothing is stored in its context slot but conclusions that rest on its
  own `natFormula` map, such as one a slice holds because it sees two wider ones;
- **its mentions** — no stored sentence names it as a term;
- **its edges** — no stored `genlCx` edge mentions it.

Stored, not believed, for the reason an object NAT's uses are counted that way: a defeated
fact still sits in the slot and a relabel can restore it.

**A computed edge is not one of the three.** The structural edges above are derived from
the two contexts' own `natFormula` maps, so reading one as a reference makes an ordered
pair immortal — each end held up by an edge read off the other. The discriminant is
**authorship**, as it is for an object NAT's materialized result types: the producer
deduces under the `contextArgSubrelation` informant and nothing else does, so an edge that
is no premise and whose every support carries that informant is the engine's own wiring.
An edge somebody **asserted** is a premise and holds its contexts up; one a rule concluded
carries that rule's informant and holds them up too.

The map is a context's whole bookkeeping — the mint writes no result types for one — so
the collection retracts the `natFormula` and stops there. The computed edges are derived,
so withdrawing that one premise takes them through the ordinary dependency-directed sweep,
and *their* removal is what puts the far end of each edge in the next round's candidate
set. A chain of ordered contexts collapses by the rule that collapsed the first, and an
object NAT standing inside a collected context's expression is the round after that.

An **empty** context goes even while a spec of it is live, and that is the reading and not
an edge case: a year holding nothing, named by nothing and wired only by what the producer
computed answers no reader, and stating a fact for it again re-mints it and recomputes the
edge down to its January.

### What triggers it, and what it costs

The sweep is the teardown's, so a removal is what makes a candidate. A context is
referenced **two** ways, and `nat/orphans-named-by` reads both off each removed sentex:
in its **sentence**, at any nesting, and as its own **context slot** — which is how the
last fact leaving an empty context is the removal that orphans it. Whichever of the three
sources goes last is the retraction that collects, and the end state is the same in every
order.

Each candidate costs one **`count-in-context`**, an O(1) secondary-root read on every
backend ([indexing.md](indexing.md)), and — only when that is zero or every sentex there is a
derived one — one inverted-term-index read over the constant's own footprint. The read of the
extent ends at the first stated fact. The sweep sits behind
`nat/any-reified-constants?`, so a KB that has minted no constant pays one `natFormula`
functor count per teardown and nothing else.

Nothing here can reach a context that is not a `cx/` constant. The three **query contexts**
([contexts.md](contexts.md)) are `Cx…` names for a way of reading, refused at every write
entry point and never minted, so no `natFormula` maps one and the candidate set cannot hold one —
a query holding one holds a symbol the sweep cannot name. An **agent or channel** context
([koinii.md](koinii.md)) is a `Cx…` name computed from an id, in the same position. In a
**fork** the sweep runs through the ordinary `retract!`, which tombstones an inherited
record rather than deleting it, so a context the fork empties is collected in the fork's
own contents and stands in the base ([overlay.md](overlay.md), base immutability).

### Re-minting after a sweep

Re-minting a swept expression gives back the constant the sweep collected. The mint's
dedup probe finds no `natFormula` map, so the mint writes one, and `constant-for` names the
constant by the content of the expression ([nat.md](nat.md#write-path)), so the `cx/`
symbol is the one it had before. The KB that results is indistinguishable from one the
sweep never touched: one constant per expression, the same computed edges, and the same
answers through the compound context at every read entry point.

The re-minted sentexes take new **handles**, allocated in assertion order, and belief never
tie-breaks on one. A caller holding the `cx/` symbol across a sweep holds a name for
nothing until the expression is used again.

## What this does not cover

- **One dimension ships.** The calendar — `DatetimeFn` / `YearFn` / `MonthFn` / `DayFn` /
  `DatetimeRangeFn` under `subintervalOf`, and `InstantFn` under `subtimeOf` — is the
  worked example; other dimensions are added by declaring a
  `(result F context)`, a `contextArgSubrelation`, and either registering a comparator or
  asserting the `R` facts.
- **A calendar term's endpoints are somebody else's job.** `(YearFn 2000)` is a
  `time_interval`, so it takes the interval relations and not `instantBefore`, which is a
  claim about moments. The moments it lies between are computed — half-open, so 2000 ends
  where 2001 begins — by the calendar clock, which answers `startOf` / `endOf` with an
  `(InstantFn Y M D h m s)` term and stores nothing ([time.md](time.md), "The calendar
  clock"). Nothing here reads the clock's answers, and the oracle compares calendar
  moments by their fields: the two mechanisms share the field reader in
  `vaelii.impl.datetime` and nothing else, and they agree exactly — `b`'s fields being a
  prefix of `a`'s is the same claim as `a`'s bounds lying inside `b`'s, so the `genlCx`
  edge this page produces and the `subintervalOf` the clock answers hold of the same pairs.
- **A named time keeps its name.** Two named times with one extent, or a named time and a
  calendar term with the same stated bounds, are two contexts: the respelling reads the
  expression and never a stored fact, so a canonical form does not move with belief. Where
  both orders rest on `:monotonic` evidence the two are one class
  ([Two contexts ordered both ways](#two-contexts-ordered-both-ways)). Where one rests on a
  `:default` fact, neither slice sees the other. A cycle the closure closes through a
  third context, with no route between the pair's own two contexts, derives no equality
  either. A stated equality between two names of one time merges their slices, through the
  collision repair
  ([nat.md](nat.md#rename-and-remove--keeping-the-11-invariant)) and the context merge
  ([equality.md](equality.md#two-names-of-one-context)). A time with a UTC offset or a zone,
  and a `TimeIntersectionFn` application no argument of which absorbs the other, keep the
  spelling they are written in.
- **The closure oracle reads one path, and so does the order over time points.** A second
  `genlCx` path between the same monads, or a second chain between two points, adds no
  route to a slice edge, so retracting the path the oracle read re-derives the edge under a
  new handle. Belief is the same in either arrival order within the round cap.

## Where it lives

- `vaelii.impl.nat` — `context-namespace`, the `cx/` mint path (`mint-nat!` takes the
  namespace and skips result-types for a context), `maybe-reify-context`,
  `context-application?` (what the context-slot shape check admits — a *ground*
  application, so the check does not depend on the naming policy or on a declaration),
  `context-function-believed?` and `readable-context-application?` (what a read admits),
  `context-for-check` (the context `check` reads a slot as, minting nothing),
  `in-namespace?` (the per-namespace split of the map), the `reified-context-symbol?` /
  `reified-object-symbol?` discriminants, and the orphan question's context arm —
  `orphan?`'s extent check, `computed-genlCx-edge?` (the authorship test), and
  `orphans-named-by`'s reading of a removed sentex's context slot.
- `vaelii.impl.naming` — `context?` (the `cx/` namespace).
- `vaelii.core` — the context-arg reify in `assert` and the read entry points (`ist-goal`,
  whose `read-context` reads an unwritten slice over a read copy), and the context-slot shape checks (`context-shape-problem` on a write,
  `read-context-shape-problem` on a read).
- `vaelii.impl.nat-maintenance` — the producer's call site on the assert path
  (`reconcile-assert`), its re-run over a teardown's belief moves on `retract!` / `edit!`
  (`reconcile-revivals!`) and at a deferred batch's close (`reconcile-moves!`), the merges
  a computed or revived edge licenses, and
  `collect-orphans!`, which collects both kinds of constant in one sweep.
- `vaelii.impl.wff` — the `contextArgSubrelation` well-formedness check.
- `vaelii.impl.context-nat` — the producer, the comparator registry, the point-order
  route (`bounds-routes`), `reconcile-arrival` and `reconcile-moves`,
  `functions-ordered-by`, the evidence-arrived-last arm of the stored-fact oracle, and
  `unwritten-read`, the held read copy over the contexts an unwritten slice reads up from.
- `vaelii.impl.kb` — `with-context-edges`, the read copy whose detached taxonomy holds an
  unwritten slice's edges.
- `vaelii.impl.special` — `*producer-moves*`, the belief moves a write records for the
  producer.
- `vaelii.impl.datetime` — the calendar containment comparators, over the ISO strings, the
  three calendar constructors and ranges (`extent`) alike, the moment comparator
  `instant-within?`, and beside them the half-open `bounds` the calendar
  clock reads a term's two moments out of ([time.md](time.md)).
- `resources/kb/upper/core.txt` — `contextArgSubrelation`, and `result`'s comment on
  `(result F context)`, documented in the KB's own representation.
- `resources/kb/upper/time.txt` — `YearFn` / `MonthFn` / `DayFn`, each with its `result`.
