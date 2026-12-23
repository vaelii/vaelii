# Temporal reasoning — intervals, instants, and metric time

- **Covers:** Allen's thirteen interval relations and the three-relation point
  algebra, the two qualitative temporal algebras, their composition tables, the three
  calendar constructors that *name* an interval for them to relate, the clock that reads a
  calendar term's two bounding **instants** out of its fields, the UTC offsets and named
  zones that make a term absolute, and the shipped event calculus that says what holds
  when.
- **Not here:** the generic path-consistency engine both algebras run on →
  [qcn.md](qcn.md); how long an interval lasts, and how long two overlap →
  [duration.md](duration.md); the numeric gap between two instants →
  [stp.md](stp.md); how a calendar term keys a **context** rather than filling an argument
  → [context-nat.md](context-nat.md).
- **Assumes:** base relation, relation algebra, constraint network, fluent, inertia →
  [glossary.md](glossary.md); negation as failure, which inertia is stated with →
  [naf.md](naf.md).

The namespaces, most qualitative first:

| Namespace | Unit | Says | Doc |
|-----------|------|------|-----|
| `vaelii.impl.interval` | intervals | how two stretches of time are ordered and overlap | this page |
| `vaelii.impl.point` | instants | which of two moments came first | this page |
| `vaelii.impl.timepoint` | both | the six points of a temporal thing, and the order the terms fix | this page |
| `vaelii.impl.calendar` | both | where a calendar term begins and ends, and how two of them are ordered | this page |
| `vaelii.impl.fluent` | instants | a moment where two values of one fluent function hold, and a moment where one subject holds two separated types | this page |
| `vaelii.impl.stp` | instants | how *far apart* two moments are, in real units | [stp.md](stp.md) |
| `vaelii.impl.duration` | intervals | how *long* one lasts, and how long two overlap | [duration.md](duration.md) |

The interval and point algebras are relation algebras over the constraint-network engine
in [qcn.md](qcn.md), which documents the reader, the entailment reading and the prover
shape for both. `startOf` / `endOf` relate an interval to its two bounding instants, which
is where the metric layers attach and where a calendar term's fields supply the instants.

Every prover here is **opt-in**; none of the vocabulary is. `instantBefore` and
`instantAfter` are declared **transitive** in `time.txt`, so a chain of strict orderings
composes off the taxonomy with no prover registered ([taxonomy.md](taxonomy.md)), and
`CxChange`'s `clipped` rule reads that closure. The point network adds an ordering through
an `instantEqual`, the three derived relations, and an unsatisfiable network reported as a
contradiction.

## The interval algebra (`vaelii.impl.interval`)

The unit is an **interval**: a meeting, a reign, a journey. Two intervals can meet, overlap
or nest, which a point calculus cannot say. The interval relations are declared `(arg …
temporal)` and the instant relations `(arg … time_point)`. `time_point` and
`time_interval` partition `uninterrupted_time`, which sits under `time` and so under
`temporal`, so `startOf` and `endOf` relate the two units by declaration. A temporal
relation between two predicates is refused rather than stored. The algebra reads order and
containment only; the calendar constructors below name intervals for it and compute no
relation of their own.

## The thirteen base relations

Jointly exhaustive and pairwise disjoint, so exactly one holds of any two intervals.
Writing an interval as `[start end]` with `start < end`, each is a claim about how the
four endpoints compare:

| Keyword | Predicate | Endpoints | Converse |
|---------|-----------|-----------|----------|
| `:before` | `before` | `a-end < b-start` | `:after` |
| `:meets` | `meets` | `a-end = b-start` | `:met-by` |
| `:overlaps` | `overlaps` | `a-start < b-start < a-end < b-end` | `:overlapped-by` |
| `:finished-by` | `finishedBy` | `a-start < b-start`, `a-end = b-end` | `:finishes` |
| `:contains` | `contains` | `a-start < b-start`, `a-end > b-end` | `:during` |
| `:starts` | `starts` | `a-start = b-start`, `a-end < b-end` | `:started-by` |
| `:equal` | `intervalEqual` | `a-start = b-start`, `a-end = b-end` | itself |
| `:started-by` | `startedBy` | `a-start = b-start`, `a-end > b-end` | `:starts` |
| `:during` | `during` | `a-start > b-start`, `a-end < b-end` | `:contains` |
| `:finishes` | `finishes` | `a-start > b-start`, `a-end = b-end` | `:finished-by` |
| `:overlapped-by` | `overlappedBy` | `b-start < a-start < b-end < a-end` | `:overlaps` |
| `:met-by` | `metBy` | `a-start = b-end` | `:meets` |
| `:after` | `after` | `a-start > b-end` | `:before` |

`:equal` is the algebra's identity and its own converse; the other twelve are six converse
pairs. `intervalEqual` is not spelled `equals`, because two distinct meetings can run
start to finish together without being one meeting: the claim is about extent in time and
must not reach the equality closure.

Seven **derived** predicates each name a disjunction:

| Predicate | Denotation |
|-----------|-----------|
| `precedes` | before, meets |
| `precededBy` | after, met-by |
| `subintervalOf` | during, starts, finishes, equal |
| `properSubintervalOf` | during, starts, finishes |
| `hasSubinterval` | contains, started-by, finished-by, equal |
| `sharesTimeWith` | the nine relations under which two intervals share time |
| `temporallyDisjoint` | before, after, meets, met-by |

`precedes` is the ordering that does not care whether the two touch, which is what people
usually mean by "before". `subintervalOf` contains `:equal`, so it holds of an interval
and itself, where `properSubintervalOf` does not. The last two are exact complements.

`subintervalOf` and `properSubintervalOf` take two time intervals, and the other eighteen
take any temporal thing. The network answers the two only over arguments that hold no
type disjoint from `time_interval`. So `(during S1 S2)` between two situations answers
`(hasSubinterval S2 S1)`, and answers neither `(subintervalOf S1 S2)` nor
`(properSubintervalOf S1 S2)`. An argument with no type is admitted.

All twenty are declared `instance_relation_predicate` in `resources/kb/upper/time.txt`,
each with its `comment` sentex, beside the six instant predicates and the metric ones.

## The composition table, and why it is checked

`allen-composition` is the 13×13 table: `[r1 r2]` gives the relations possible between A
and C given `r1`(A,B) and `r2`(B,C). `compose` lifts it to relation *sets* by union.

The cardinal directions compute composition from two independent axis projections; this
table is **transcribed**. A mistyped entry would not crash and would not return nothing:
it would be a wrong entailment, about a pair nobody asserted anything for, that nothing
downstream detects. So `interval_test` states the thirteen relations a second time as
their **endpoint inequalities** and derives the whole table from them. It lays out three
intervals every way three intervals can be laid out, over six points since a layout is a
weak ordering of six endpoints, records which outer relation each layout admits, and
asserts the derived table equals the transcribed one entry for entry.

The table is written out of thirteen named blocks rather than 169 loose sets. Composing two
relations determines some of the four endpoint comparisons between the outer intervals and
leaves the rest free, and each block is the set of relations agreeing on the determined
comparisons: `ends-first` is the five relations with `a-end < c-end`, `same-start` the
three with `a-start = c-start`, `concurrent` the nine that share any time. An entry
therefore names the comparison that survived, and reads back against the endpoint
definitions.

Three entries are the whole universe, each two intervals positioned against a third that
constrains neither against the other: A before B with B after C, its converse, and A
during B with B containing C.

## Reading the KB, and reading an answer back

`core/qualitative-network kb :allen ctx` reads every asserted interval relation visible
from a context into a network, and the registered `:allen` prover answers a goal by
entailment, in the shape [qcn.md](qcn.md) describes. So `(before A B)` and `(before B C)`
entail `(before A C)`, and `(during A B)` with `(during B C)` entails `(during A C)` and the
weaker `(subintervalOf A C)` and `(sharesTimeWith A C)` with it.

A derived predicate can be entailed where no base predicate is. `(meets A B)` and `(metBy
B D)` force A and D to end at the same moment and say nothing about where they start,
leaving `#{:finishes :finished-by :equal}`: no base predicate is entailed, and
`sharesTimeWith` is.

**A calendar term is a node.** A term the calendar gives an extent, such as `(MonthFn 2000
1)` or a `DatetimeRangeFn` range, is a node of the interval network beside the named
intervals. `interval/calendar-relations`, a reader of the node set alone, relates every
two of them in one frame by their fields (`calendar/relation`), with no support. It runs
over a goal's nodes too, so a stated `(before Breakfast (MonthFn 2000 1))` entails
`(before Breakfast (MonthFn 2000 3))`. A goal's calendar term cannot make a satisfiable
network unsatisfiable: the relations fix its endpoints' order against every calendar term
in its frame, and nothing else constrains it.

`core/possible-relations kb :allen ctx i1 i2` returns the base relations still possible
between two intervals, `#{}` when the network is inconsistent. A singleton is a determined
ordering, and several members are an open one. `vaelii.impl.scenario` picks one relation
per pair out of the tightened network, for any calculus ([scenario.md](scenario.md)).

## The point algebra (`vaelii.impl.point`)

A moment has no extent, so the only question about two instants is which came first. Three
base relations, jointly exhaustive and pairwise disjoint:

| Keyword | Predicate | Holds when | Converse |
|---------|-----------|-----------|----------|
| `:before` | `instantBefore` | `t(a) < t(b)` | `:after` |
| `:equal` | `instantEqual` | `t(a) = t(b)` | itself |
| `:after` | `instantAfter` | `t(a) > t(b)` | `:before` |

Three **derived** predicates are each the complement of one base relation, and over a
jointly exhaustive triple a complement is a negation:

| Predicate | Denotation | Reads as |
|-----------|-----------|----------|
| `instantNotAfter` | before, equal | at or before, the ≤ of time |
| `instantNotBefore` | after, equal | at or after, the ≥ |
| `instantNotEqual` | before, after | a different moment |

The vocabulary names every disjunction the algebra can express except the universe, which
is the absence of a claim. Every name carries the `instant` prefix because `before` and
`after` belong to the intervals, and `instantEqual` is not `equals` for the reason
`intervalEqual` is not.

The composition table has nine entries. Two of them are the universe: a before b with b
after c, and its converse, put a and c on the same side of b in either order. Every other
entry is a singleton, so a chain of strict orderings composes to a strict ordering however
long it is. `point_test` derives all nine a second time from numeric instants.

For three relations path consistency is **complete** as well as sound: the point algebra's
full disjunctive form is tractable, and a network of it that survives the pass has a
model. So an emptied constraint is unsatisfiability, and a cycle of strict `instantBefore`
facts is a reported contradiction.

`vaelii.impl.projection` holds the same three relations as `:lt` / `:eq` / `:gt` in its
own copy of the table, for the cardinal directions and the relative frame
([space.md](space.md), [defenses.md](defenses.md#the-point-algebras-table-is-copied-not-shared-with-vaeliiimplprojection)).

## The points of a temporal thing

Every temporal thing has six named points, each a structural `unreifiable_function`
application declared in `time.txt` and handled in `vaelii.impl.timepoint`:

| Term | Names |
|---|---|
| `(StartFn X)`, `(EndFn X)` | where X begins and ends |
| `(EarliestStartFn X)`, `(LatestStartFn X)` | the range the start falls in |
| `(EarliestEndFn X)`, `(LatestEndFn X)` | the range the end falls in |

The four bounds are for a start or an end known only to lie in a range — "he became
president sometime in 2008" — and for a thing with no sharp boundary, a period like the
Renaissance. A bound is a point of the thing, not a reading of what is known about it, so a
fact can relate one thing's bound to another thing's point: "the Baroque began within the
Renaissance's closing period" is `(EarliestEndFn Renaissance) ≤ (StartFn Baroque) ≤
(LatestEndFn Renaissance)`.

**Facts are instant relations over the points.** `(instantBefore (EndFn Trick1) (StartFn
Trick2))` is an ordinary fact the point network reads, with the point term as a node.
Nothing is minted and nothing is stored beyond what was stated. A point is a node only
when a fact or a goal mentions it, and a thing any of whose points is a node brings its
start and end in with it.

**The terms fix an order nobody states.** `timepoint/constraints-over` is the point
network's node-set reader, a function of the node set alone:

- one thing's points: `ES ≤ S ≤ LS`, `EE ≤ E ≤ LE`, `ES ≤ EE`, `LS ≤ LE`, over the ones
  present. `S < E` is the KB-reading narrowing's pair (`timepoint/extent-constraints`),
  because the pair carries the declarations that support it.
- a term moment's points: an `(InstantFn …)` term and a point term name a moment by their
  shape, and each of a moment's six points is the moment, so `(StartFn (InstantFn 2000 1 1
  0 0 0))` is that instant and `(EndFn (StartFn X))` is `(StartFn X)`.
- calendar moments: an `(InstantFn …)` term, or a point of a calendar term, is placed by
  its fields. The ones present are sorted and each is ordered against the next, so
  `(EndFn (YearFn 2008))` falls before `(InstantFn 2009 1 20 12 0 0)` and `(EndFn (YearFn
  1999))` equals `(StartFn (YearFn 2000))`. A calendar term's bounds are sharp: its earliest
  and latest start are its start.
- times with one bound (`timepoint/open-functions`): a point on the bounded side of
  `(IntervalBeforeFn W)` or `(IntervalAfterFn W)` is W. A point on the other side lies at or
  before (a start) or at or after (an end) every other point, and strictly so against a
  calendar moment.

**A symbol is a moment when a believed `time_point` membership covers it.** The point
network's KB-reading narrowing reads the believed memberships and the symbol things among
its nodes. `timepoint/moment-constraints` equates each covered symbol's six points with it,
and the membership's handle supports the pair. `timepoint/extent-constraints` orders an
uncovered thing's start before its end, and the handles of the `(arg StartFn 1 temporal)`
and `(arg EndFn 1 temporal)` declarations visible from the reader context and of the
thing's believed `(temporal X)` membership support that pair.
So stating that `(StartFn Noon)` and `(EndFn Noon)` are `Noon` is consistent for a believed
`(time_point Noon)`, and retracting the membership withdraws a conclusion drawn through the
equality. `time.txt` records the extent as an inert rule whose stated exception is the
membership. The interval network's point narrowing skips a moment: its start equals its
end, and a degenerate interval at another interval's boundary fits no Allen signature.

`qcn-kb` also runs the narrowings over the nodes a **goal** names and no fact does. A
question about a calendar moment nobody stated is ordered against the ones they did, and a
goal naming a symbol thing's point reads its extent. The order the calendar and a term
moment's shape fix carries no support, since the terms fix it and no retraction moves it. A
symbol thing's extent carries the handles of the `(arg StartFn 1 temporal)` and
`(arg EndFn 1 temporal)` declarations that read its points and of its `temporal`
membership, and the moment equalities carry the membership's handle. An entailment through
a term-fixed constraint rests on the stated facts it also used.

So a story's own order, dated clues and a period's uncertain boundaries are one network.
"While president in 2009, he received the Nobel Peace Prize" puts the prize inside both the
presidency and 2009, and a handful of such clues bound when the presidency began and ended
with no date for either stated. A clue that cannot fit closes a cycle, the point network's
ordinary `:qualitative-inconsistency` report, and `qcn-kb/inconsistency-culprits` names the
facts behind the pair that emptied.

**An open goal waits for its binder.** An open goal enumerates the network's nodes. A
calendar moment only a `happens` fact names is no node, so the enumeration of
`(instantBefore T1 ?i)` leaves out a moment `m` for which `(instantBefore T1 m)` holds. The
point prover estimates an open goal at `provers/deferred-est`. A conjunction therefore runs
the goal after the conjunct binding its variable, in a `thereExists` join and in `query`
alike (`calendar_test/an-open-instant-before-from-a-named-moment-answers-in-any-conjunct-order`).
The interval prover estimates an open goal at `provers/deferred-est` for the same reason:
`(during M ?m)` waits for the conjunct binding `?m` to a calendar term no interval fact names
(`calendar_test/an-open-allen-goal-beside-a-calendar-term-answers-in-any-conjunct-order`).

**A thing against a moment.** `(includesInstant X t)` holds when t is at or after X's start
and before its end, the calendar terms' half-open convention, and its negation when t falls
before the start or at or after the end. `IncludesInstantProver` answers both off the point
network (`add-reasoner :includes-instant`) and answers a stored `includesInstant` fact as
well, so `argue` answers `:true`, `:false`, or `:unknown` for a moment inside a range a bound
leaves open: 1450 is inside a Renaissance that began by 1400 and unknown for one that began
sometime between 1400 and 1450. A believed `startOf` or `endOf` of X naming a node is a
second reading of that side, and the answer's support names the fact. A thing holds its
start, so a stated start alone places its own moment inside X with no end known. An open
argument ranges over what the network names: `?x`
over the things with a point in it or a stated bound visible from the context, `?t` over
its nodes. A calendar moment no fact names can
still fall inside a thing, so the prover reports an open argument as maximally unselective,
and a conjunction or a forward rule binds it first ([inference.md](inference.md),
"Conjunctive query planning").

**Allen relations follow.** The interval network's second narrowing reads, for every pair of
things with points in the point network, a calendar term included, which of the four
endpoint comparisons the network still allows, and keeps the Allen relations whose
endpoint signature fits (`stp/endpoint-signature`). A pair's support is the four
comparisons'. A thing is read
too when its stated `startOf` and `endOf` name two named moments that are nodes of the
network, as an interval between two moments a stated `instantBefore` chain orders does:
those nodes are readings of its start and end beside its own point terms, an endpoint
comparison is the intersection of the comparisons of every reading, and a pair's support
adds the stated endpoint facts. Each comparison is
read on its own, so the reading is sound but not sharp, as the metric one is. All of them
are read off one closed point network and one support-carrying pass
([defenses.md](defenses.md#the-point-narrowing-reads-one-closed-network-not-a-goal-per-comparison)).
An unsatisfiable component of the point network makes the interval network unsatisfiable
too, supported by that component's culprits. The intervals whose endpoints lie in the
component join one unsatisfiable Allen component, so the Allen firings over those intervals
are withdrawn and no Allen goal naming one of them is answered until the cycle is
retracted. `qualitative-network` over `:allen` names the clash as a `:point` source, with
the component's point pairs and those culprits. A cycle of instants that bounds no interval
leaves the Allen network satisfiable
([qcn.md](qcn.md#unsatisfiability-is-per-component)).

**A default-strength cycle is arbitrated; an equal-strength one is a dilemma.** A point
region with a `:default` member that conflicts with strictly stronger facts alone defeats
that member: the settle places a `(defeat (sentexHandle L))` over the shortest strict cycle
through it, and the member leaves belief. The search reads the region's stored facts and
the point network's narrowing, so a membership's six equalities and a symbol thing's extent
are among the constraints the search weighs. A region whose strictly stronger facts are
unsatisfiable alone places no verdict. A read answers from the facts outside every
region it believes, so the facts outside the cycle answer and a goal whose answer reads a
region member is withheld. A cycle of equal-strength defaults defeats no member: every
member stays believed and the region is reported
([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on)).

**A mixed-dimension pair is a region of two.** Two `temporalDistance` facts that share an
instant or a calendar moment and disagree on dimension cannot both hold. The settle places
one `(contradicts …)` over the pair and defeats the weaker fact by strength; an
equal-strength pair is a dilemma, and both facts stay believed. The metric network is
built from the facts left believed, so the weaker fact leaving belief restores the
surviving dimension's answers and the interval relations the surviving facts entail
([stp.md](stp.md#constraints-are-measures)).

**A ground query reads its own pair.** A ground Allen goal the interval network leaves
undecided reads its two things once more (`interval/order-relations`). Each thing's start
and end, and each stated `startOf` or `endOf` naming any moment, a calendar one included,
are added to one point-network pass, and each bound equals the point it names. The four
endpoint comparisons, closed over those nodes, keep the relations whose endpoint signature
fits, and the goal reads the network's relations intersected with them. So `(meets
(IntervalBeforeFn W) (IntervalAfterFn W))`, and `(during I J)` over two intervals whose
stated bounds are `InstantFn` moments, answer true. The reading's support is that of the
four comparisons: the stated bounds' facts and the point facts behind them. An
`overlapDuration` answer the reading narrows rests on that support
([duration.md](duration.md#what-a-computed-duration-rests-on)). A forward rule's join on an
Allen literal does not read it: a rule on an Allen literal fires on what the interval
network entails ([qcn.md](qcn.md#a-network-can-have-a-second-reader)).

**An Allen fact orders the points.** The point network's stated-fact reader
(`point/allen-fact-constraints`) reads each believed Allen fact between two symbols visible
from the context. `(P A B)` narrows each of the four endpoint comparisons of A and B to the
union, over P's denotation, of the ordering `stp/endpoint-signature` gives it, and each
narrowed comparison rests on the fact. So `(before A B)` and `(instantBefore (StartFn B)
(StartFn C))` entail `(instantBefore (EndFn A) (StartFn C))`. The reading is exact for a
base relation and sound for any denotation. An Allen fact moves both networks
(`qkb/calculi-triggered-by` names both calculi), so it re-joins the rules on either. Allen
facts that contradict each other leave the point network over their endpoints unsatisfiable
too. When the two networks' regions rest on the same facts, one `(contradicts …)` is stored
and one entry filed ([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on)).

What it does not do:

- **A moment has no Allen reading of its own.** The interval network's point narrowing
  skips a symbol a `time_point` membership covers and a term moment. A degenerate interval
  at another interval's boundary fits no Allen signature. A ground Allen goal naming a
  moment still answers through the pair reader (`order-relations`), read off the point
  network.
- **A composed Allen relation does not reach the points.** The reader takes stored Allen
  facts and not the interval network, which reads the point network, so building one never
  builds the other. The point network composes the stated facts' endpoint comparisons
  itself; what the interval network composes beyond what four comparisons express stays
  on the interval side.
- **No durations.** "After seven years" is metric, and point facts do not reach the
  `temporalDistance` network ([stp.md](stp.md)).
- **The culprits name one derivation.** They are the support of the pair that emptied, which
  contains every fact whose removal alone restores consistency but may name more.

## The order over time points (`vaelii.impl.point-order`)

The slice ordering ([context-nat.md](context-nat.md#the-bounded-r-oracle--no-proof-inside-the-relabel-loop))
decides containment between two times by comparing their points, through an order kept
apart from the point network. The point network closes every pair of its nodes per context;
this order answers one comparison at a time, from the links that reach its two points.

- **Nodes** are a thing's six points, a moment named by a symbol, and a calendar moment.
- **A stated link** rests on the handle of the fact it reads. `instantBefore`,
  `instantAfter`, `instantNotAfter`, `instantNotBefore` and `instantEqual` link two
  moments. `startOf` and `endOf` equate a thing's point with a moment. `(includesInstant X
  m)` places `m` at or after `start(X)` and before `end(X)`. Every interval
  predicate (`stp/interval-denotation`) links its two things' starts and ends at each
  endpoint comparison whose union over its denotation is convex: `before`, `before or
  equal`, `equal` and their converses. `(finishes Q H)` gives `start(H) < start(Q)` and
  `end(Q) = end(H)`. A comparison that admits both before and after, as `overlaps ∪ during`
  does at the starts, gives no link.
- **A link from the terms alone** has no handle: a thing's six points keep
  `timepoint/thing-order`, a point of a moment is that moment, and a point on the bounded
  side of an `IntervalBeforeFn` or `IntervalAfterFn` time is its argument. The point on the
  other side compares with no path: an unbounded start lies at or before every node and an
  unbounded end at or after, strictly against a calendar moment.
- **The calendar adds no link.** Two calendar moments compare by their fields.

`path` asks whether `p` lies at or before `q`, or before it. `holds?` answers first, with
no path. A comparison through an end of a link arriving at a reconcile (`*through*`) holds
by membership in the walks back and on from that end. Otherwise, a walk from both ends that widens the smaller
frontier first (`graph/reaches?`) rules out a pair no path and no calendar moment can join,
in as many steps as the smaller side holds. The slice ordering asks `holds?` of each of a
pair's comparisons before it reads a path, so a pair that fails costs no walk along the
chain.

A mint compares the minted time's points with every sibling's, and binds those points as
`*focus*`. A comparison naming a focus point holds when the walk from that point reaches
the other node, or when the calendar places a moment the one side reaches at or before a
moment reaching the other. The other node's side is read off a summary of its region
(`summarize!`): the calendar extremes of everything a walk from it reaches, and whether a
link on the way is **one-sided**. A one-sided link is one that its far end does not read
back: a meet's link, or a point term's own link to a moment it names. Without one, a node
both walks reach lies on a path the focus walk follows alone, so membership answers as the
two walks do. With one, `graph/reaches?` decides the comparison. The summaries are taken one
strongly connected component at a time (`graph/scc`) and shared across the pass, so a mint
costs one walk from each of its points and one summary per node, however many siblings it
has.

When `holds?` answers true, `path` walks breadth-first from `p` over later nodes and
from `q` over earlier ones, each node's links read in content order.
The answer holds when the two walks meet at a node, or when a calendar moment the first walk
reaches lies at or before, by its fields, a calendar moment the second reaches. The earliest
moment of the first walk and the latest of the second decide that, so a chain that crosses
the calendar several times needs no walk along it. A strict answer needs a strict link on
the path or a strict field comparison. The support is the path's facts. Of several paths, the
one with the fewest facts is chosen, then the first in content order, so the support does not
depend on arrival order.

The slice ordering's walk reads every context's believed facts, because its output is a
`genlCx` edge, and the `genlCx` closure is global ([taxonomy.md](taxonomy.md)). A walk run
under a bound `*context*` reads only the facts that context sees. A walk runs per question.
The walks, each node's links and the region summaries are shared across one reconcile or
one prover call (`with-memo`) and dropped at its end.

What it does not do:

- **No resident closure.** A question costs two walks over the links connected to its
  points. A mint and a `tightestStartBoundOf` question cost one summary per node their
  pass reaches, and nothing outlives the pass.
- **A meet's links are read from the application.** A meet's start links back to each
  argument's start and its end on to each argument's end, under the believed
  `meetFunctionOf` declaration. A walk reaches those links from the meet's points only, so
  a comparison whose one path runs from an argument's start into the meet's start and
  on through the meet's end out to an argument's end is not found. A link fact arriving
  pairs a slice whose time has a time the walk reached among its arguments.
- **A symbol has two readings and no link between them.** The slice ordering reads a symbol
  time both as a thing with points and as a named moment, and a fact about one reading says
  nothing about the other.

### The tightest known lower bound on a start: `tightestStartBoundOf`

`(tightestStartBoundOf X ?t)` answers the known lower bound on X's start that every other
known lower bound on it lies at or before. `TightestStartBoundProver` answers it from this
order (`add-reasoner :tightest-start-bound`), and no other prover reads the order.
`IncludesInstantProver` and the Allen narrowing read the point network. `time.txt` marks the
predicate `not_assertible`, and the prover answers a goal whose first argument is ground.

- **The starts** are the start nodes of X's `readings`: X for an `InstantFn` moment,
  `(StartFn X)` for another compound, and both for a symbol.
- **A known lower bound** is a node a walk back from a start reaches across at least one
  stated fact. A start is not one, and a node the terms alone place below a start, such as
  `(EarliestStartFn X)`, is not one either.
- **The answer** is each known lower bound every other one lies at or before (`path`), in
  content order. Two bounds that no path and no calendar comparison orders give no answer,
  and two bounds stated equal are both answers.
- **One summary per bound decides each pair.** The summary of the walk back from a bound
  holds the bounds it reaches, as a bit set, and its latest calendar moments; the summary of
  the walk on from a bound holds its earliest. A bound lies at or before another when the
  other's walk back reaches it or the calendar places them, as `path` answers when neither
  region has a one-sided link. A pair whose region has one reads `path`.
- **The walk reads the facts the asking context sees**, and every context's facts under a
  variable context.

A clock reading `(instantNotBefore W T)` is a known lower bound on the moment W, so a later
reading at T2 after T moves the answer from T to T2
(`temporal_capability_test/a-later-clock-reading-supersedes-an-earlier-one`). `(EarliestStartFn
X)` is a point of X that no reading moves ([The points of a temporal
thing](#the-points-of-a-temporal-thing)), so `earliestStartOf`, its corresponding predicate,
is a different relation.

## The time a thing occupies

`(TimeOfFn X)` names the time X occupies: the moment or the stretches of time over which X
exists, holds or happens. It is a `time`, and a `reifiable_function` with one value per
temporal thing. `timeOf` is its corresponding predicate, so `(timeOf X T)` and
`(TimeOfFn X)` name one time. A time is its own time: a rule in `time.txt` concludes
`(timeOf T T)` of every `time` T, so `(TimeOfFn T)` is T. A context covers a time, and the
author states it with `(cxTimeOf C T)`. `cxTimeOf` and `CxTimeOfFn` are the corresponding
predicate and function, so a constant context carries a time without a `CxTimeFn`
spelling. `timeOf` stays the predicate for the other temporal things; a context is not a
`timeOf` subject. A context that covers a bounded time is a
`non_eternal_time_slice_context`, and a context that states no time covers an unknown
time. A `context` itself is neither
temporal nor atemporal ([A context at a time](#a-context-at-a-time-cxtimefn-and-the-monad)).

`time` divides into `uninterrupted_time`, a moment or one unbroken stretch, and
`intermittent_time`, a time with a gap. `temporal` divides the same way into
`uninterrupted` and `intermittent`.

A thing's existence is stated by `startDate` and `endDate`: `(startDate X T)` says X began
to exist within T, and `(endDate X T)` says X ceased to exist within T. `birthDate` is a
spec of `startDate`, so an organism's birth answers a `startDate` goal. The two facts
bound X's existence to the interval from the start of the `startDate` to the end of the
`endDate`, open at the end when no `endDate` is stated. No rule concludes `timeOf` from
the two bounds, because `timeOf` is functional and no constructor names the interval
between two instants.
The existence checks read the bounds with one reader, `existence/existence-bound-facts`:
each believed `startDate` and `endDate` visible from the reading context, a spec such as
`birthDate` included, and each `timeOf` stated as a premise. The rule that a time is its
own time concludes a `timeOf` for every time, and that conclusion bounds no existence.

A unary predicate is **existence-bounded** when it is a `time_invariant_relation`, is not
an `eternal_predicate`, and is disjoint from `sempiternal`. The bound is the member's
`timeOf`. `organism.txt` separates `person` from `sempiternal`, since a person is spatial
and neither tangible nor intangible, so the separation the tangible types inherit does not
reach it. `CxTra.txt` separates `digital_artifact` from `sempiternal` for the same
reason: a digital artifact is information encoded as bits, which is intangible, so the
separation the tangible types inherit does not reach it. A digital artifact exists from
its creation to its deletion. `CxTra.txt` separates `hosted_object` from `sempiternal`
too: an object running software creates and holds exists from its creation to its
deletion, and no parent of `hosted_object` carries the separation. `image` and `video`
inherit the separation through `digital_artifact`; `media_resource`, `forge_repository`,
`pull_request`, `discord_message` and `discord_channel` inherit it through
`hosted_object`. All are existence-bounded at position 1. Closing a pull request or
editing a message changes what holds of it, not whether it exists. `information`, `tool_receipt` and `conceptual_work` are
not separated and stay unbounded. A relation of arity two or more states each position
whose argument's existence bounds a tuple with `existenceBoundedInArg`; a symmetric
relation states both positions. The state-bounded case is separate: `alive` and
`marriedTo` are `time_varying_relation`, and their bound is the state's extent, not an
argument's existence.

A fact of an existence-bounded predicate in a context with a time is defeated when a
stated time is `Forever`, or when some bounded time the context covers provably extends
beyond the argument's stated existence. `assert` stores the fact, and
`special/deduce-existence-defeat` places a one-member nogood over it: a `(contradicts
(sentexHandle H))` and a `(defeat (sentexHandle H))` at the fact's context, justified by
the `cxTimeOf`, bound and classification facts, the separation from `sempiternal`
included. The justifications carry the reading `{:producer :existence}`, which tells them
from a settle's justifications of the same `defeat`. The fact stays a premise, the defeat
removes it from belief, and a read answers unknown. The defeat removes a `:default` fact
only. A `:monotonic` fact is never defeasible
([nmtms.md](nmtms.md#strengths-and-the-defeat-class-vaeliiimplstrength)), so it stays
believed under its defeat, and no conflict reports it. A context that states no time and is
no slice defeats nothing: a fact of an existence-bounded predicate there makes it a
time slice ([below](#a-context-at-a-time-cxtimefn-and-the-monad)). A fact in
CxUniverse is not this case: one defeat there would remove it everywhere, so this check
does not defeat it.

The check reads each time's extent through the point order. It compares a calendar term, a
named interval bounded by stated `startOf`/`endOf` instants, a `TimeIntersectionFn`, an
`IntervalAfterFn`/`IntervalBeforeFn` and an intermittent time, whose pieces it reads one by
one. A `startOf`/`endOf` bound must name an instant; a bound naming a time term, or a named
interval with no stated bound, gives no extent to compare.

A statement the check reads re-derives the defeat of every fact it can move, arriving or
leaving (`special/recheck-existence`). A statement's kind is read through its functor's
`genl` ancestors, so a spec of `startDate` states a bound as `birthDate` does. A
`cxTimeOf` moves the facts in its context, a bound the facts naming its value, and a
classification the facts of its predicate and the predicates below it. A `genl` edge makes
each fact of its lower predicate a statement of the upper one's kind. A `genl` edge or a
`disjoint` that separates a type from `sempiternal` moves the type's facts. A `genlCx`
move can show or hide a context storing such a statement. The move re-derives the facts
the statement moves in the contexts under the edge (`special/existence-under-moves`, over
the moves `special/drain-context-moves!` answers). The edge's arrival order therefore
decides nothing, and its retraction answers as a KB without it.

The defeat and the slice inference each read one count per positive literal first
(`checks/existence-checked?`). A KB storing no membership in `time_invariant_relation` or
a type below it reads nothing further for a unary fact. A KB storing no
`existenceBoundedInArg` reads nothing further for a wider one.

## Naming an interval: the calendar constructors

Three constructors name the interval a calendar already picks out:

```clojure
(YearFn 2000)        ; the whole of 2000
(MonthFn 2000 1)     ; its January
(DayFn 2000 1 15)    ; the fifteenth of that January
```

Each takes one integer field per argument, coarsest first, and each is an
`unreifiable_function` declared `(result … time_interval)`, so a calendar term is an
argument of `before`, `during` or `subintervalOf` and **not** of `instantBefore`. The
constructors, the `DatetimeFn` ISO spelling of the same intervals, and their field-nesting
containment are [context-nat.md](context-nat.md)'s "The calendar dimension". That
containment is a computed `genlCx` edge, so a fact asserted for the year is visible from
the month, which is the one way this engine time-indexes a fact.

A calendar term's **endpoints** are computed rather than stated: `(YearFn 2000)` begins at
`(InstantFn 2000 1 1 0 0 0)` and ends at `(InstantFn 2001 1 1 0 0 0)`, and a prover answers
`startOf` / `endOf` from the fields with nothing stored ([The calendar
clock](#the-calendar-clock)). An ordinary interval such as `Breakfast` has no fields to
read, so its endpoints are the facts somebody states.

A **range** that no calendar unit names, such as January through June 2000, is
`(DatetimeRangeFn "2000-01" "2000-06")`: two reduced-precision ISO strings, beginning when
the first one's interval begins and ending when the second one's ends. Calendar units nest
or are disjoint, so a range is how two stretches that partially overlap are written as
terms. It is `unreifiable_function` like `DatetimeFn`, and two backward rules in `time.txt`
give it its endpoints from the two `DatetimeFn` intervals, so `startOf` and `endOf` answer
for a range wherever the calendar clock answers for a `DatetimeFn` term. `datetime/extent`
reads the two strings as the range's half-open bounds, so the calendar clock relates a
range to a calendar term or to another range, and a slice at a range is ordered against a
slice at either. A range whose start is not before its end has no extent, and neither
reads it.

The time **before** and the time **after** a moment W are `(IntervalBeforeFn W)` and
`(IntervalAfterFn W)`. Every interval includes its start and excludes its end, so
`(IntervalBeforeFn W)` is every moment before W and excludes W, and `(IntervalAfterFn W)`
is W and every moment after it. The two meet at W: they share no moment and leave no gap
between them, and W belongs to the after side alone. Each is an `unreifiable_function` from
a `time_point` to a `time_interval`, with `intervalBeforeOf` and `intervalAfterOf` as the
corresponding predicates, and each has one bound. The point network and the order over
time points read both sides from the term: the end of `(IntervalBeforeFn W)` is W and its
start lies before every moment, and `(IntervalAfterFn W)` starts at W and has its end after
every moment ([The points of a temporal thing](#the-points-of-a-temporal-thing)). So the
slice at a moment before W is ordered below the slice at `(IntervalBeforeFn W)` with no
bound stated. A backward rule in `time.txt` answers `(endOf (IntervalBeforeFn W) W)` and
`(startOf (IntervalAfterFn W) W)` to a query when W is a `time_point`. The rule reads a
believed `(time_point W)`, which a symbol stated to be a `time_point` has and an
`(InstantFn …)` term does not: `InstantFn`'s result type is checked at assert time and is
not answered by a query.

## A context at a time: `CxTimeFn` and the monad

A context has two parts: its **monad**, the world, story or theory it is a context of,
and its **time**. `(CxTimeFn CxStory (YearFn 2000))` is the year 2000 of `CxStory`.
`time.txt` declares it as [context-nat.md](context-nat.md) describes: `(result CxTimeFn
context)`, so an application written in a sentex's context slot reifies to a `cx/`
constant, and `(contextArgSubrelation CxTimeFn 2 subintervalOf)`, so the application at
the narrower time is a subcontext of the one at the wider time with the same monad.
`(contextArgSubrelation CxTimeFn 2 subtimeOf)` orders the slice at an `InstantFn` moment
below the slice at each interval holding the moment. A moment between a named time's
bounds is ordered below that time's slice while the time is believed to have no gap, and
a moment inside a stated piece of an intermittent time below the whole's slice
([context-nat.md](context-nat.md#the-bounded-r-oracle--no-proof-inside-the-relabel-loop)). `(contextArgGenlCx CxTimeFn 1)`
places every slice under the context it slices, so the year 2000 of `CxStory` sees what
`CxStory` states, and `CxStory` does not see the slice. A read of a slice nobody wrote into
sees what the slices it would be ordered below see
([context-nat.md](context-nat.md#write-and-read-are-symmetric)).
`(contextArgSubrelation CxTimeFn 1 genlMonad)` orders the other way round: with
`(genlCx CxSubStory CxStory)` stated between two monads, `(genlMonad CxSubStory CxStory)`
holds and the application along `CxSubStory` is a subcontext of the one along `CxStory` at
the same time. Two applications that differ in
both arguments are ordered by the product: `(CxTimeFn CxSubStory (MonthFn 2000 1))` is a
subcontext of `(CxTimeFn CxStory (YearFn 2000))`, and no slice between them need exist.

`time.txt` states `(result CxTimeFn time_slice_context)` and `(genl time_slice_context
context)`. A `cx/` mint writes no result type
([context-nat.md](context-nat.md#the-cx-namespace-carries-the-context-role)), so neither
`query` nor `ask` answers `(time_slice_context k)` of a slice `k` the engine minted. The
classification is for constant contexts: a constant context whose believed `cxTimeOf` is
a time is a `time_slice_context`, and one whose time is not `Forever` is a
`non_eternal_time_slice_context`, its spec. A monotonic rule in `time.txt` concludes
`non_eternal_time_slice_context` from `(cxTimeOf ?context ?time)` and `(different ?time
Forever)`, and the firing withdraws when the time is retracted or a merge names
`Forever`. The rule is `set/forwardRule`, so a query for the classification reads it
too. A `time_slice_context` is `temporal`; a `context` is neither `temporal` nor
`atemporal`, and it is `aspatial`, `acausal` and `sempiternal`.

A constant context that holds a non-eternal fact and states no time is a
`non_eternal_time_slice_context`, inferred rather than stated.
`special/deduce-time-slice` derives `(non_eternal_time_slice_context C)` in CxUniverse
when `C` holds a positive literal whose predicate is existence-bounded, and justifies the
membership by that fact and the classification. The inference is a real entailment: if
`C`'s time were `Forever`, the fact would be false. The membership is a derived sentex:
retracting the fact or a premise of the classification withdraws it, and retracting a
stated time restores it. A fact that is not believed at its own context infers nothing. A
defeat or an `except` there moves the fact's belief with no relabel, and re-derives the
membership (`special/existence-belief-moved`, over the fact and the handles walked forward
from it). `cxTimeOf` answers no time for the inferred context, because its time is
unknown rather than `Forever`. A context that states a bounded time owes no inference:
the rule above concludes the same membership. A stated `Forever` and a
`non_eternal_time_slice_context` clash, and `assert` refuses whichever of the two arrives
second (`checks/check-time-slice-clash`). An inferred membership is not a premise, so the
`Forever` write defeats the fact it rests on and the inference withdraws.

`CxTimeFn`'s first argument is any `context`, so a slice can be sliced, and its second is a
`time`. A context that is not a slice is its own monad, whether it states a time or not.
`time.txt` marks `cxMonadOf` `not_assertible` ([naf.md](naf.md)); `cxTimeOf` is
assertible, and `ContextPartsProver` answers both ([inference.md](inference.md)).
`CxMonadOfFn` and `CxTimeOfFn` are reifiable functions that take a context apart, with
`cxMonadOf` and `cxTimeOf` as their corresponding predicates: the monad of `(CxTimeFn
CxStory (YearFn 2000))` is `CxStory` and its time is `(YearFn 2000)`. The prover reads the
monad off the `natFormula` map alone, which the mint writes once, so a context that is not
a slice is its own monad. It reads the time from the believed `(cxTimeOf c ?t)` facts the
reader sees and the map, answered beside one another. Two differing times are a
contradiction. A context that states no time covers an unknown
time, and the answer is empty. `(cxTimeOf CxRealWorld Forever)` makes CxRealWorld cover
all time, so a fact of an existence-bounded predicate stated there is defeated, and a fact
of the real world at a time goes in a slice of it, such as
[the present](#the-real-worlds-present). A written application mints its own constant
([nat.md](nat.md#the-corresponding-predicate)): a named symbol time reaches that constant
through the merge, and a calendar time does not, so `(CxTimeOfFn CxStory)` keeps its minted
constant while `(cxTimeOf CxStory ?t)` answers the stated time. `genlMonad` orders
two contexts by their monads alone, as `subintervalOf` orders times alone.
`GenlMonadProver` answers it from the closure between the two contexts' monads, so two
contexts are `genlMonad`-ordered exactly when that closure orders them. `time.txt` marks
`genlMonad` `not_assertible` ([naf.md](naf.md)): `assert` refuses it, and the producer
orders the slices along two monads by the same closure
([context-nat.md](context-nat.md#the-bounded-r-oracle--no-proof-inside-the-relabel-loop)).
Along one monad the read runs the other way too: `SliceOrderProver` answers `(subtimeOf A
B)` when a slice at `A` sees the slice of the same monad at `B`, whether the producer
computed that `genlCx` edge or somebody stated it, and `(subintervalOf A B)` when both
times are also `time_interval`s. A `genlCx` stated between two slices for a reason other
than time containment answers both relations all the same.

`Forever` is the time interval that contains every time. `ForeverProver` answers
`(subintervalOf ?interval Forever)` for each
`time_interval` and `(includesInstant Forever ?instant)` for each `time_point`, solved at
level 6 ([inference.md](inference.md)). Nothing stores these, so the qualitative network
lists `Forever` only when a stated fact relates something to it.

### Reading a fact through its context's time

A stored positive fact in a context `F` is visible at a reader `R` only where the time `F`
covers and the time `R` covers overlap. `res/matches-visible` applies the filter after the
`except` and `defeat` filter, to a positive literal only: a rule and a negation are not
filtered. `F`'s time is `cx-time-of`'s answer for `F` as `R` reads it. `R`'s time is
`cx-time-of`'s answer for `R`. `Forever` overlaps every time. An empty meet shares time
with nothing, so a slice at a time its context does not cover sees no fact. Two other
times overlap unless the calendar places them apart (`datetime/disjoint?`), which is the
empty meet: a `subintervalOf` either way is a meet that is not empty. A pair the calendar
cannot place, such as two named times with no stated relation, overlaps, so an undecided
pair hides no fact.

The filter is a read. It relabels nothing, stores nothing and places no defeat. The fact
keeps its JTMS label and its justifications, and a reader whose time does not overlap
answers unknown. `believed?` at the fact's own context still answers true, and `why` still
names the justifications. A forward firing is placed only where every antecedent fact's
time overlaps the placement's (`chain/place-conseq`), so a rule does not fire on a fact
its conclusion's context cannot see.

The filter applies only where a stored `cxTimeOf` fact names a time other than `Forever`.
`Forever` overlaps every time, so the filter hides no fact in a KB whose stated context
times are all `Forever`, such as the shipped `CxRealWorld`'s. The check reads one count,
and a second when the KB stores a `cxTimeOf`, then skips every read of it
(`res/time-filter-active?`).
The times are read once per read. The reader that resolves a query context attaches `R`'s
time to the read copy (`res/with-reader-times`), because an unwritten slice reifies to a
`cx/` constant that holds no `natFormula` map to read it from. `matches-visible` reads
each fact context's time once per literal. The literal cache key carries the reader-times
hint, since an unwritten slice of CxUniverse reads as `no-match` and two such slices
differ only in the hint. On a KB that states a context time, a read that hits the literal
cache pays the filter nothing. A cache miss after a write pays about 0.09 ms for a
one-fact read against 0.05 ms with the filter off, and a whole `ask?` about 0.12 ms
against 0.09 ms. The read of `R`'s time costs about 0.03 ms per query.

### Reading a membership through the value's existence

A stored positive fact whose predicate is existence-bounded at an argument position
([above](#the-time-a-thing-occupies)) is visible at a reader `R` only where `R`'s time
overlaps the existence factors of that argument's value visible from `R`. The positions
come from `existence/existence-bounded-positions` read at `R`. The factors come from
`existence/existence-factors` read at `R`; no visible bound is no restriction (`Forever`).
The overlap is a non-empty `existence/meet-pieces` of `R`'s times and the factors, the
meet the result placement uses ([nat.md](nat.md#an-application-as-a-sentences-predicate)).
`res/matches-visible` applies the check after the time filter, to a positive stored fact
only: a rule and a negation are not filtered. The check is a read: it stores nothing,
relabels nothing and places no defeat. A `:monotonic` membership is filtered at the read,
while the stated-fact derived defeat removes a `:default` fact only. The derived defeat
stays for a fact in a context with a stated time; the read check covers a membership in a
context that states no time and every derived membership.

The read check filters a membership the argument-type entailment stores as it filters any
other stored positive fact: `checks/arg-entailments` stores the membership its
declaration entails in the context of the fact ([argtypes.md](argtypes.md)). In CxTra,
`(pull_request K)` is stored both by the `result` declaration and by the argument-type
entailment of `(arg pullRequestOf 3 pull_request)`, and both rows read unknown in a
slice before `K`'s `startDate` that sees the bound.

The default `(slice time)` is `(CxTimeFn CxMonad time)`. It reads the same as
`(CxTimeFn CxUniverse time)` when the declaration and the bound are in CxUniverse. The
monad limit stands: there is no implicit `genlMonad` edge to CxUniverse, and a slice sees
the bound through its own context's ancestor set. A bound stated in a deployment context
below the declaring context therefore bounds the membership for a reader that sees that
context and not for a sibling reader that does not.

The check is scoped to the cost of a read. `read-context` reads one count for the mark
presence check on the shipped KB (`existence/existence-marks-stored?`), and reads `R`'s
time once (`provers/cx-time-of`, about 0.005 ms). The filter `existence/read-filter` caches the
classification of a predicate, the reader's time, each value's factors and each value's
visibility per read; the literal cache caches the classification and factor matches across
reads. A match whose predicate has no existence-bounded position pays the positive-fact
test and one cached positions lookup, with no taxonomy lookup and no meet, which answers
the per-match cost the design note's gotcha 7 names. A bounded value pays one
`existence/meet-pieces` per distinct value per read: 70 `:predicate-extent` reads through
the point order on the shipped KB, plus 6 `:trie-counts` for the `disjoint?` test of the
classification. Measured on a loaded box (load average 8), a whole `ask?` of a one-fact
membership costs about 0.25 ms with the filter against 0.24 ms without on a warm literal
cache. On a cache miss the same read costs about 0.90 ms against 0.48 ms, where the first
read pays the classification, the factor reads and the meet.

### A diachronically disjoint pair

`(diachronicallyDisjoint A B)` separates two types only where one term holds both at
once. The membership family places the pair's nogood at a context `q` that sees both
memberships and the declaration, and only where the two memberships' contexts cover times
that meet (`nat/times-meet?`). Some time one covers meets some time the other covers
under `existence/meet-pieces`. A context that states no time covers `Forever`, which meets
every time. A membership in a slice whose time the other does not meet is no clash, and
a stated `genlCx` that lets one reader see both slices places none either.
`checks/disjoint-problems` asks the same of a write: `assert` stores a membership whose
opposing membership holds in a slice that shares no time with it. `(genl disjoint
diachronicallyDisjoint)` makes every `disjoint` pair diachronically disjoint, and a
`disjoint` pair reads no time: it clashes wherever both memberships hold.

The placement reads the time meet at every pass for the terms holding a diachronically
separated pair (`membership/diachronic-terms`), so a time fact stored or removed since
the last pass is read. The read binds the time filter off, as `context-times` does, so
the time a `cxTimeOf` fact's own context covers does not hide it.
`temporal_capability_test/a-diachronic-clash-reads-the-two-memberships-times` holds the
witness; `a-diachronic-clash-is-the-same-in-every-arrival-order` walks every arrival
order of the two memberships and the declaration. A membership carried as a fluent is
audited on demand ([Membership fluents](#membership-fluents)).

### The real world's present

The present of the real world is the slice `(CxTimeFn CxRealWorld (IntervalAfterFn W))`:
every moment at or after the instant W. A fact stated in the present holds from W on. A
clock reading states a lower bound on W, `(instantNotBefore W T)`, and a later reading
states a later bound. `assert` and `check` refuse three shapes of fact as `:exact-present`
(`checks/check-exact-present`), in the present and in every context whose `genlCx`
ancestor set holds the present. An exact start is `(instantEqual W T)` with T other than W.
A dated present-tense fact is `(includesInstant X W)` with X a time that has an end. X has
no end when it is `Forever`, an `IntervalAfterFn` application, or a term that a believed
`(intervalAfterOf T X)` visible from the writing context names. An upper bound is
`(instantBefore W T)` or `(instantNotAfter W T)`, or `(instantAfter T W)` or
`(instantNotBefore T W)`, with T other than W. A later reading contradicts each shape: W is
not 3:41, and not before 3:45, once a reading states that W is no earlier than 3:50. The
check reads no type of X or T, so a named time and a calendar term are refused alike.

A `genlCx` edge that places a context holding such a fact under the present is refused as
`:exact-present` too. The refusal decides what is stored, so arrival order decides which of
the two writes is refused ([nmtms.md](nmtms.md#1-order-independence)). The check reads the
writing context's ancestor set and the believed `intervalAfterOf` facts when the write
arrives. Three writes are not checked: a `genlCx` edge the engine computes between two
slices, a fact a rule derives, and a fact stated in a context the present sees, such as
CxUniverse.

### A slice of a slice

`(CxTimeFn (CxTimeFn CxStory A) B)` is the slice of `CxStory` at the time `A` and `B`
have in common, `(TimeIntersectionFn A B)`. `subtimeOf` relates one time to another it
lies within, whatever the two kinds of time: an interval inside an interval, an instant
inside an interval, a piece of an intermittent time inside the whole. It is reflexive,
`(genl subtimeOf partOf)` and `(genl subintervalOf subtimeOf)` place it, a forward rule
makes a time that is part of a time a subtime of it, and a backward rule makes an instant
a time includes a subtime of it. `(meetFunctionOf
TimeIntersectionFn subtimeOf)` makes `TimeIntersectionFn` the meet over `subtimeOf`: an
`unreifiable_function` from two or more times to a time, with `timeIntersectionOf` as its
corresponding predicate at position 1. The meet's marks make it commutative, associative
and idempotent, and the canonical form drops an argument that `subtimeOf`'s or
`subintervalOf`'s comparator places above another, so `(TimeIntersectionFn (YearFn 2000)
(MonthFn 2000 1))` is stored as `(MonthFn 2000 1)`
([canonicalization.md](canonicalization.md)). Two times that share no time have no
intersection: `assert`, `assert-inert` and `check` refuse an application of a meet over a
time order as `:not-well-formed` when the calendar shows two of its arguments disjoint
(`checks/empty-meet-problem`, `datetime/disjoint?`), in the sentence or in the context slot
after a slice of a slice folds. Named times are not refused. Backward rules make an
application of two times a `subtimeOf` each argument when both are believed times, and a `subintervalOf` each when both are believed
`time_interval`s. The order over time points links the intersection's start at or after
each argument's start and its end at or before each argument's end (below), so the slice
at an intersection is ordered under the slice at each argument.

`cxMonadOf` and `cxTimeOf` state the slice's two parts: a slice has the monad of the
context it slices, and a slice covers its own time. `(contextArgFold CxTimeFn 1
TimeIntersectionFn)` folds a slice of a slice into one slice before the slot reifies: a
slice written with the inner slice's `cx/` constant, `(CxTimeFn S B)` where `S` names
`(CxTimeFn CxStory A)`, and one spelled with `CxTimeFn` twice both reify as `(CxTimeFn
CxStory (TimeIntersectionFn A B))`, one `cx/` constant whose monad is `CxStory` and whose
time is the intersection ([context-nat.md](context-nat.md#a-slice-of-a-slice-folds-by-declaration)).
`(contextArgCalendarSpelling CxTimeFn 2)` respells the slice's time from its extent, so
`(DatetimeFn "2000-01")` and `(MonthFn 2000 1)`, or `(InstantFn 2000 1 1 0 0 0)` and
`(StartFn (MonthFn 2000 1))`, key one slice
([context-nat.md](context-nat.md#two-spellings-of-one-calendar-time-name-one-context)).

## Change over time: events, fluents, and inertia

`CxChange` is a simple event calculus, shipped as a **middle theory**: rules over vocabulary
`time.txt` declares, read and edited like the rest of the ontology. A theory the KB states
in its own representation is not a subsystem, so it is documented here.

A narrative states four things and nothing else:

```clojure
(happens CatFallsAsleep ThreeOClock)                      ; an event, at a moment
(initiates CatFallsAsleep (AsleepFn Whiskers) ThreeOClock) ; what it starts
(terminates CatWakes (AsleepFn Whiskers) FiveOClock)       ; what it stops
(initially (IndoorsFn Whiskers))                           ; what was already the case
```

Two questions follow, and neither is ever stated. `(clipped T1 F T2)` asks whether `F` was
ended between the two moments, and `(clippedBefore F T)` whether a fluent that held from
the outset was ended before `T`. `(holdsAt F T)` asks whether `F` is the case at `T`, and
is **inertia**, one literal of negation as failure over a terminating event the KB does
not place outside the span:

```clojure
(set/backwardRule
  (implies (and (happens ?e ?t1) (initiates ?e ?f ?t1) (instantBefore ?t1 ?t2)
                (unknown (thereExists (?ender ?t)
                           (and (happens ?ender ?t) (terminates ?ender ?f ?t)
                                (unknown (instantAtOrBefore ?t ?t1))
                                (unknown (equals ?t ?t2)) (unknown (instantBefore ?t2 ?t))
                                (unknown (instantNotBefore ?t ?t2))))))
           (holdsAt ?f ?t2)))
```

A second `holdsAt` rule reads `initially` and the same test with no lower moment, with
`(time_point ?t2)` as the generator that binds the moment before the `unknown` runs. So the cat is asleep at four
because something put it to sleep at three and nothing woke it in between, and it is not
asleep at six because something did.

A terminator blocks inertia unless the KB places it at or before the start or at or after
the asked moment. `instantAtOrBefore` places the terminator at or before the start. The default
registry answers `instantAtOrBefore` of the start's own moment, of a stated or transitive
`instantBefore`, of an `instantNotAfter` and of an `instantEqual`, through the `reflexive`
and `transitive` declarations and the three `genl` edges of `instantAtOrBefore`. Three readings place it at or after the asked
moment: `equals` proves its moment the asked moment, a stated or transitive `instantBefore`
orders it, or `instantNotBefore` does. The default registry answers `instantNotAfter` and
`instantNotBefore` where stated, and `:point` answers them from the whole order. A terminator the KB does not order against the span
therefore blocks it, an `indeterminate_term` moment included, and a fluent ended at a
moment no order places is not known to hold
([defenses.md](defenses.md#a-terminator-blocks-inertia-unless-the-kb-places-it-outside-the-span)).

**A fluent is a term, not a sentence.** `(AsleepFn Whiskers)` is a reified NAT, one
constant per subject, the bounded shape [nat.md](nat.md) reserves `reifiable_function` for,
so `holdsAt` is an ordinary binary predicate over two terms
([defenses.md](defenses.md#a-fluent-is-a-term-not-a-quoted-sentence)).

### The two directions

`clipped` and `clippedBefore` chain **forward**: each is a stored fact recording why
inertia stopped, and its extent is bounded by the terminating events times the instant
pairs the narrative wrote down. Inertia does not read them. Its `unknown` joins their
antecedents over the registry when the question is asked ([naf.md](naf.md#the-conjunction-is-joined-so-its-conjuncts-may-share-a-witness)),
because the moment asked about may be one no stored fact names, and a forward rule derives
nothing about such a moment
([defenses.md](defenses.md#inertia-joins-the-terminating-event-under-unknown-not-a-stored-clipped)).

`holdsAt` is **backward**. A fluent holds at every moment between its start and its end, so
forward chaining would store one fact per moment per fluent. Ask it with `query` / `prove`
rather than `ask`: level 6 is the registry and expands no rule, and `holdsAt` is a rule
([levels.md](levels.md)).

### Stratified, and admitted as written

Simple event calculus is **predicate-stratified**: `holdsAt` depends negatively on
`happens`, `terminates`, `equals`, `instantBefore`, `instantAtOrBefore` and `instantNotBefore`, and
through the `genl` edges of `instantAtOrBefore` on `instantNotAfter` and `instantEqual`. None of those depends on `holdsAt`. The assert-time
check is predicate-level ([exceptions.md](exceptions.md), "Stratification"), so it admits
the theory as written, and a cycle through negation would have been refused.

Inertia is **undercutting**, like an `exceptWhen` and unlike a defeat: a clipped fluent has
no conclusion for the KB to arbitrate. So an event heard of *later* that terminates a
fluent takes the answer back, and retracting that event gives it again.

### A narrative stated in a slice

`time.txt` makes `happens`, `initiates`, `terminates` and `holdsAt` `eternal_predicate`s
([contexts.md](contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices)),
so a narrative stated in a time slice is copied into the slice's monad. Each of them
carries its own moment, and the slice that states one adds nothing to when it holds. A
narrative stated in `(CxTimeFn CxRealWorld (YearFn 2000))` therefore answers `holdsAt` from
the present slice and from the 2025 slice, which see `CxRealWorld` and not the 2000 slice,
since inertia's rules run in the asking context. A fact of the 2000 slice whose predicate
no membership makes eternal stays there
(`temporal_capability_test/a-fluent-started-in-a-past-slice-holds-at-w`).

### When an input and an output exist

Four forward rules in `CxChange` order an event's participants against the event, each
concluding a point relation over `(StartFn X)` and `(EndFn X)`:

| Antecedent | Conclusion |
|---|---|
| `(output ?e ?x)` | `?x` starts at or after `?e` starts and at or before `?e` ends |
| `(destroyedInput ?e ?x)` | `?x` ends at or after `?e` starts and at or before `?e` ends |
| `(input ?e ?x)` | `?x` starts at or before `?e` ends |
| `(preservedInput ?e ?x)` | `?x` ends after `?e` ends |

With `:point` registered, a stated order that contradicts a conclusion is a
`:qualitative-inconsistency`, and with `:includes-instant` registered `argue` answers
whether a participant exists at a moment (`input_output_timing_test`).

### Functionality at an instant

`functional` enforces at most one value over a predicate's **bare** literals. A value
carried as a fluent under `initiates` never becomes a bare literal, so that closure never
sees it: a service that provides one namespace at three o'clock and another at four is two
truthful snapshots, not a clash. `(functional_at_instant F)` states that `F` has at most one
value for one subject at a **single** instant.
`vaelii.core/functional-at-instant-violations` reads it on demand and reports a moment where
two values of one subject hold: a merge for two symbols, a contradiction for two numbers, the
split `functional` makes. It reports rather than merges, because whether two fluents overlap
at an instant follows from the clipping closure and is not known when a fluent is asserted,
the shape `specified-violations` uses. The candidate moments are the `time_point` members
`ask` answers in the context, the later moment of each `instantBefore` pair it answers
there, and the moment of each `happens` fact. An `(InstantFn …)` moment is no `time_point`
member, and with the calendar clock registered inertia holds a started fluent at every
moment the clock orders after its start. The audit asks only the moments the context names,
so two values that hold together only at moments no fact names are not reported. See
[equality.md](equality.md).

### How long a fluent has held: `holdsSince` and `holdsFor`

`holdsAt` asks about one moment. "How long has the lamp been lit" compares the present with
the moment the stretch began, so CxChange answers it over reified events
([oe-principles.md](oe-principles.md#events-for-comparisons-across-time)). A stretch's open
end is the fluent's **observation watermark**, never the present. `(observedThrough F M)`
states that every event initiating or terminating `F` is stated up to the latest known
lower bound on the moment `M`. A clock reading `(instantNotBefore M T)` is such a bound,
and `tightestStartBoundOf` reads the latest one:

```clojure
(observedThrough LampLit LampObservedUntil)
(happens SwitchOn (InstantFn 2026 1 1 0 0 0))
(initiates SwitchOn LampLit (InstantFn 2026 1 1 0 0 0))
(instantNotBefore LampObservedUntil (InstantFn 2026 1 11 0 0 0))   ; a reading
```

`(holdsSince LampLit (InstantFn 2026 1 1 0 0 0))` and `(holdsFor LampLit (QuantityFn 10 Day))`
follow. Three backward rules derive them:

| Conclusion | From |
|---|---|
| `(holdsSinceThrough F S W)` | an initiation of `F` at `S`, a watermark `W` of `F` at or after `S`, and no terminator of `F` the KB fails to place at or before `S` or after `W` |
| `(holdsSince F S)` | `(holdsSinceThrough F S W)` for some `W` |
| `(holdsFor F D)` | `(holdsSinceThrough F S W)` and a `temporalDistance` from `S` to `W` of at least `D` |

The terminator test is inertia's, closed at the watermark. A terminator at the watermark
ends the stretch, and a later initiation starts a new one. Past the watermark a missing
terminator means "not observed yet", not "observed none", so a stretch is measured to the
watermark and never past it. A fluent that no `observedThrough` fact names has no stretch.

A fluent observed through two moments has a watermark from each. `holdsFor` reads the
watermark that `holdsSinceThrough` bound, so a stretch's length is measured to a watermark
the stretch reaches. A lamp on from 1 January and off on 7 January, with watermarks on 5 and
11 January, holds for 4 days and not 10
(`holds_since_test/a-stretch-is-measured-to-the-watermark-that-proves-it`).

The rules depend negatively on `happens`, `terminates`, `instantBefore` and
`instantAtOrBefore`. Through the `genl` edges of `instantAtOrBefore` they depend negatively
on `instantNotAfter` and `instantEqual`, and through the `reflexive` declaration of
`instantAtOrBefore` on `equals`
([exceptions.md](exceptions.md#the-graph)). A rule concluding `terminates`, or a forward
rule concluding `equals`, from `holdsSince`, `holdsFor` or `holdsSinceThrough` closes a
cycle through negation, and `assert` refuses it as `:not-stratified`
(`holds_since_test/an-equality-derived-from-a-stretch-is-refused`).

With the cost planner on, the three rules answer nothing. The planner answers no rows for
a join of a stored literal and a prover-answered literal that reads the stored literal's
binding, and `holdsSinceThrough`'s rule joins `observedThrough` with `tightestStartBoundOf`
that way. In written order the join answers. The rules keep their natural form
([oe-principles.md](oe-principles.md#ontology-over-quirk)), and `holds_since_test` binds the
planner off.

### Membership fluents

A type membership can be carried as a fluent instead of a plain membership in a context.
`(f subject type)` of a binary fluent function `f` is the state in which `subject` is an
instance of `type`: an event `initiates` it, another `terminates` it, and `holdsAt`
answers whether it holds at a moment. The audit reads any binary fluent function `f` with
a filler `(f subject value)` believed in `context` as a candidate. Only the separation
test decides which pairs of values are reported, so a function whose values no declaration
separates produces no finding.

`vaelii.core/membership-fluent-violations kb f context` audits one such function and
returns a set of maps `{:function f :subject s :instant t :types #{a b} :kind k}`. Each
map is one moment `t` at which one subject `s` holds both `(f s a)` and `(f s b)` and a
declaration `context` reads separates the two types. The candidate subjects, types and
fluent terms are the fillers `initiates` and `initially` state in `context`. The
candidate moments are the `time_point` members, the later moment of each `instantBefore`
pair and the moment of each `happens` fact, the three reads
`functional-at-instant-violations` makes. The audit asks only the moments the context
names, so two values that hold together only at moments no fact names are not reported.
`:kind` is `:disjoint` when a `disjoint`, `disjoint_metatype`, `sibling_disjoint`,
`partition` or `separating` declaration separates the two types, and `:diachronic` when
only a `diachronicallyDisjoint` declaration does. A `disjoint_metatype` whose members are
time-varying has the same shape: the members of `stuff_type_by_state_of_matter` are
`solid`, `liquid`, `gas` and `plasma`, and a portion of stuff is solid at one moment and
liquid at the next. A portion of stuff holds one at each, and both at once only where the
two membership fluents overlap.
`vaelii.core/all-membership-fluent-violations kb context` audits every binary fluent
function with a filler believed in `context`, as `{f #{violation…} …}`.

The audit never refuses a write at `assert`: a membership fluent is a fluent, and
whether two of them overlap at a moment follows from `initiates`, `terminates` and the
clipping closure. Each violation is filed in the `violations` ledger under
`:membership-fluent` unless an equal entry stands there. `kb-integrity`'s
`:membership-fluent` pass reports the same violations without filing them
([integrity.md](integrity.md)). A plain membership `(type x)` is placed by the membership
family and `checks/disjoint-problems` instead: a `diachronicallyDisjoint` pair clashes
there only where the memberships' contexts cover times that meet.

### What `clipped` can see

A forward join over an antecedent on a transitive predicate reads the closure as well as
the stored edges ([taxonomy.md](taxonomy.md), [inference.md](inference.md)). So a
narrative writes down the consecutive links and `clipped` sees the order they imply: three
o'clock before six follows from three-before-four, four-before-five and five-before-six,
and the derived `clipped` rests on those three edges.

An ordering **no stored edge carries** reaches `clipped` only through the point prover. The
walk crosses believed stored `instantBefore` edges and the spellings `genl` and `inverse`
make equivalent. With `:point` registered, the prover answers the join's `instantBefore`
antecedent from the network with support, so `clipped` fires through an `instantEqual`
(`temporal_capability_test/clipped-reads-an-order-the-point-prover-entails-once-it-is-registered`).
Without it, a pair the network narrowed to `:before` reaches no rule.

A calendar moment is ordered by the clock. A narrative may be written at computed
instants: `(happens RexSleeps (InstantFn 2000 1 15 15 0 0))` is an ordinary `happens`,
`(InstantFn …)` being a `time_point`. The clock estimates an `instantBefore` with an open
end at `provers/deferred-est`, so inertia's rule body and its `unknown`'s join each run it
after the `happens` that binds it ([naf.md](naf.md#the-conjunction-is-joined-so-its-conjuncts-may-share-a-witness)).
So `holdsAt` answers off the clock's order, and a fluent stops at an event the clock
orders between its start and the moment asked about
(`calendar_test/inertia-over-computed-moments-reads-the-clocks-order`). `clipped`'s
forward join reaches `instantBefore` with one end open, where the clock answers nothing,
so it stores no reason until the narrative states the links. Stating them stores `clipped`
and moves no answer.

An event happens at a **moment**, so a calendar term is not one: `(happens E (DayFn 2000 1
15))` is refused by the argument check, a day being a `time_interval` and `happens`' second
argument a `time_point`. `(happens E (InstantFn 2000 1 15 0 0 0))` is the moment that day
begins, and `(startOf (DayFn 2000 1 15) ?i)` names it.

### Two readings of one cat

`CxBiology` says an animal is awake unless it is known to be asleep, a default with an
exception and no notion of time. The same cat's afternoon written as events and fluents
answers *when*. Neither derives the other. `weightOf` and `heightOf` are `functional` in
`measure.txt` and say nothing about when; a fluent is what a time-varying weight would
take.

## Where the layers meet

`(startOf I P)` and `(endOf I P)` name an interval's two bounding instants. They let a
metric constraint stated over instants narrow an Allen relation between intervals, and let
`overlapDuration` compute a real overlap instead of a bound. [stp.md](stp.md) documents that
boundary, which runs one way: metric narrows qualitative.

The interval algebra declares the metric narrowing as its calculus's second reader
([qcn.md](qcn.md), "A network can have a second reader"), so a KB that writes down two
meetings' endpoints and the gap between them answers `(before Standup Review)` with no
interval relation stated, and a forward rule resting on that answer is withdrawn when any
fact behind it is retracted. The interval algebra takes a second narrowing from the point
network ([The points of a temporal thing](#the-points-of-a-temporal-thing)), and the point
network takes one from its own node terms; the other four calculi read stored facts alone.

### The calendar clock

For a **calendar** term the endpoints come from arithmetic: `(YearFn 2000)` says which year
it is, and a year has a first moment whatever anybody wrote down. `vaelii.impl.calendar` is
the prover that reads them, registered by name (`add-reasoner kb :calendar`) and answering
three families, and the negation of an instant ordering or an interval relation between two
terms it reads:

```clojure
(startOf (YearFn 2000) ?i)      ; ?i = (InstantFn 2000 1 1 0 0 0)
(endOf   (YearFn 2000) ?i)      ; ?i = (InstantFn 2001 1 1 0 0 0)
(instantBefore (InstantFn 1999 6 1 0 0 0) (InstantFn 2000 1 1 0 0 0))
(during (MonthFn 2000 3) (YearFn 2000))
```

**A moment is `(InstantFn Y M D h m s)` — six integer fields, always.** It is a
`time_point` where the calendar constructors are `time_interval`s, declared in `time.txt`
and `unreifiable_function` so the ordering reads its fields. Every moment on a whole
second has exactly one `InstantFn` term
([defenses.md](defenses.md#a-moment-is-six-integers-not-a-full-precision-datetimefn)), and a
moment between two seconds has none: it is a point of a sub-second term (below).

**The convention is half-open, `[start, end)`.** A term's end is the *first* moment of
the next term at the same precision, so the end of 1999 and the start of 2000 are the same
term
([defenses.md](defenses.md#a-calendar-term-ends-where-the-next-one-starts)):

```clojure
(endOf   (YearFn 1999) ?i)      ; ?i = (InstantFn 2000 1 1 0 0 0)
(startOf (YearFn 2000) ?i)      ; ?i = (InstantFn 2000 1 1 0 0 0)   — the same term
```

So **consecutive calendar terms `meet`, they are not `before`.** Allen's `before` is strict
and requires a gap, and there is no gap between 1999 and 2000. `precedes` is the ordering
"1999 comes before 2000" means.

| Goal | Holds | Why |
|------|-------|-----|
| `(meets (YearFn 1999) (YearFn 2000))` | yes | 1999's end *is* 2000's start |
| `(precedes (YearFn 1999) (YearFn 2000))` | yes | `precedes` is before-or-meets |
| `(before (YearFn 1999) (YearFn 2000))` | **no** | no gap |
| `(before (YearFn 1999) (YearFn 2001))` | yes | 2000 is the gap |
| `(during (MonthFn 2000 3) (YearFn 2000))` | yes | March sits inside with room either side |
| `(starts (MonthFn 2000 1) (YearFn 2000))` | yes | same start, earlier end |
| `(finishes (MonthFn 2000 12) (YearFn 2000))` | yes | same end, later start |
| `(subintervalOf (MonthFn 2000 1) (YearFn 2000))` | yes | the disjunction over all three |
| `(intervalEqual (MonthFn 2000 1) (DatetimeFn "2000-01"))` | yes | one interval, two spellings |

**The relation is read from the fields, not through the endpoints.** Two calendar terms'
bounds fix which of the thirteen holds, so `calendar/relation` classifies it with four
comparisons of two seven-field vectors, the last nanoseconds, and builds no network.
Between two calendar terms two of the thirteen never come out: calendar terms are aligned,
so two of them nest, coincide, touch or are disjoint, and neither `overlaps` nor
`overlappedBy` holds between a year, a month and a day. A range is not aligned, so `overlaps` holds between January through June
and April through September.

**A fractional second names an interval shorter than a second.** `(DatetimeFn
"2000-01-15T13:00:00.123")` is the millisecond that begins 123 ms into the second
13:00:00. A fraction of k digits, from 1 to 9, names an interval of 10^-k s, so `.12` is ten
milliseconds and `.120` is one. The string takes the zero-padded spelling alone, the year
four digits and every later field two, so each sub-second interval has one string. Each
digit is one more field, so field nesting orders a fraction as it orders the coarser units:
the millisecond is `during` its second and its ten milliseconds, and it `meets` `.124`.
`InstantFn` names a whole second, so the clock answers no `startOf` or `endOf` for a
sub-second term, `.0` included. Its `StartFn` and `EndFn` are moments of the point network,
ordered by their fields against every other calendar moment in no zone, so `(StartFn
(DatetimeFn "2000-01-15T13:00:00.123"))` is before `(StartFn (DatetimeFn
"2000-01-15T13:00:00.124"))`. The metric network places no moment between two seconds
([stp.md](stp.md#calendar-moments)).

**A named interval is read through its stated bounds.** For an interval relation with a
named interval on either side, the clock reads the believed `startOf` and `endOf` facts
visible in the goal's context, one `InstantFn` moment each (`stp/endpoints-with-support`),
and classifies the relation from those fields as it does for two terms. So an interval
stated to run from `(InstantFn 2000 1 1 0 0 0)` to `(InstantFn 2000 7 1 0 0 0)` `overlaps`
one stated to run from April to October, with no relation between the two stated. A named
interval with two stated starts, or with a start not before its end, has no extent here.
The clock answers the negation of an interval relation only between two terms.

**Answered, never stored.** No sentex, no handle, no justification, no minted constant: a
computed endpoint is not a belief and leaves no orphan for the NAT sweep ([nat.md](nat.md)).
The prover implements `SupportingProver`. Its answer rests on the `(transitive
instantBefore)` declaration its scoping reads (below), and an answer read through a named
interval's stated bounds rests on those `startOf` and `endOf` facts too
([inference.md](inference.md), "What a computed answer rests on"). So a forward rule fires
on a clock answer, and its firing names those handles.

**Cost, and what it claims.** `:lookup`: a bounded ground computation on at most fifteen
integers per term, with no closure and no network. A pair of terms reads no index, and a
named interval adds one visible-match read per stated bound. `est-bindings` is 1: a
check has the one empty solution or none, and an endpoint is a function of its interval.
An instant ordering or interval relation with a variable beside a term of its kind, an
interval relation with one beside a named interval, or an endpoint goal whose term slot is
a variable and whose answer slot is a variable or an instant, is applicable at
`provers/deferred-est` and answers nothing, so a conjunction or a forward rule binds the
variable first: `[(holiday ?m) (during ?m (YearFn 2000))]` runs `holiday` first, and a
rule arriving after its facts joins the same way
(`calendar_test/a-rule-over-stated-bounds-fires-after-its-binder-in-any-order`,
`calendar_test/an-open-endpoint-goal-waits-for-the-literal-that-binds-its-term`).
`completeness` is **50**. A KB may state `startOf` facts about a calendar term or interval
relations between two of them, and the calculus provers entail more from those than the
fields say, so the registry unions this prover in cheapest-first:

```clojure
(v/assert kb '(startOf (YearFn 2000) MillenniumMidnight) 'CxUniverse)
(v/ask kb '(startOf (YearFn 2000) ?i) 'CxUniverse)
;; => ({?i MillenniumMidnight} {?i (InstantFn 2000 1 1 0 0 0)})
```

The guard in the other direction is `provers/shadowing-channels`' **`:calendar`** channel:
a term's field structure is a source no fact-reading prover has, so a goal naming a
calendar term moves the interval or point calculus off the sole-prover path and into the
union, however complete it claims to be over the network it reads
([inference.md](inference.md), "Running alone takes two conditions"). `query-plan` shows it
as `:guarded-by #{:calendar}`.

**Scoping** is one cached, belief-following taxonomy read, taken only after the goal's own
structural test has passed: `(transitive instantBefore)` is `time.txt`'s declaration and
nothing else states it, so the clock answers exactly where the vocabulary its goals are
written in can be seen.

**It agrees with the context ordering.** [context-nat.md](context-nat.md) orders
time-keyed **contexts** by field nesting; the clock answers **sentences** about the terms.
`datetime/subinterval?` holds of `a` and `b` exactly when the Allen relation between them
is one of `subintervalOf`'s four, because `b`'s fields being a prefix of `a`'s is the same
claim as `a`'s bounds lying inside `b`'s. For a range the comparator tests that bound
containment directly. The context producer never asks the clock, the
clock never materializes a `genlCx` edge, and the two share the field reader in
`vaelii.impl.datetime`.

#### What the clock does not reach

- **Both terms must be bound.** An open variable on either side of an interval relation or
  an instant ordering would ask the clock to enumerate the calendar, so the clock answers
  nothing for it and reports `deferred-est` (above), as the point algebra answers nothing
  for a pair of open variables. The one
  variable it binds is a `startOf` / `endOf` **result**, which is a function of the
  interval. Enumerating the calendar terms a KB happens to mention instead would make the
  relation between two calendar terms a function of the store.
- **A transitive walk with both ends open answers nothing**, and an open literal no term
  of its kind sits beside is not deferred: `(during ?a ?b)` is costed by the stored facts
  it matches.
- **With the interval calculus registered, a relation between two named intervals is the
  calculus's alone.** The Allen calculus claims completeness over its literals, and the
  `:calendar` channel tests the goal's arguments for calendar terms, which a named interval
  is not. So with `:allen` beside `:calendar`, `(overlaps JanJun AprSep)` over two
  intervals with stated `InstantFn` bounds answers what the interval network entails, and
  that network reads a stated bound only when it is a named moment a point fact names. A
  ground goal reads its own two intervals' stated bounds besides ("A ground query reads its
  own pair", above); an open goal and a forward rule's join read the network alone.
- **Three edges of the calendar itself.** A term whose end would leave the four-digit year
  has no endpoints, so `(endOf (YearFn 9999) ?i)` answers nothing. A date the calendar does
  not have is stricter here than in the containment reader, which bounds a day at 31
  whatever the month: `(DayFn 2000 2 30)` nests inside February by fields and has no
  endpoints. Leap seconds are not represented: a minute is sixty seconds.

### Absolute time: UTC offsets and named zones

A `DatetimeFn` string with a time may end in a UTC offset, `Z` or `±hh:mm`, so
`(DatetimeFn "2000-01-15T13:00-07:00")` is the minute that begins at 20:00 UTC and is the
interval `(DatetimeFn "2000-01-16T01:30+05:30")` names. `(ZonedDatetimeFn
"2000-03-26T02:30" "Europe/London")` writes a wall-clock time in a named zone, whose second
argument is a `timezone`, an IANA identifier string. `datetime/utc-extent` reads either
form, and a range of two such strings, to its half-open UTC bounds, taking a named zone's
offset at each bound from the zone's `java.time` rules.

- **Two frames.** A term with no offset is wall-clock time in no zone. The calendar
  prover, the point network's calendar moments and the context ordering relate it only to
  another term in no zone, and an absolute term only to another absolute one
  (`datetime/paired-extents`). So whether `(DatetimeFn "1999-12-31T21-08:00")` lies inside
  `(DatetimeFn "2000-01-01")` is unknown, and the day is not read as UTC.
- **No endpoint terms.** An `InstantFn` moment is in no zone, so the clock answers no
  `startOf` or `endOf` for an absolute term. Its `StartFn` and `EndFn` are moments of the
  point network, ordered against the points of other absolute terms.
- **A term inside a skipped or repeated hour names no interval.** London's clocks skip
  01:30 on 26 March 2000 and repeat 01:30 on 29 October 2000, so neither `ZonedDatetimeFn`
  term relates to anything. Written with its offset as a `DatetimeFn` string, each
  occurrence of the repeated time is an interval. A term that starts or ends on a clock
  change spans the instants the zone's clock reads inside it: São Paulo's clocks went from
  00:00 to 01:00 on 4 November 2018, so that day is 23 hours from 03:00 UTC, and from 24:00
  back to 23:00 on 16 February 2019, so that day is 25 hours. An identifier the zone
  database does not hold names no interval either.
- A fractional second reads as it does in no zone, so `(DatetimeFn
  "2000-01-15T13:00:00.5Z")` is the half second that begins at 13:00:00 UTC.
