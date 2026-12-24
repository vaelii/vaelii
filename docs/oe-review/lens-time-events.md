# oe-review lens: Time and events

- **Covers:** the time-events lens: where each fact's time comes from and how events are reified and dated, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know the time vocabulary from [time.md](../time.md).

- **Scope:** where each fact's time comes from, how events are reified and dated, and how the time vocabulary is used.
- **Principles:** 12: P38, P56, R10, D02, T1, T2, T3, T4, T5, T6, T7, X2.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P38: event arg1

Source: [`docs/oe-principles.md` § event arg1](../oe-principles.md#event-arg1).

> *The Davidsonian convention: the event goes in argument 1*
>
> Any relation of arity 2 or more that takes an event takes it as argument 1.
>
> **Audit:** for every relation with an argument typed `event` (or a spec of it), the event is argument 1.
>
> **Example:** `(output ?event ?thing)`, not `(productOf ?thing ?event)`. `doneBy ?event ?doer` follows the same convention.

### P56: events for comparisons across time

Source: [`docs/oe-principles.md` § events for comparisons across time](../oe-principles.md#events-for-comparisons-across-time).

> *Reify events when a rule compares one time with another*
>
> A rule whose literals all hold at one time needs no reified event. State its facts in time slices, and the engine intersects the slices: the conclusion holds wherever every literal holds. The common case, such as one fact that holds while another holds, gets its time for free.
>
> A rule that compares one time with another needs reified events. "How long since" and "whether anything happened in between" are comparisons of this kind. A time-dependent predicate takes its time from the context, and a rule is refused `ist` in every position ([contexts.md](../contexts.md#ist-find-or-create-in-a-context)). So a rule over context slices has no way to name the earlier slice. Reified events give the times through `happens`, and CxChange fluents carry what holds between them.
>
> **Example:** "the count has run for at least N days" compares the present with the moment the count started. The rule reads `(holdsAt (RunFn ?service ?start) ?now)` and `(happens ?start ?began)`, and measures from `?began` to `?now`. Written over slices alone, the rule would need the slice in which the run began, and no rule can name it.
>
> **Audit:** for every new rule, ask whether its conclusion at a time depends only on facts at that same time. If it does, state the rule without events. If it depends on an earlier time, state it over reified events and CxChange fluents.

### R10: A time-dependent predicate takes its time from the context, unless the predicate declares a `temporalIndexArg`.

Source: [README.md](README.md#rules), rule R10.

> A time-dependent predicate takes its time from the context, unless the predicate declares a `temporalIndexArg`.

### D02: defence: An event is temporal, and has no place as such

Source: [`docs/oe-defenses.md` § An event is temporal, and has no place as such](../oe-defenses.md#an-event-is-temporal-and-has-no-place-as-such).

> **Alternative:** `(genl event spatiotemporal)`: every event happens somewhere and somewhen.
>
> **Instead:** `event` is temporal, through `(genl situation temporal)` in `core.txt`, and the KB states no place for an event as such.
>
> **Why:** some events have a time and no place. A contract expiring, a debt falling due and a term of office ending each happen at a time and nowhere in particular, and each can cause things. Requiring a place would either exclude them from `event` or force an invented location.

### T1: time.md: The interval algebra; the thirteen base relations; the composition table; the point algebra

Source: [`docs/time.md` § The interval algebra (`vaelii.impl.interval`)](../time.md#the-interval-algebra-vaeliiimplinterval); [`docs/time.md` § The thirteen base relations](../time.md#the-thirteen-base-relations); [`docs/time.md` § The composition table, and why it is checked](../time.md#the-composition-table-and-why-it-is-checked); [`docs/time.md` § Reading the KB, and reading an answer back](../time.md#reading-the-kb-and-reading-an-answer-back); [`docs/time.md` § The point algebra (`vaelii.impl.point`)](../time.md#the-point-algebra-vaeliiimplpoint).

> The interval relations are declared `(arg …
> temporal)` and the instant relations `(arg … time_point)`. `time_point` and
> `time_interval` partition `uninterrupted_time`, which sits under `time` and so under
> `temporal`, so `startOf` and `endOf` relate the two units by declaration. A temporal
> relation between two predicates is refused rather than stored.

> `intervalEqual` is not spelled `equals`, because two distinct meetings can run
> start to finish together without being one meeting: the claim is about extent in time and
> must not reach the equality closure.

> `precedes` is the ordering that does not care whether the two touch, which is what people
> usually mean by "before".

### T2: time.md: The points of a temporal thing

Source: [`docs/time.md` § The points of a temporal thing](../time.md#the-points-of-a-temporal-thing).

> The four bounds are for a start or an end known only to lie in a range — "he became
> president sometime in 2008" — and for a thing with no sharp boundary, a period like the
> Renaissance. A bound is a point of the thing, not a reading of what is known about it, so a
> fact can relate one thing's bound to another thing's point

> **Facts are instant relations over the points.** `(instantBefore (EndFn Trick1) (StartFn
> Trick2))` is an ordinary fact the point network reads, with the point term as a node.
> Nothing is minted and nothing is stored beyond what was stated.

### T3: time.md: The time a thing occupies

Source: [`docs/time.md` § The time a thing occupies](../time.md#the-time-a-thing-occupies).

> `(TimeOfFn X)` names the time X occupies: the moment or the stretches of time over which X
> exists, holds or happens. It is a `time`, and a `reifiable_function` with one value per
> temporal thing. `timeOf` is its corresponding predicate, so `(timeOf X T)` and
> `(TimeOfFn X)` name one time. A time is its own time: a rule in `time.txt` concludes
> `(timeOf T T)` of every `time` T, so `(TimeOfFn T)` is T. A context covers a time, and the
> author states it with `(cxTimeOf C T)`. `cxTimeOf` and `CxTimeOfFn` are the corresponding
> predicate and function, so a constant context carries a time without a `CxTimeFn`
> spelling. `timeOf` stays the predicate for the other temporal things; a context is not a
> `timeOf` subject.

> A thing's existence is stated by `startDate` and `endDate`: `(startDate X T)` says X began
> to exist within T, and `(endDate X T)` says X ceased to exist within T. `birthDate` is a
> spec of `startDate`, so an organism's birth answers a `startDate` goal. The two facts
> bound X's existence to the interval from the start of the `startDate` to the end of the
> `endDate`, open at the end when no `endDate` is stated. No rule concludes `timeOf` from
> the two bounds, because `timeOf` is functional and no constructor names the interval
> between two instants.

> A relation of arity two or more states each position whose argument's existence
> bounds a tuple with `existenceBoundedInArg`; a symmetric relation states both positions.
> The state-bounded case is separate: `alive` and `marriedTo` are `time_varying_relation`,
> and their bound is the state's extent, not an argument's existence.

### T4: time.md: Naming an interval: the calendar constructors

Source: [`docs/time.md` § Naming an interval: the calendar constructors](../time.md#naming-an-interval-the-calendar-constructors).

> A **range** that no calendar unit names, such as January through June 2000, is
> `(DatetimeRangeFn "2000-01" "2000-06")`: two reduced-precision ISO strings, beginning when
> the first one's interval begins and ending when the second one's ends.

> The time **before** and the time **after** a moment W are `(IntervalBeforeFn W)` and
> `(IntervalAfterFn W)`. Every interval includes its start and excludes its end

### T5: time.md: A context at a time: `CxTimeFn` and the monad

Source: [`docs/time.md` § A context at a time: `CxTimeFn` and the monad](../time.md#a-context-at-a-time-cxtimefn-and-the-monad).

> `(cxTimeOf CxRealWorld Forever)` makes CxRealWorld cover
> all time, so a fact of an existence-bounded predicate stated there is defeated, and a fact
> of the real world at a time goes in a slice of it

> The present of the real world is the slice `(CxTimeFn CxRealWorld (IntervalAfterFn W))`:
> every moment at or after the instant W. A fact stated in the present holds from W on. A
> clock reading states a lower bound on W, `(instantNotBefore W T)`, and a later reading
> states a later bound. `assert` and `check` refuse three shapes of fact as `:exact-present`

### T6: time.md: Change over time: events, fluents, and inertia

Source: [`docs/time.md` § Change over time: events, fluents, and inertia](../time.md#change-over-time-events-fluents-and-inertia).

> A narrative states four things and nothing else:
>
> ```clojure
> (happens CatFallsAsleep ThreeOClock)                      ; an event, at a moment
> (initiates CatFallsAsleep (AsleepFn Whiskers) ThreeOClock) ; what it starts
> (terminates CatWakes (AsleepFn Whiskers) FiveOClock)       ; what it stops
> (initially (IndoorsFn Whiskers))                           ; what was already the case
> ```

> Two questions follow, and neither is ever stated. `(clipped T1 F T2)` asks whether `F` was
> ended between the two moments, and `(clippedBefore F T)` whether a fluent that held from
> the outset was ended before `T`. `(holdsAt F T)` asks whether `F` is the case at `T`

> **A fluent is a term, not a sentence.** `(AsleepFn Whiskers)` is a reified NAT, one
> constant per subject, the bounded shape [nat.md](../nat.md) reserves `reifiable_function` for,
> so `holdsAt` is an ordinary binary predicate over two terms

> `time.txt` makes `happens`, `initiates`, `terminates` and `holdsAt` `eternal_predicate`s
> ([contexts.md](../contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices)),
> so a narrative stated in a time slice is copied into the slice's monad. Each of them
> carries its own moment, and the slice that states one adds nothing to when it holds.

> `functional` enforces at most one value over a predicate's **bare** literals. A value
> carried as a fluent under `initiates` never becomes a bare literal, so that closure never
> sees it: a service that provides one namespace at three o'clock and another at four is two
> truthful snapshots, not a clash. `(functional_at_instant F)` states that `F` has at most one
> value for one subject at a **single** instant.

> An event happens at a **moment**, so a calendar term is not one: `(happens E (DayFn 2000 1
> 15))` is refused by the argument check, a day being a `time_interval` and `happens`' second
> argument a `time_point`. `(happens E (InstantFn 2000 1 15 0 0 0))` is the moment that day
> begins, and `(startOf (DayFn 2000 1 15) ?i)` names it.

> `CxBiology` says an animal is awake unless it is known to be asleep, a default with an
> exception and no notion of time. The same cat's afternoon written as events and fluents
> answers *when*. Neither derives the other. `weightOf` and `heightOf` are `functional` in
> `measure.txt` and say nothing about when; a fluent is what a time-varying weight would
> take.

### T7: time.md: Where the layers meet: the calendar clock; absolute time

Source: [`docs/time.md` § Where the layers meet](../time.md#where-the-layers-meet).

> **A moment is `(InstantFn Y M D h m s)` — six integer fields, always.**

> **The convention is half-open, `[start, end)`.** A term's end is the *first* moment of
> the next term at the same precision, so the end of 1999 and the start of 2000 are the same
> term

> A term with no offset is wall-clock time in no zone.

### X2: contexts.md: The context topology: the time-from-context example

Source: [`docs/contexts.md` § The context topology](../contexts.md#the-context-topology).

> These GAFs take their time
> from the context, for example:

> ```clojure
> (ist (CxTimeFn CxDesk (InstantFn 2026 11 3 15 30 0))
>      (able ExamplePerson (ChannelViewFn (DiscordChannelFn "42"))))
> ```

> The instant states the permission observation's as-of time, not a persistence
> interval.

## Questions for the diff

1. For each new predicate, check every argument position for the time at which the fact holds (`?now`, `?at`, `?asOf`, a position typed `time`, `time_point` or `time_interval`). Such a position is a finding, unless the predicate declares `temporalIndexArg` for the position or belongs to the time vocabulary itself (`timeOf`, `startOf`, `endOf`, `happens`, `initiates`, `terminates`, `holdsAt`, the interval and instant relations).
2. For each time-varying fact, check that it is asserted in a time slice (`CxTimeFn`) or in the present slice, and that its predicate is a `time_varying_relation`.
3. For each relation that takes a situation, a happening or an event, check that the event is argument 1. The KB types the participant relations' argument 1 `happening`, a `genl` of `event`, so the check covers `situation`, `happening`, `event` and their specs.
4. For each dated happening, check that `happens` takes a `time_point` (an `InstantFn` term) and not a calendar term.
5. For each value that changes over time, check that it is a fluent (`initiates`, `terminates`, `holdsAt`) and not a bare `functional` predicate with a time position.
6. Check that no fact or rule conclusion states `holdsAt` or `clipped`. A narrative states `happens`, `initiates`, `terminates` and `initially`.
7. For each present-tense fact, check for an exact present or an upper bound on the present's start.
8. For each calendar term, check six-integer `InstantFn` moments, half-open intervals, `precedes` for "before" between touching terms, and `intervalEqual` rather than `equals` for coinciding extents.
9. For each existence-bounded relation of arity 2 and up, check `existenceBoundedInArg` on every position whose argument's existence bounds the tuple.
10. For each relation the diff declares `time_invariant_relation` (bare, or wrapped in `set/monotonic`), try to name a real case where the relation's tuple stops holding, or starts holding, for its arguments while every argument still exists, because circumstances, plans, knowledge or other facts change. A time-invariant declaration holds of its arguments at every time they exist (README D12). A real case is a known counterexample: the declaration is false, and the relation is a `time_varying_relation` instead (vaelii [`docs/oe-principles.md` § room for theory revision](../oe-principles.md#room-for-theory-revision), P03). When no real case can be named, the declaration stands.
11. For each comment or definition that relates when two things hold, using wording such as "cannot hold unless", "holds while", "once", "after" or "until", check that the text says whether the second thing must hold at the same moment as the first, at some earlier moment, or over what interval. The two readings name different relations. For each property declaration or argument in the diff that rests on that relation's reading, such as `asymmetric`, `transitive`, or a claim that one side can hold while the other does not, name the reading the declaration or argument needs: the declaration or argument is sound on one reading and may fail on the other. An unstated reading is a finding of kind `question` (vaelii [`docs/oe-principles.md` § differentia from near-misses](../oe-principles.md#differentia-from-near-misses), P31).
12. For each new rule, ask whether its conclusion at a time depends only on facts that hold at that same time. A rule that compares one time with another, such as "how long since" or "whether anything happened in between", is a finding unless it reads reified events (`happens`) and CxChange fluents (`holdsAt`). A rule over time slices alone cannot name the earlier slice, because a rule is refused `ist` in every position ([`docs/oe-principles.md` § events for comparisons across time](../oe-principles.md#events-for-comparisons-across-time), P56).

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the context-indexed or Davidsonian form that replaces the violating sentence.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### TE1: a time argument on an ordinary predicate

Flag:

```clojure
(confabulationFreeFor ?server ?now ?minimum)
```

Argument 2 holds the time at which the fact holds, and the predicate declares no `temporalIndexArg`.

Pass, the Davidsonian form:

```clojure
(set/monotonic (instance_relation_predicate confabulationFreeFor))
(set/monotonic (time_varying_relation confabulationFreeFor))
(arg confabulationFreeFor 1 software_service)
(arg confabulationFreeFor 2 measure)
```

`(confabulationFreeFor ?service ?minimum)` is argued in the present slice `(CxTimeFn CxExampleDeployment (IntervalAfterFn ExamplePresentStart))`. Each moment the count starts or stops is a `happens` fact about a reified event.

### TE2: the event in the wrong argument

Flag:

```clojure
(productOf ?thing ?event)
```

Pass:

```clojure
(output ?event ?thing)
```

### TE3: a happening dated by a calendar term

Flag:

```clojure
(happens E1 (DayFn 2000 1 15))
```

Pass:

```clojure
(happens E1 (InstantFn 2000 1 15 0 0 0))
```

### TE4: a circumstantial relation declared time-invariant

Flag:

```clojure
(set/monotonic (time_invariant_relation requiresTask))
(arg requiresTask 1 task)
(arg requiresTask 2 task)
```

A project can drop a dependency when its plan changes, so `(requiresTask ?taskA ?taskB)` can stop holding while both tasks still exist. That is a real case, so `requiresTask` is a `time_varying_relation`.

Pass:

```clojure
(set/monotonic (time_invariant_relation biologicalMotherOf))
(arg biologicalMotherOf 1 organism)
(arg biologicalMotherOf 2 organism)
```

`(biologicalMotherOf ?mother ?offspring)` cannot stop holding, or start holding, while both organisms exist: no change of circumstances gives an organism another biological mother. No real case is found, so the declaration stands.

### TE5: an unstated temporal reading behind a property declaration

Flag:

```clojure
(comment enablesOutcome "(enablesOutcome ?condition ?outcome) means that ?outcome cannot hold unless ?condition holds.")
(asymmetric enablesOutcome)
```

The comment does not say whether `?condition` must hold at the same moment as `?outcome` or at some earlier moment. The `asymmetric` declaration is sound only on the earlier-moment reading, and the comment does not name that reading.

Pass:

```clojure
(comment enablesOutcome "(enablesOutcome ?condition ?outcome) means that ?condition holds at some moment before ?outcome first holds.")
(asymmetric enablesOutcome)
```

The comment names the reading the `asymmetric` declaration needs: `?condition` holds strictly before `?outcome`, so no pair satisfies the relation in both orders.

### TE6: a comparison across time without events

Flag:

```clojure
(set/backwardRule
 (implies (and (observedThrough ?service ?now)
               (countRunningSince ?service ?began)
               (temporalDistance ?began ?now ?elapsed)
               (quantityGreaterThanOrEqual ?elapsed ?minimum))
          (countRunFor ?service ?minimum)))
```

`countRunningSince` carries the start as a time argument on an ordinary predicate, so the rule compares the present with an earlier moment and has no event to measure from.

Pass:

```clojure
(set/backwardRule
 (implies (and (observedThrough ?service ?now)
               (holdsAt (RunFn ?service ?start) ?now)
               (happens ?start ?began)
               (temporalDistance ?began ?now ?elapsed)
               (quantityGreaterThanOrEqual ?elapsed ?minimum))
          (countRunFor ?service ?minimum)))
```

The run is a CxChange fluent started by the reified event `?start`, and `happens` gives the moment the measurement runs from.
