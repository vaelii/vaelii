# Changelog

Notable changes to `vaelii`, newest first. Versions follow
[semantic versioning](https://semver.org/spec/v2.0.0.html); pre-1.0, a **Breaking**
entry raises the minor. What each class means, and why a **Refusal** is patch-eligible,
is [CONTRIBUTING.md §3](CONTRIBUTING.md).

**Releases before 0.36.0 are summarized rather than reproduced.** Each one
keeps its title and its class census, and each one from 0.14.0 on keeps every
`*Breaks:*` token, so an upgrade across those releases is still a grep for the name you
call; 0.8.0 through 0.13.0 keep a subset. The full entry prose for a
released version is in this file's git history, at the tag of the release that shipped
it — `git show v0.16.0:CHANGELOG.md`.

## Unreleased

### Breaking: shipped ontology

- **Every situation can be a cause.** `core.txt` states `(genl situation causal)`. An
  event changes the state of what realizes it, and a static situation causes what it
  enables. So every situation, event included, reads `causal`, and the partition of
  `thing` into `causal` and `acausal` makes a situation stated `acausal` a clash.
  `causal_event` and `acausal_event` are retired. `travelling` (`abstract.txt`) is
  placed below `event`. `tool_receipt` (`CxTra.txt`) is placed below `information`, so
  it reads `acausal`: a receipt is the record an invocation produced, and two carriers
  of one receipt are one receipt.
  [taxonomy.md](docs/taxonomy.md#the-three-partitions-of-thing)
  *Migration:* replace `causal_event` with `event`. An `acausal_event` assertion is now a
  clash, and so is a situation stated `acausal`: state the event as an `event`, or state
  the abstract content it carries, such as `information`, as `acausal`.
  *Breaks:* `causal_event`, `acausal_event`, `situation`, `event`, `tool_receipt`

- **A pull request, a hosted repository, a Discord message and a communication channel
  are causal.** People act on each of them, and each stays one object while its content
  changes. `CxTra.txt` adds `hosted_object`, an object a computational system holds and
  serves, which people act on through it. It is placed below `causal`, `aspatial` and
  `intangible`, and stated disjoint from `situation`, `computational_system` and
  `organization`; `aspatial` keeps it apart from `person` and from `hollow`, which
  `abstract.txt` places below `spatiotemporal`. `(hostedBy ?object ?system)` relates a
  `hosted_object` to the `computational_system` that hosts it. `pull_request`,
  `forge_repository`, `discord_message` and `discord_channel` are placed below
  `hosted_object`, and the first three no longer below `digital_artifact`. So none of
  them, nor `open_pr`, `merged_pr`, `closed_pr`, `draft_pr` or `ready_pr`, reads
  `information` or `acausal`. `communication_channel` is placed below `causal` in place
  of `acausal`, and stated disjoint from `situation`, `computational_system` and
  `organization`: a mailing list or a telemetry link need not be hosted. The content
  each one holds stays information: a codebase is a `conceptual_work`, and a message's
  text is `information`. The partition of `thing` no longer separates these pairs.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* state the content as `information`. Relate the object to its content
  with `carries`. A query that read one of these kinds as `information` reads the
  content. Any of them stated `acausal` is now a clash, and so is a `hosted_object`
  stated `spatial`.
  *Breaks:* `pull_request`, `open_pr`, `merged_pr`, `closed_pr`, `draft_pr`, `ready_pr`,
  `forge_repository`, `discord_message`, `communication_channel`, `discord_channel`,
  `hosted_object`, `hostedBy`, `hollow`

- **A hosted media file is causal, and the picture it holds is information.** In
  `CxTra.txt`, `media_resource` is placed below `hosted_object` and no longer below
  `digital_artifact`. `image` and `video` are placed below `digital_artifact` and no
  longer below `media_resource`, so they stay `information` and `acausal`. A
  `media_resource` relates to the image or video it holds through `carries`. The first
  argument of `resourceUrl` stays `media_resource`.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* state a hosted file as a `media_resource` and its picture as an `image`
  or `video`. Relate the two with `carries`. An `image` or `video` with a `resourceUrl`
  is now a clash, and so is a `media_resource` stated `spatial`.
  *Breaks:* `media_resource`, `image`, `video`, `resourceUrl`, `hosted_object`

### Fix: inference

- **A backward proof answers no conclusion the forward chainer holds inert for an argument
  declaration.** A rule's conclusion is checked where it becomes ground in both engines, so
  a convicted answer is not produced and a rule above it reads no answer from it.
  ([#330](https://github.com/vaelii/vaelii/issues/330))
  [argtypes.md](docs/argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)

- **A preview that removes a supporter of a placed nogood leaves the KB at the same
  handles and reports the placed nogood's removal.** The placed `(contradicts …)` stays
  stored and goes OUT while the batch is in force, and the rollback's settle keeps it at
  its handle or drops it.
  [preview.md](docs/preview.md#what-the-rollback-restores-and-what-it-does-not)
  *Migration:* none.

### Fix: time

- **A conjunction whose open `startOf` or `endOf` goal waits for the literal that binds
  its calendar term answers with the planner on.** The calendar clock reports an endpoint
  goal whose term slot is a variable as applicable at `provers/deferred-est`, where the
  planner had costed it at the zero stored `startOf` facts and run it first.
  ([#324](https://github.com/vaelii/vaelii/issues/324))
  [time.md](docs/time.md#the-calendar-clock)

### Fix: argtypes

- **Under the constraint-only reading, a stored `(not (T x))` convicts an argument declared
  to be a `T`.** The premise sweep reports a premise whose argument's declared type a
  believed denial refutes, where the reading had convicted only by a taxonomy separation. A
  closed extent's negation as failure is not read, so a theory revision is still admitted.
  ([#306](https://github.com/vaelii/vaelii/issues/306))
  [argtypes.md](docs/argtypes.md#an-argument-constraint-derives-try-assert-refuses-a-separated-argument)

### Fix: generators

- **A forward rule that carries a generator's conclusion to a predicate the generator
  reads is an edge of the generator cycle check, so a generator looping through one is
  refused `:not-stratified`.** The walk reads the stored forward rules whose antecedents
  the conclusion unifies with and tests each consequent against the generator's read
  literals, where the check had followed only the `genl` and swap edges.
  ([#307](https://github.com/vaelii/vaelii/issues/307))
  [generators.md](docs/generators.md#what-is-refused)

- **A generator whose conclusion loops back through a symmetric predicate's mirror is
  refused `:not-stratified`.** The feed reads the conclusion at each argument arrangement
  its own predicate licences, so the mirrored reading meets the generator's typed read at
  the positions it arrives in, where the cut had tested only the written order.
  ([#308](https://github.com/vaelii/vaelii/issues/308))
  [generators.md](docs/generators.md#what-is-refused)

## 0.36.0 — 2026-12-01 — "Context time stated with `cxTimeOf` and an unstated time read as unknown, a time-varying fact refused at `Forever`, `(stored S)`, `(monotonic S)` and `(storedTupleLength P n)` query operators, sibling excepts read together, an `unbounded_arity` membership binding a relation's length, the handbook moving to its own repository"

| Area | Change |
|---|---|
| time and existence | `cxTimeOf` states a context's time and an unstated time reads unknown; a time-varying fact cannot hold at `Forever`; `CxRealWorld` states `Forever`; `startDate`, `endDate` and `existenceBoundedInArg`; an inferred `non_eternal_time_slice_context`; a result membership placed by the value's existence; an existence defeat and a read by time overlap |
| inference | `(stored S)`, `(monotonic S)`, `(proxy_term T)`, `(calculus_predicate P)` and `(storedTupleLength P n)`; a generator's commuting antecedent in canonical order; a split re-checks its class; a naming-dropped conclusion recorded as a refusal |
| shipped ontology | `CxTra` locates an alter where its plural system is; `measuresAgree` |
| belief | sibling excepts read together; an except-reading copy carries its justification's class; a void forced-monotonic firing stored and logged at `:debug`; `belief-status`'s `:withdrawn?` reads a `genlCx` edge |
| taxonomy | a defeated `siblingDisjointException` separates its pair; the edge witness names a believed supporter; an `unbounded_arity` membership binds a length; `exposed-clashes` below the exception |
| contexts | an `except` whose argument is not a `(sentexHandle H)` is refused; a context NAT pair of one function at two arities orders nothing |
| storage | the orphan sweep keeps a stated result membership; a retracted rule leaves the re-check index; the named-supporter family packed at layout 26; a mapped image released at `close!` |
| performance | `premise-strength`'s slot read takes the read lock |
| argtypes | a registered declaration functor is not a membership term |
| browser | the light theme draws each run of terms on a band; proof, radial and flank edge labels kept apart |
| tooling | `run` labels a `:no-choices` or `:no-backend` read as answered nothing; the suite runners print in the browser palette; lint rows name each check's scope |

Four entries are **Breaking** and one is a **Refusal**. Each carries its own
`*Migration:*` line, and the table indexes them by what a 0.35.0 caller changes.

| If your code… | Then |
|---|---|
| reads `(monad_context ?c)` or `(atemporal ?c)`, or relies on `time_slice_context` under `temporal` | read `(cxTimeOf ?c Forever)`; a context that covers all time states `(cxTimeOf C Forever)`; a query for `(atemporal ?c)` of a context reads nothing |
| relies on a membership in one of the eight classifier metatypes never losing a nogood | state `(forced_monotonic_predicate M)` in the KB's own context |
| states a fact of an existence-bounded predicate in `CxRealWorld` | state it in a time slice of `CxRealWorld`, such as `(CxTimeFn CxRealWorld (IntervalAfterFn W))` |
| states a positive fact of a `time_varying_relation` in a context that states `Forever` | state it in a slice of the context, or retract the `Forever` |
| writes `(except 212)`, `(except Fido)` or another bare-integer except | write `(except (sentexHandle H))`, `(v/sentex-handle h)` from Clojure; a stored bare-integer except hid nothing and can be retracted |

### Breaking: shipped ontology

- **A context's time is what it states, and an unstated time is unknown.** `cxTimeOf` is
  the one place a context's time lives: a stated time, a `CxTimeFn` slice's time met with
  the time the context it slices states, or no time when neither is stated. A context
  that states no time covers an unknown time, not `Forever`. `monad_context` is retired;
  `cxMonadOf`, `genlMonad` and `CxTimeOfFn` still name the root of a `CxTimeFn` chain.
  `time.txt` places `time_slice_context` under `temporal` and restores
  `non_eternal_time_slice_context` as its spec: a context whose `cxTimeOf` is a time other
  than `Forever`, or one holding an existence-bounded fact and stating no time. `core.txt`
  places `relation` below `logical` and no context there, so
  `(genl context logical)`, `(genl context nowhere_never)` and `(atemporal context)` no
  longer hold of any context. A `context` is aspatial, acausal and sempiternal, and is
  neither temporal nor atemporal.
  [time.md](docs/time.md#a-context-at-a-time-cxtimefn-and-the-monad)
  *Migration:* a query that read `(monad_context ?c)` reads `(cxTimeOf ?c Forever)`; a
  context that covers all time states `(cxTimeOf C Forever)`. A query that read
  `(atemporal ?c)` of a context reads nothing.
  *Breaks:* `monad_context`, `time_slice_context`, `cxTimeOf`, `logical`, `atemporal`

- **A time-varying fact cannot hold at `Forever`, and `try-assert` refuses a non-eternal
  fact there.** A positive literal of a `time_varying_relation` in a context that states
  `Forever` is defeated, as an existence-bounded one already was. `try-assert` refuses
  either into such a context; `assert` stores the fact and places the defeat, so the
  belief is the same whichever order the fact and the `Forever` arrive. A `result`
  declaration of a time-varying type places no membership in a `Forever` context.
  [time.md](docs/time.md#a-context-at-a-time-cxtimefn-and-the-monad)
  *Migration:* state the fact in a slice of the context, or retract the `Forever`.
  *Breaks:* a positive fact of a `time_varying_relation` stated in a `Forever` context

- **CxRealWorld states its time `Forever`.** `CxRealWorld.txt` states `(cxTimeOf
  CxRealWorld Forever)`, so CxRealWorld covers all time. A fact of an existence-bounded
  predicate stated there is defeated.
  [time.md](docs/time.md#a-context-at-a-time-cxtimefn-and-the-monad)
  *Migration:* state a fact of the real world at a time in a slice of CxRealWorld, such as
  the present, `(CxTimeFn CxRealWorld (IntervalAfterFn W))`.
  *Breaks:* `CxRealWorld`

- **Eight classifier metatypes are no longer forced-monotonic.** `folk_species`,
  `folk_biological_class`, `origin_type`, `spatiality_type`, `temporality_type`,
  `type_type_by_order`, `arity_type` and `arity_independent` carry no
  `forced_monotonic_predicate` declaration. A membership in one of them can lose a nogood,
  a denial of one is weighed against it by strength, and a rule concluding one from
  defeasible antecedents is not held void. On the shipped KB, belief changes only by the
  eight declarations.
  [nmtms.md](docs/nmtms.md#the-forced-monotonic-set)
  *Migration:* a KB that needs a membership in one of the eight never to lose states
  `(forced_monotonic_predicate M)` in its own context.
  *Breaks:* `folk_species`, `folk_biological_class`, `origin_type`, `spatiality_type`,
  `temporality_type`, `type_type_by_order`, `arity_type`, `arity_independent`

### Refusal: contexts

- **`assert` refuses an `except` whose argument is not a `(sentexHandle H)`.** `assert`
  stored `(except 212)` or `(except Fido)`, and `try-assert` stored it too where the KB
  holds no `(quotedArg except 1 sentex_handle_term)`. The stored except hid nothing: the
  except reads name their target only by `(sentexHandle H)`. `assert`, `try-assert` and
  `check` now refuse it as `:not-well-formed`.
  [contexts.md](docs/contexts.md#except-removing-belief-down-a-context-subtree)
  *Migration:* write `(except (sentexHandle H))`, `(except (v/sentex-handle h))` from
  Clojure; a stored bare-integer except hid nothing and can be retracted.
  *Breaks:* `(except <integer>)`, `:quoted-arg-type` on an `except`

### Additive: shipped ontology

- **A context states its time with `cxTimeOf`, and `CxTimeOfFn` reads it.**
  `time.txt` makes `cxTimeOf` assertible, and `ContextPartsProver` answers it from the
  believed `(cxTimeOf C T)` facts a reader sees and a slice's `natFormula` map time, met
  together. It answers no time when neither is stated. A written `(CxTimeOfFn C)` mints
  the application's constant; a named symbol time reaches that constant through the
  correspondence merge, and a calendar time does not.
  ([#317](https://github.com/vaelii/vaelii/issues/317))
  [time.md](docs/time.md#a-context-at-a-time-cxtimefn-and-the-monad)
  *Migration:* none.

- **A value's existence is stated by `startDate` and `endDate`, and a relation's bounding
  argument position by `existenceBoundedInArg`.** `time.txt` declares the two date
  predicates with `birthDate` a spec of `startDate`, so a birth answers a start query.
  `core.txt` declares `existenceBoundedInArg` as a forced-monotonic algebraic property of a
  relation, parallel to `functionalInArg`, and `organism.txt` separates `person` from
  `sempiternal`. A unary type is existence-bounded when it is `time_invariant_relation`, is
  not `eternal_predicate`, and is disjoint from `sempiternal`; the bound is the member's
  `timeOf`. [time.md](docs/time.md#the-time-a-thing-occupies)
  *Migration:* none.

- **A context holding an existence-bounded fact and stating no time is inferred a
  `non_eternal_time_slice_context`.** `special/deduce-time-slice` derives it in CxUniverse
  from an existence-bounded fact believed at its own context, so a defeat or an `except`
  of the fact there withdraws it. The inference is an entailment: if the context's time
  were `Forever`, the fact would be false. A stated `Forever` and a
  `non_eternal_time_slice_context` clash, and `assert` refuses whichever of the two
  arrives second. Retracting the fact or a premise of the classification withdraws the
  membership, and retracting a stated time restores it.
  [time.md](docs/time.md#a-context-at-a-time-cxtimefn-and-the-monad) *Migration:* none.

- **A generator's firing reads a commuting antecedent in canonical order.** Both
  arrangements of a commuting literal now substitute the same consequent, so a generator
  that mints a rule from the pair mints one rule and both firings share one justification.
  A rule concluding a fact keeps both arrangements.
  [canonicalization.md](docs/canonicalization.md#a-generators-firing-reads-the-component-in-canonical-order)

- **In CxTra, an alter is located where its plural system is.** A forward rule concludes
  `(locatedIn ?a ?place)` from `(alterOf ?a ?system)` and `(locatedIn ?system ?place)`, so
  a system placed in a room places each of its alters there.
  ([#316](https://github.com/vaelii/vaelii/issues/316))
  [contexts.md](docs/contexts.md#the-context-topology) *Migration:* none.

- **`measuresAgree` compares two measures by whether they can denote one magnitude.**
  `measure.txt` declares the predicate, and the quantity prover answers it from the same
  unit table the other comparisons read. Two points agree when they are equal, a point and
  an interval when the interval holds the point, and two intervals when they overlap. The
  functional check already read this agreement, and `measuresAgree` states it as a
  queryable predicate. [quantity.md](docs/quantity.md#comparison-semantics)

- **`(stored S)` reads the stored sentexes on `S`'s own predicate.** `core.txt` declares
  the query operator, and `StoredSentenceProver` answers it from `res/matches-visible`. No
  closure, separation, computed answer or lazy-forward rule satisfies it, so a generator
  over `(stored (disjoint ?a ?b))` reads each stated declaration, in both argument orders,
  and no inherited or separated pair. The forward join
  and the trigger read `S`'s key, and a fact on a spec of that predicate triggers nothing.
  The planner prices the literal as `S`. An asserted `(stored S)`, one in a consequent, one
  under a `not` and one over a non-literal are refused at assert.
  [inference.md](docs/inference.md#a-stored-antecedent-reads-the-stored-sentexes)

- **`(monotonic S)` reads the `genl` routes held at `:monotonic`.** `core.txt` declares
  the query operator, and `MonotonicReadProver` answers it from
  `tax/contrapositive-closure`. A forward rule's antecedent reads the closure alone and
  records each pair as a `:strict` link, so a firing over a `:default` edge places nothing
  and one whose `:monotonic` supporter is stated in another context lands below that
  context. The rule index files it under `genl`, and the planner prices it as `genl`. An
  asserted `(monotonic S)`, one in a consequent, one under a `not` and one over anything
  but a `genl` literal are refused at assert.
  [inference.md](docs/inference.md#a-monotonic-antecedent-reads-the-routes-held-at-monotonic)

- **`(proxy_term T)` is a queryable check on a placeholder or indeterminate term.**
  `core.txt` declares `proxy_term`'s extent complete, and `ProxyTermProver` answers a
  ground goal from `provers/proxy-term?`, the read `determinateness` already made: a
  stored membership of `proxy_term` or a subkind, or a reified constant that is a
  built-in member. A rule reads it as a guard on a functional collision.
  [inference.md](docs/inference.md)

- **`(calculus_predicate P)` names a predicate a registered calculus answers.** `core.txt`
  declares the predicate, and each registered `CalculusProver` answers it from its own
  `:predicates`. The extent is closed, so `(not (calculus_predicate P))` holds of every
  other predicate. `add-reasoner`, `add-prover`, `open-kb` and `fork` settle when the
  registered calculi change and a rule reads the predicate, so a firing that read the
  negation before the registration is withdrawn. [qcn.md](docs/qcn.md)

- **`(storedTupleLength P n)` reads the lengths a predicate's facts are stored at.**
  `core.txt` declares the predicate, and `StoredLengthProver` answers it from
  `reads/as-stored-shape-lengths`: a positive fact of `P` with `n` arguments in any
  context, believed or not. The first fact at a length, or the last one leaving, re-joins
  every rule reading it, so a firing whose length is no longer stored is withdrawn.
  [inference.md](docs/inference.md)

### Additive: browser

- **The light theme draws each run of terms on a band in its role colour.** Under the light
  theme every term and paren is drawn in the title ink, and each run of terms sits on a
  band mixed 20% from the dark theme's role colour into the page background. The dark
  theme keeps the role colours on the text and draws no band.
  [web.md](docs/web.md#what-a-page-costs) *Migration:* none.

### Fix: belief

- **Excepts stated in two sibling contexts hide a supporter from a context below both.**
  An except in CxA hid one justification of a `genl` edge, and an except in CxB hid the
  other. A context under both still reached over the edge, so `ask?` answered through it
  there while `believed?` of the edge answered false. Placements, inherited
  readings and subsumption routes read the same check, and now read the excepts of both
  siblings together.
  [contexts.md](docs/contexts.md#except-removing-belief-down-a-context-subtree)
  *Migration:* none.

- **A defeat is in force at a reader that reads its winner through an except-reading
  copy.** At a context whose except hides an equality, the copy of the fact the equality
  respells, and every conclusion resting on it, read as `:default` when the reader weighed
  a nogood. The nogood read as a dilemma there, and the member its stored `defeat` names
  stayed believed. The copy now carries its justification's class at that reader.
  [nmtms.md](docs/nmtms.md#a-defeat-is-scoped-to-its-vantage) *Migration:* none.

- **A fact in a context with a bounded time is read only where the reader's time overlaps
  it.** `res/matches-visible` filters a stored positive fact whose context's believed
  `cxTimeOf` does not overlap the reader's time. A fact in `CxStory` at `(YearFn 2000)`
  therefore answers true from the 2000 slice and unknown from the 1950 and 2001 slices,
  in either arrival order. A forward firing is placed only where every antecedent fact's
  time overlaps the placement's, so a rule does not fire on a fact its conclusion's
  context cannot see. `Forever` overlaps every time, and an empty meet shares time with
  nothing. The filter is a read: the fact keeps its JTMS label and its justifications,
  and a reader whose time does not overlap answers unknown. A KB that states no context
  time pays one functor count per query and skips the filter. A firing that places a
  `cxTimeOf` fact naming a time other than `Forever` turns the filter on for the rest of
  its run, so the placements after it filter.
  [time.md](docs/time.md#reading-a-fact-through-its-contexts-time) *Migration:* none.

- **A fact whose context time extends beyond the value's existence is defeated.** A stated
  `(cxTimeOf C Forever)`, or a bounded time that provably extends beyond the argument's
  stated `timeOf`/`startDate`/`endDate`, makes an existence-bounded fact at `C` OUT. The check
  reads each time's extent through the point order, so a named interval bounded by
  `startOf`/`endOf` instants, a `TimeIntersectionFn`, an `IntervalAfterFn`/`IntervalBeforeFn`
  and an intermittent time, read piece by piece, defeat a fact as a calendar term does.
  `assert` stores the fact, and `special/deduce-existence-defeat` places a one-member
  nogood over it, justified by the `cxTimeOf`, bound and classification facts and the
  separation from `sempiternal`. The fact stays a premise, a read answers unknown, and
  retracting the time restores the belief a KB without it gives. A `cxTimeOf`, a bound
  (one stated by a spec of `startDate`, `endDate` or `timeOf` included), a classification,
  a `genl` edge or a `genlCx` edge arriving or leaving re-derives the defeat, so every
  arrival order gives one answer. In a KB marking no predicate existence-bounded, the
  defeat and the slice inference read one count each per fact. A `{:strength :monotonic}`
  fact is not defeated, and a fact in CxUniverse is not this case. The `:time` an
  existence violation reports is the offending time, not the first time read.
  [time.md](docs/time.md#the-time-a-thing-occupies) *Migration:* none.

- **A `result` type of a minted value holds only while the value exists, in each unbroken
  piece of the value's placement.** Each believed `result` places its own `(T K)`
  membership, whichever context wrote the application, in `(CxTimeFn monad time)`: the
  monad of the declaring context at the meet of that context's time and the value's
  `timeOf`/`startDate`/`endDate` existence read from it, instead of CxUniverse. An
  intermittent placement time places one membership in each unbroken piece, and an empty
  one places none. A read before the value exists, or in a gap between two pieces,
  therefore answers unknown, and a read after it answers true. A read at the declaration's
  monad answers unknown, because the monad covers `Forever` and the value does not exist
  forever; a read in a slice inside the interval answers true. A `(genl K T)` edge stays
  in CxUniverse, since a type edge is not bounded by a value's existence. A declaration, a
  context time, a bound (a `birthDate` included) or a `genlCx` edge above the declaring
  context arriving or leaving re-places the memberships. So does a `timeOf`, a `partOf`,
  an `intermittent_time`, or a `startOf`/`endOf` or interval relation naming a piece.
  [nat.md](docs/nat.md#an-application-as-a-sentences-predicate) *Migration:* none.

- **A firing concluding a forced-monotonic literal through a matched literal outside the
  set is void.** A `:default` `(K P)` matched as `(unbounded_arity P)` through
  `(genl K unbounded_arity_predicate)` no longer releases P's length, in any order, and a
  denial of `(K P)` no longer leaves P released. A `forced_monotonic_predicate`
  declaration of K admits the firing whether it arrives before or after it.
  `core/violations` lists each such firing as `:forced-conclusion`, unless its rule
  concludes the same sentence through a valid firing whose handles the conclusion's context
  believes. The chainer logs each convicted firing at `:debug`.
  [nmtms.md](docs/nmtms.md#the-forced-monotonic-set) *Migration:* a log reader watching for
  the `:warn` line reads `core/violations` instead.

- **A void firing stays stored when its conclusion's other support leaves.** Retracting the
  antecedent or the rule of a valid firing deleted the conclusion together with a void
  firing whose antecedents stood, so `core/violations` and `chain-report`'s `:void` count
  depended on the order of writes. The conclusion now stays stored and unbelieved, as a KB
  that never had the other support stores it.
  [nmtms.md](docs/nmtms.md#the-forced-monotonic-set) *Migration:* none.

- **`belief-status`'s `:withdrawn?` reads a `genlCx` edge over the reader's whole ancestor
  set.** A `genlCx` edge can materialize from a route fact. A defeat against that fact
  withdraws the edge at a reader that sees it across an excepted edge, and hides it from
  `:believed?`. The two readings answer the edge alike. `justification-verdicts` and
  `describe`'s explanation forest read the same ancestor set, so no justification of the
  withdrawn edge reads `:supports` there and the forest names the defeat.
  [nmtms.md](docs/nmtms.md)

### Fix: inference

- **A split re-checks the class it took apart, and a departing `genl` edge re-joins its
  rules over the pairs it moved.** `special/recheck-equality-edge` reads the class before
  the delete and queues each rule whose sentence or stored `exceptWhen` names a term of it
  (`special/names-constant?`), so a firing a split releases is re-derived. A departing
  `genl` edge re-joins its closure rules over the pairs the edge moved
  (`special/closure-edge-rejoins`) instead of in full, and a rule with a `different` guard
  beside other re-checked conditions narrows to the classes an equality sentence names
  (`special/different-moved-terms`). `inherit/rejoin-rules` leaves out a rule that reads a
  preserved predicate through `(stored S)` alone, which no inherited claim satisfies.
  [exceptions.md](docs/exceptions.md) [inference.md](docs/inference.md)

- **A conclusion the naming check drops under a holding guard is recorded as a refusal.**
  The conclusion cannot be stored beside the guard defeat that would hide it, so
  `chain/refuse-guarded!` records the firing when a block condition of its rule holds at
  the placement. The re-check index re-asks the entry when the condition's query moves,
  and a placement the condition does not hold at reports the naming violation.
  [exceptions.md](docs/exceptions.md)

### Fix: taxonomy

- **`contradictions` and a forward rule's `disjoint` or negated antecedent read the pair a
  defeated `siblingDisjointException` leaves separated.** With a `:monotonic` denial
  defeating a `:default` exception, `disjoint?` and `exposed-clashes` read the pair
  separated, and `contradictions` now reports the dilemma over two memberships of it, in
  every arrival order of the memberships, the exception and the denial. A denial in a
  context below the exception's makes `contradictions` report the dilemma when read there.
  A forward rule with a `disjoint` antecedent over the pair, or with a negated antecedent
  the separation denies, now concludes at every context that believes the denial. The
  conclusion is believed there in every arrival order of its facts, the rule, the
  exception and the denial.
  `chain-report` reports the firing as a `:separation` refusal at a context that believes
  the exception, as before. Retracting the denial exempts the pair again.
  [taxonomy.md](docs/taxonomy.md#disjointness)
  [inference.md](docs/inference.md#a-disjoint-antecedent-reads-the-separations)
  [inference.md](docs/inference.md#a-negated-antecedent-reads-a-separations-denial)
  *Migration:* none.

- **The edge witness names a believed supporter when the edge has one.** Two sentences
  in one context can install the same edge: a `(genl sub super)` fact and a
  `(covering super sub …)` declaration, or, for a swap edge, a `genlInverse` and an
  `inverse` declaration. The content tie-break among them could name an OUT one, and the
  justification a placement, an argument-type check or a prover seeds from the witness
  then rested on an OUT premise. Where two supporters share a context, the witness reads
  each one's label and drops the OUT ones, with or without a class read.
  [taxonomy.md](docs/taxonomy.md)

- **An `unbounded_arity` membership binds a relation's length.** `(arityMin P m)` beside
  `(unbounded_arity_predicate P)` answered no length, so `arity/relation-length` returned
  nil where the two declarations make P variable-arity with a floor of m. The three
  `unbounded_arity` classes now post the `:var` binding the three `variable_arity` classes
  post, in either arrival order of the two declarations, and retracting any of their
  forced-monotonic declarations is refused as the other binding classes' is. A disk index
  written under layout 23, the layout before the binding, holds no such binding and is
  rebuilt from its records on open.
  ([#311](https://github.com/vaelii/vaelii/issues/311))
  [taxonomy.md](docs/taxonomy.md#arity)

- **`exposed-clashes` reports a clash a denial of a `siblingDisjointException` exposes
  below the exception's context.** With two memberships of a term, a separation and an
  exception in CxUniverse, and the exception's denial in a context below it,
  `exposed-clashes` reported nothing, while `contradictions` read at the denial's context
  reported the dilemma. It now names the clash at the denial's context, for a
  `sibling_disjoint` parent and a `partition` alike, in every arrival order, and retracting
  the denial removes it.
  [taxonomy.md](docs/taxonomy.md#disjointness)
  [contexts.md](docs/contexts.md#context-scoped-constraint-checks)

### Fix: contexts

- **A context NAT pair of one function at two arities orders nothing instead of
  throwing.** An equality or `contextsOrderedBothWays` naming such a pair, or a `genlCx`
  edge between them leaving belief, ran the pair reorder position by position and threw
  an untyped `IndexOutOfBoundsException` reading the longer expression against the
  shorter. Such a pair shares no position, and the reorder skips it, as the other pair
  suppliers skip it. [context-nat.md](docs/context-nat.md)

### Fix: storage

- **The orphan sweep keeps a stated result membership.** With `(result F T)` stated in a
  named context, a `(T K)` stated in CxUniverse was retracted with `K`'s bookkeeping when
  `K`'s last other use went. The sweep now counts a row as `K`'s bookkeeping only when the
  mint placed it, in whichever context it placed it. The stated membership stays and keeps
  `K`. [nat.md](docs/nat.md#rename-and-remove--keeping-the-11-invariant) *Migration:* none.

- **A retracted rule leaves the re-check index.** A rule with a closed-extent negative
  antecedent, a negated literal a `negates` declaration reaches, or an antecedent read
  through a mention stayed posted after `retract!`. `edit-records!` also left a
  separation's key, and both left a key whose declaration departed before the rule. A
  write on a key the departed rule stayed under queued its handle for a re-check. Both
  departures now retire every key the rule is posted under, whichever of the rule and a
  declaration leaves first.
  *Migration:* a disk index is rebuilt from its records on open (layout 26, below), which
  drops a posting an earlier retraction left.
  [exceptions.md](docs/exceptions.md)

- **The columnar backends pack the named-supporter family.** `:memory-columnar`,
  `:disk-columnar` and `:disk-snapshot` stored `:tax-named` (the `except` and `defeat`
  facts naming a taxonomy supporter) as boxed sets in `dense-roots`' fallback. They now
  pack it as a node trie, as they pack `:tax-support`, and `dense_routing_test` fails on
  a registered family it does not classify. The index is at layout 26: a disk index
  written under an earlier layout is rebuilt from its records on open.
  [density.md](docs/density.md)

- **A `:disk-snapshot` or `:pg-snapshot` image's mapped sections are released at `close!`
  on JDK 22+.** The address space the image holds returns when the KB closes, not when the
  collector reaches the mapping. `close!` writes the image before it releases the mapping,
  and a release that fails logs a warning. JDK 21 keeps the collector's release.
  [storage.md](docs/storage.md)

### Fix: performance

- **`premise-strength`'s slot read no longer blocks concurrent fetches.** The disk store
  read the slot under the kind's write lock. It now takes the read lock `fetch` and
  `premise-mark-read` take, so strength reads and record reads run in parallel on the disk
  backends, and only an append or a compaction holds one. [storage.md](docs/storage.md)

### Fix: argtypes

- **A registered declaration functor is not queued as a membership term.** `member-of`
  treated any two-element `(F T)` declaration as the membership `(T x)`, so under
  `VAELII_ASSERTIVE_ARG_TYPES=0` a wff declaration such as
  `(non_eternal_time_slice_context CxStory)` queued its context under `::terms` and read it
  unscoped. A functor the grammar writes as a sentence (`predicates/shape-of` non-nil) is
  not a membership, and a type or an ordinary predicate still yields its argument.
  [argtypes.md](docs/argtypes.md#where-it-lives)

### Fix: tooling

- **`run` labels a `:no-choices` or `:no-backend` read as answered nothing.** A solve read
  takes `:no-choices` when its program grounds no choice, and `:no-backend` when no solver
  is installed. The stderr line called such a read "stopped short of its answer", a phrase
  naming a limit the read never reached. The line now reads `answered nothing`. Exit 3 is
  unchanged. [operations.md](docs/operations.md)

### Fix: browser

- **A proof or vantage drawing keeps its edge labels apart, and a vantage rule row is an
  ink box.** Three blocked justifications for one conclusion put their `blocked` labels on
  edges whose midpoints sit close enough that a label covered a rule box and another edge;
  the same held for a vantage arrow's `via N contexts`. Both scenes now move each label
  clear of every edge, node and label placed before it (`svg/clear-labels`), as the radial
  and sign scenes already did. A vantage row whose stored sentence is a rule is drawn in
  the proof drawing's rule colour instead of as a stated sentence.
  [web.md](docs/web.md#the-proof-tree)

- **A term page's radial graph keeps its edge labels apart.** Two relations of one term
  leave the origin at close angles, so their midpoints are a few pixels apart. A label
  placed against its own edge alone overlapped the other: `/term?q=comment` drew
  `predAllQuotedSpecified` over `termsRelated`. The radial scene's labels are now moved
  clear of every edge, node and label placed before them (`svg/clear-labels`), as the sign
  network's already were. [web.md](docs/web.md#a-terms-shape-drawn)

- **A term's neighbours by a symmetric predicate are drawn on one flank.** The engine
  stores a symmetric sentence such as `disjoint` in canonical print order rather than the
  order it was written: `/term?q=construct` drew `computational_system` on the left and
  `organism` and `organization` on the right. A neighbour whose relations include a
  predicate a believed `(symmetric P)` declares now goes on the right whatever argument
  its sentence was stored in, and one also reached by a directional predicate goes with
  the symmetric group. ([#298](https://github.com/vaelii/vaelii/issues/298))
  [web.md](docs/web.md#a-terms-shape-drawn)

### Internal: tooling

- **`lein lint`, `lein gate`, `perf`, `perf-ab`, `test-matrix`, `test-parallel`,
  `test-backends`, `test-sweeps`, `test-shuffle`, `test-red`, `test-multi-jvm`,
  `test-fuzz` and `check-siblings` print in the browser's colours, under title rules, and
  show live progress on a terminal.** `lein perf` shows its gauge, an estimate of the time
  left, each worker's check and each verdict's ratio against its bound, and closes with
  the checks over their bound and the five passing checks nearest theirs. `lein gate`
  shows lint's checks and the suite's shards live under their bars, then the uberjar and
  perf stages. The matrix shows one row per configuration, `test-parallel` one per shard,
  and the other suite runners one row per run in place of the ✔/✘ marks. `VAELII_THEME`
  and `VAELII_PALETTE` pick the browser's theme and palette, and a log stays plain.
  [operations.md](docs/operations.md)

- **`lein lint` prints a row per check in the order the checks started, as `<scope> ·
  <verdict>`. Its drift check fails on a W-class finding, and its unused check on a
  baseline entry the scan no longer finds.** An allowlist entry that matches nothing fails
  the drift check too. *Migration:* put a W-class false positive on
  `scripts/check-doc-drift-allowlist.txt`, and drop an unused-publics entry in the commit
  that gives its var a caller. [CONTRIBUTING.md](CONTRIBUTING.md)

## 0.35.0 — 2026-11-23 — "Belief at a context read through the excepts it sees, taxonomy reads at each edge's own context, inherited firings kept beside a contrary, functional collisions by determinateness, genetic and unqualified kinship, `answer-sets` and run files"

**87 entries** — 22 Breaking, 1 Refusal, 20 Additive, 35 Fix, 9 Internal. Belief at a context reads the `except`s it sees and its `genlCx` ancestor set, and a taxonomy read naming no context reads each edge and declaration at its own context. An inherited firing beside a contrary is stored with a guard `defeat` and confers `:default`, and a functional collision reads three levels of determinateness. Kinship shares one generic hierarchy with genetic and chosen readings, and `injection`, `surjection` and `bijection` are `injective_predicate`, `surjective_predicate` and `bijective_predicate`. `answer-sets` solves a context's program as clingo reads it, `lein cli run <file.vae>` runs a run file, and the browser draws a proof, a network, a sign reading and a vantage.

*Breaks:* `in?`, `believed?`, `belief-status`, `commit-id`, `state-root`, `genl?`, `genls`
`specs`, `isa?`, `disjoint?`, `has-prop?`, `inverse-of`, `transitiveInArg`
`transitiveInArgInverse`, `ask?`, `preview`, `why`, `try-assert`, `equals`
`contradictions`, `representative`, `ask`, `:irreflexive`, `:arg-type`, `:arg-genl`
`:arg-variable`, `:arg-constraint-kind`, `:arg-position`, `:qualitative-inconsistency`
`:metric-temporal-inconsistency`, `:sign-inconsistency`, `:unsatisfiable-network`
`label-context`, `:withdrawn?`, `:visible?`, `:in?`, `lein cli in`, `BloodKinFn`
`blood_kinship_predicate`, `generic_kinship_predicate`, `bloodRelativeOf`
`bloodKinPredicateOf`, `chosenKinPredicateOf`, `parentOf`, `motherOf`, `fatherOf`
`MotherFn`, `FatherFn`, `birthDate`, `birthYearOf`, `olderThan`, `read_only_software_tool`
`agentHasTool`, `toolEnablesAbility`, `image_viewing`, `chosenSiblingOf`, `injection`
`surjection`, `bijection`, `:base-stores`, `:not-under-thing`, `describe`
`:definitional-block`, `set-cache-limit :preservation-crossing`, `genl`, `genlInverse`
`inverse`

## 0.34.0 — 2026-11-18 — "Kinship qualified by blood and choice, forward `(k ?x)` antecedents over declared result types, context NATs ordered both ways, term rename, merge, copy and remove, bounded removals"

**76 entries** — 20 Breaking, 2 Refusal, 18 Additive, 33 Fix, 3 Internal. Kinship shares
one generic hierarchy with blood and chosen readings, a time that is part of a time is a
subtime of it, and `hasCapability`, `capabilityType` and `toolEnablesCapability` are
`able`, `abilityType` and `toolEnablesAbility`. A forward rule's `(k ?x)` antecedent holds
for each application a `result` or `resultArg` declaration types at or below `k`, and an
`orthogonal` clash is read by strength. Two context NATs a declared order places each
below the other through `:monotonic` evidence are one class, and a minted constant's role
and result types rest on its length bindings and its map. `rename-terms!`, `merge-terms!`,
`copy-terms` and `remove-terms!` change a term in every premise as one `edit!`, and
`edit!`, `retract!` and a served removal bound the re-chain a removal releases.

*Breaks:* `relativeOf`, `parentOf`, `childOf`, `motherOf`, `fatherOf`, `siblingOf`,
`grandparentOf`, `ancestorOf`, `birthDate`, `birthYearOf`, `olderThan`, `MotherFn`,
`FatherFn`, `originatorOf`, `assert`, `partOf`, `subtimeOf`, `ask`, `query`,
`kb-integrity`, `hasCapability`, `capabilityType`, `toolEnablesCapability`, `(k ?x)`,
`cxTimeOf`, `:monotonic`, `rewriteOf`, `prove`, `orthogonal`, `:default`, `conflicts`,
`contradictions`, `subsumption-status`, `violations`, `siblingDisjointException`,
`handle-of`, `why-not`, `justification-verdicts`, `why`, `edit!`, `:max-ms`, `:stop?`,
`:edit`, `:retract`, `genlCx`, `contextsOrderedBothWays`, `sentexes-matching`, `explain`,
`term-role`, `nat/`, `genl`, `genlInverse`, `premise?`, `supporting-justifications`,
`retract!`, `result`, `genlResult`, `sentex`, `natFormula`, `instantBefore`,
`instantNotAfter`, `instantAfter`, `instantNotBefore`, `vocabulary-audit`, `cx/`

## 0.33.0 — 2026-11-10 — "A separation undercutting a `:default` edge's reading, shipped type edges at `:monotonic`, relations classified by rigidity, a three-argument `functionCorrespondingPredicate`, daemon reads held to their ceilings, a time slice seeing the context it slices"

**118 entries** — 19 Breaking, 9 Refusal, 43 Additive, 42 Fix, 5 Internal. A separation,
or denials of every part of a cover, undercuts a `:default` `genl` edge's reading of a
membership, and the shipped type `genl` edges are `:monotonic`, except three. `core.txt`
partitions `relation` into rigidity kinds, `functionCorrespondingPredicate` takes three
arguments, and a write naming an application stores the application's constant. The
daemon holds its clocked reads to `VAELII_MAX_QUERY_MS` and its proofs to
`VAELII_MAX_QUERY_DEPTH`. A time slice sees the context it slices, a fact of an eternal
predicate stated in a slice holds in the context the slice slices, and slices are ordered
through their times' points.

*Breaks:* `ask`, `query`, `argue`, `conflicts`, `contradictions`, `:default`, `:assert`,
`:forbidden-context`, `why`, `:monotonic`, `prove`, `natFormula`, `holdsAt`,
`timeIntersectionOf`, `(arity TimeIntersectionFn 2)`, `assert`, `genlMonad`,
`monad_context`, `cxMonadOf`, `cxTimeOf`, `argN`, `premise?`, `prStatus`,
`pull_request_status`, `PullRequestDraft`, `PullRequestReady`, `PullRequestMerged`,
`PullRequestClosed`, `largerThan`, `functionCorrespondingPredicate`,
`(variable_arity_predicate functionCorrespondingPredicate)`,
`(arityMax functionCorrespondingPredicate 3)`, `find-sentexes`, `find-sentexes-all`,
`not`, `and`, `implies`, `terms`, `term-count`, `:naming :warn`, `:off`,
`vaelii.serve/app`, `vaelii.web/handler`, `:token`, `defeat`, `:lookup`, `:query`,
`:query?`, `:argue`, `:prove`, `:provable?`, `:prove-within`, `:max-depth`, `:escalate`,
`:max-ms`, `assert-inert`, `load-text!`, `(set/inert …)`, `genl`, `except`, `do/`,
`TimeIntersectionFn`, `(sentexHandle N)`, `check`, `.`, `:dot-marker`, `open-kb`,
`reasoners.edn`

## 0.32.0 — 2026-11-03 — "Every context sees CxUniverse, a denial undercutting a `:default` edge's reading, a `genl` cycle refused where its context sees it, `CxTimeFn` slices at ranges and moments, time zones and calendar distances, `replace-facts!`, explanations in content form"

**76 entries** — 14 Breaking, 1 Refusal, 28 Additive, 31 Fix, 2 Internal. Every
context sees CxUniverse, and `(genlCx CxUniverse X)` is refused. A denial of a supertype
membership undercuts a `:default` `genl` edge's reading of it, a `genl` cycle is refused
only where the asserting context sees it, and `why`, `why-not` and `argue` answer in
content form. `CxTimeFn` slices are ordered at `DatetimeRangeFn` ranges, `InstantFn`
moments and named intervals with stated bounds, and the calendar prover reads UTC offsets,
named zones and `temporalDistance` over a calendar moment. A commuted reifiable application
has one constant, `replace-facts!` is new, `edit-records!` adds premises, and an `except`
naming a mint rule is refused `:mint-rule`. CxSocialExtension is merged into CxTra, and the
Allen and RCC-8 algebra facts are inert.

*Breaks:* `sees?`, `context-up`, `ask`, `query`, `assert`, `(genlCx CxUniverse X)`,
`argue`, `:default`, `CxTimeFn`, `DatetimeRangeFn`, `handle-of`, `meetFunctionOf`, `ask?`,
`includesInstant`, `startOf`, `endOf`, `temporalDistance`, `subintervalOf`,
`partOfRegion`, `reflexive`, `try-assert`, `genl`, `covering`, `genl?`, `genls`, `specs`,
`specified-violations`, `all-specified-violations`, `kb-integrity`, `sentexes-matching`,
`symmetric`, `reifiable_function`, `exceptWhen`, `quotedArg`, `quotedArgAndRest`,
`CxSocialExtension`, `(except (sentexHandle H))`, `:type`, `:not-indexable`,
`edit-records!`

## 0.31.0 — 2026-10-30 — "Separations that lose to a stronger denial, lazy-forward rules and a computed `nonempty`, forks that pull a newer base and merge peers' deltas, content digests across seats, `CxTimeFn` slices ordered across monads"

**69 entries** — 15 Breaking, 3 Refusal, 16 Additive, 33 Fix, 2 Internal. A separation
keeps the strength it was written at and loses to a stronger denial, and `argue` answers
`:false` for the loser of a placed nogood. `set/lazyForwardRule` stores a rule whose
conclusions a forward rule's join reads, and `(nonempty C)` is answered from a believed
member. A fork pulls a newer dump as its base with `import!`'s `:rebase?`, publishes its
own writes as a delta a peer merges, and names a sentex and a dispute by a content digest
equal across seats. `CxTimeFn` slices are ordered when they differ in both arguments and
along a `genlCx` path between monads, a store records its reasoner set, and a release
records its renames as data for `upgrade --sync`.

*Breaks:* belief, `conflicts` and `contradictions` under a denial of a separation, over a
`disjoint` between `genl`-related types, and through a `:default` `covering`'s part edges,
`argue`'s `:verdict` for the loser of a disjointness, functionality or other definitional
clash, `why` and `supporting-justifications` `:informant` of a minted type, sentex counts
of a KB that mints, `retract!` of one of the eleven rules, sentex counts of the starter
and of a KB whose forward rules read `arity`, `:engines` of the shipped arity converse,
`edit-records!` of a lazy-forward rule, `ask` and `query` of `(nonempty C)`, firings of a
rule reading `nonempty`, `sees?`, visibility and belief between `CxTimeFn` contexts that
differ in both arguments, and between slices of two monads a `genlCx` path orders,
`try-assert` of a calculus fact that contradicts the stored network, `ask`, `query`,
`conflicts`, `try-assert` of a unary predicate's membership over an argument outside the
removed declaration's type, `open-kb` over a store a KB called `add-reasoner` on, and
`import!` of such a KB's dump, without `:reasoners`, the files and the `:skipped` count
`export-text!` writes for a KB holding a sentence that names a handle, `assert` and
`assert-inert` of an `(except S)`, a koinii reply act holding a sentence at its target
position, or a function term holding an `(ist Cx S)` at its function's reference position,
which stored the sentence as written, `vaelii.koinii.dispute/dispute-id` at one argument,
`dispute-state`, `standing-rulings` and `who-ruled` over marks and rulings stored under
handle ids, `dispute-term`, `mark-notified`, `mark-stale`, `reopen!` and
`adjudication/rule` called with a handle seq, `adjudication/rule` upholding a sentence
that is neither a side nor a side's negation, which stored the ruling, `adjudication/rule`
by a party after another arbiter's ruling cleared the clash, a caller of
`vaelii.koinii.deref/->SentexRef`, `vaelii.koinii.deref/resolve-by-locator`,
`vaelii.koinii.deref/locator-index`, `watch` and the daemon's `watch` op on a calculus
predicate, either polarity, `add-reasoner` of a calculus answering a standing watch's
goal, `scripts/start-vaelii*.sh`, `scripts/upgrade-kb.sh` and `scripts/test-full-kb.sh`
under a `VAELII_HEAP` above physical memory, `assert` of a `target_following_predicate`
meta naming a sentence nothing stores, `:unresolved-reference`, `sentexes-matching` of the
`parentOf` conclusions `CxKinship`'s rules stored from `fatherOf` and `motherOf` facts

## 0.30.0 — 2026-10-27 — "Chaining writes rolled back at `:max-derivations` and a full heap, `why` as a justification graph, `functionCorrespondingPredicate` scoped to the reader, `kb-integrity`'s stranded declarations and rule clashes, `CxTimeFn` time slices"

**125 entries** — 19 Breaking, 1 Refusal, 31 Additive, 68 Fix, 6 Internal. Forward chaining
bounds term nesting with `:max-term-depth` and has no default derivation depth or derivation
cap, and a chaining write past `:max-derivations` or over a full heap is refused
`:interrupted` and rolled back. `functionCorrespondingPredicate` respells only where the
reader's ancestor set holds the declaration, and a `:default` corresponding fact resolves
nothing. `why` returns a justification graph as `{:root h :nodes {…}}`, and `kb-integrity`'s
default sweep adds `:stranded-declaration` and live rule clashes and reports `:work` and
`:elapsed-ms` on every answer. A wire write naming `:principal` is refused 403, and
`VAELII_MAX_QUERY_DEPTH` holds only the four clockless reads. `CxTimeFn` time slices,
`associative`, `idempotent`, `meetFunctionOf` and the `VAELII_TOKEN_TABLE` and
`VAELII_MAX_WRITE_MS` switches are new.

*Breaks:* `default-chain-opts`' keys, `assert`, `try-assert`, `assert-rule`, `assert-many`,
`edit!`, `edit-with-consequences!`, `forward-chain` and `preview` without `:max-depth` or
`:max-derivations`, `edit-with-consequences!` with `:max-derivations`, `forward-chain` and
the daemon's `:forward-chain` op with `:max-derivations` or a throwing `:on-progress`,
`:interrupted`, `edit-with-consequences!` that kept the conclusions placed before a full
heap stopped them, `forward-chain` that ran to its fixpoint over a full heap, `assert` of an
application beside a `:default` corresponding fact, `assert` of a `:default` corresponding
fact, `why` of a projection or a merge, `ask` of a corresponding predicate under two
declarations of one function, `assert` of a rule applying a function declared outside its
context's ancestor set, `prove`, `query` at `CxInference`, `CxEverything` or a variable
context, `assert` of a rule whose consequent names an application, `query`, `ask`,
`possible-relations`, `qualitative-network` `:unsatisfiable-sources`, forward firings over a
calculus antecedent in a context with a contradiction, `defeat-class` of a firing of a
minted rule, `intersection` membership class, `violations` `:arg-type` entries of a firing,
`args`, `check`, `why`, `why`'s `:max-depth`, `argue`'s `:for-why` and `:against-why`,
`vaelii.client/why`, the CLI's `why` output, `:principal`, `:add-provenance`,
`VAELII_MAX_QUERY_DEPTH` at `:prove`, `:provable?`, `:prove-within`, `:why-not`,
`:search-tree` and `:compare-tacticians`, `kb-integrity`, `kb-integrity`'s `:audited` and
`:gap` answers, `vaelii.client/kb-integrity`, `all-specified-violations`, `assert` of `arg`,
`genlArg`, `interArg`, `interArgEqual`, `argArg` and `arg1`…`arg5`, `ask?`, `handle-of` and
`sentexes-matching` over a ground compound below the literal whose functor is `symmetric` or
commuting, against a store written before; a goal or rule antecedent whose commuting
compound below the literal holds a variable and is written out of canonical order, the
corpus card's `:max-derivations` default of 100,000, `:not-well-formed`, `transitive`,
`inverse`, `genlInverse`, `closedExtentForArg`, `information_bearing_thing`

## 0.29.0 — 2026-10-23 — "Open applications read through `functionCorrespondingPredicate` and resolved under the reader's merges, `try-assert` refusing `:monotonic` complements and length clashes, query-only terms refused under `not`, closed-extent negatives re-checked in every arrival order"

**56 entries** — 6 Breaking, 9 Refusal, 6 Additive, 32 Fix, 3 Internal. A rule's or a
goal's open application of a `reifiable_function` is read through the function's
`functionCorrespondingPredicate`, and an application resolves under the merges the reading
or storing context sees. `try-assert` refuses a believed `:monotonic` complement, a fact or
declaration that breaks a length binding, and an `irreflexive` or `anti_symmetric` tuple.
`assert` refuses `not` over a query-only term, `(not (or …))`, `set/monotonic` and
`set/inert` inside a sentence, and a length binding against an engine term's shape or a
term's spelling. Closed-extent negatives are re-checked under `unknown`, `exceptWhen` and
an aggregate body, and `edit-records!`, `settle-record-edits!` and `lein cli upgrade
--sync` edit and sync a stored KB in place.

*Breaks:* `assert` of a rule naming an application, `prove`, `query`, `kb-integrity`,
`ask` and every read entry point over an application of a `reifiable_function`, `assert`
of one, `sameAs`, `equals`, `rewriteOf`, `assert` of a `modal_predicate` sentence naming
an application of a `reifiable_function`, `ask` of `believes` over one, `kb-quality`,
`dispute/dispute-term`, `(dispute …)`, `:not-well-formed`, `unknown`, `forall`,
`not well-formed: `, `:refused`, `set/inert`, `set/monotonic`, `:shape`,
`:length-against-shape`, `:length-against-spelling`, `arity`, `arityMin`, `bravely`,
`cautiously`, `:naming`, `import!`, `try-assert`, `:complement`, `:arity`, `:irreflexive`,
`:anti-symmetric`, a KB holding a rule that concludes `P` from a closed-extent
`(not (P …))` beside a `closed_extent_predicate` or `closedExtentForArg` grant on `P`

## 0.28.0 — 2026-10-21 — "Ill-typed facts and rules stored inert, term kinds and arity policies forced-monotonic, a `:default` `genl` that does not contrapose, parthood and the example predicates restated, `:recover? :trust` by default"

**77 entries** — 28 Breaking, 0 Refusal, 25 Additive, 17 Fix, 7 Internal. A fact that
fails its argument type and a rule no term can fill are stored inert in every arrival
order, read back through `why-not`'s `:conviction` and `violations`' `:inert-argument`
and `:inert-rule`, and `try-assert` refuses them as `:definitional-clash`. Term kinds,
arity policies, comparators, `arg` and `exceptWhen` are forced-monotonic, a denial of a
forced-monotonic literal is believed until the literal is stored, and a `:default` `genl`
edge does not contrapose. `open-kb` defaults to `:recover? :trust`, the image format and
the index layout are 16, and a load syncs only with `:sync?`. The shipped ontology
restates parthood with `tangiblePartOf`, proper parthood and `subSituationOf`, renames
`termOfUnit` to `natFormula` and `metal` to `metal_stuff`, merges `CxComputing` and
`CxPerception` into `CxTra`, and writes examples as `(Quote S)`.

*Breaks:* `assert`, `check`, `try-assert`, `:arg-type`, `:arg-genl`, `:inter-arg-type`,
`:quoted-arg-type`, `:definitional-clash`, `violations`, `:arg-variable`, `handle-of`,
`watch`, `query`, `:arg-constraint-kind`, `bulk-assert-facts!`, `open-kb`, `recover`,
`lein cli upgrade`, `preview`, `ask`, `kb-quality`, `genl?`, `kb-integrity`, `why-not`,
`conflicts`, `contradictions`, `argue`, `exceptWhen`, `chain-report`, `ask?`, `prove`,
forward chaining over a preserved antecedent, `ask-within`, `prove-within`, `resume`,
`compare-tacticians`, `quoting_function`, `:quoting`, `state.nippy`, `index-entries`,
`:disk-log`, `:disk-snapshot`, `vaelii.browser.catalog/load-dir`,
`vaelii.browser.catalog/load-source`, `caches`, `set-cache-limit`, `:pinned-values`,
`publish!`, `:koinii/compression-pinned`, `:stale-index-records`,
`vaelii.impl.protocols/ImageStamping`, `index-stamp`, `belief-stamp`,
`:forced-conclusion`, `:off-roster`, recover step `:rosters`, derived-state event
`:roster`, `:unrostered-reader`, `:exempt-and-rostered`, `:unrostered-arm`,
`:family-roster`, `profile`, `termOfUnit`, `partOf`, `subintervalOf`,
`properSubintervalOf`, `partitionedByType`, `positiveExample`, `negativeExample`,
`borderlineExample`, `invokesTool`, `CxComputing`, `CxPerception`, `friendOf`,
`marriedTo`, `worksFor`, `parentOf`, `livesIn`, `metal`

## 0.27.0 — 2026-10-15 — "Arity clashes held inert and `:monotonic` class memberships stored, `predExistsAll` scoped universal-first, `:pg-snapshot` and `:recover? :trust`, `genlInverse` and `closedExtentForArg`"

**30 entries** — 3 Breaking, 0 Refusal, 9 Additive, 14 Fix, 4 Internal. A tuple that
breaks its functor's length is held inert at every context, and an arity clash reads from
`why-not`'s `:inert` and the `:arity` conflicts instead of a placed `defeat`; a
`:monotonic` metatype route stores the exact-arity class membership it binds under an
`arityClass` justification. `predExistsAll` puts the universal outside the existential,
and `PredExistsAllFn` and `predExistsAllPlaceholder` take the subject. `:pg-snapshot`
keeps the index and reasoning images over Postgres records, and `open-kb`'s `:recover?
:trust` installs an image written under other engine source. `genlInverse` reads through
`tax/signed-closure`, `closedExtentForArg` closes an argument's extent, and
`min-context-parents` and `max-context-children` read a context's nearest neighbours.

*Breaks:* `why-not`, `conflicts`, `believed?`, `sentexes-with-functor`, `why`,
`predExistsAll`, `PredExistsAllFn`, `predExistsAllPlaceholder`

## 0.26.0 — 2026-10-13 — "Upper ontology loaded into CxUniverse with a sync to the shipped files, one relation length read at every context, the `forced_monotonic_predicate` roster scoped to its readers, `time` and `situation` restructured"

**25 entries** — 6 Breaking, 0 Refusal, 4 Additive, 11 Fix, 4 Internal. Every file under
`resources/kb/upper/` loads into CxUniverse, the nine upper contexts CxCore through
CxTime are gone, and `vaelii.host.sync/sync!` locks CxUniverse's premises to the shipped
files. A relation's length reads the same at every context, a metatype membership binds
only at `:monotonic`, and a `forced_monotonic_predicate` declaration forces at the
contexts that see and believe it. `time` gains `uninterrupted_time` under a broad
`time`, `situation` is partitioned into `fluent` and `happening`, and `hollow` and
`spatial_event` are new. `violations` reads `:forced-conclusion` off the stored void
firings, a text KB spells an inert sentex `(set/inert S)`, and the index is at layout
14.

*Breaks:* `CxCore`, `CxAbstract`, `CxLife`, `CxMeasure`, `CxOrganism`, `CxReflection`,
`CxSociety`, `CxSpace`, `CxTime`, `vaelii.host.spindle`, `sync-spindle!`,
`spindle/shipped`, `seed/root-contexts`, `:spindle`, `CxCore.txt`, `CxUniverse.txt`,
`time`, `situation`, `fluent`, `initiates`, `terminates`, `causes`, `describe`,
`admitsArgnum`, `relation?`, `arity`, `arityMin`, `variable_arity`, `kb-integrity`,
`sentexes-with-functor`, `forced_monotonic_predicate`,
`forced_monotonic_between_predicates`, `has-prop?`, `violations`, `clear-violations!`,
`preview`, `index-entries`, `:disk-log`, `:disk-snapshot`

## 0.25.0 — 2026-10-11 — "Context NATs reified by position under `(result F context)`, the expression lattice in CxReflection, more placed contradictions and separations, `IndexStore` family methods and index layout 13"

**55 entries** — 14 Breaking, 4 Refusal, 11 Additive, 22 Fix, 4 Internal. Every ground
application in a context slot reifies to a `cx/` constant, and `(result F context)` in
CxUniverse replaces `context_denoting_function`. A `:monotonic` metatype membership binds
its member's arity, a membership beside a denial of a supertype is a `:supertype` nogood,
a firing a `:default` `exceptWhen` or `unknown` blocker blocks is stored with a guard
`defeat`, and `query-status` reads `:incomplete` over an open transitive goal.
CxReflection holds the expression lattice (`predication`, `closed_predication`,
`non_atomic_expression`), and `argArg`, `resultArg`, `try-assert`, `min-genls`,
`max-specs` and `sentex/closed?` are new. `IndexStore` reads and writes through seven
family methods at index layout 13, the reasoning image is at `format-version` 15, and a
request-named path over the wire is refused `:path-not-served` unless
`VAELII_REQUEST_PATHS=1`.

*Breaks:* `context_denoting_function`, `:context-denoting`, `assert`, `conflicts`,
`instance_relation_predicate`, `transitive`, `ask`, `ask?`, `sentexes-matching`,
`contradictions`, `exceptWhen`, `unknown`, `rule-firing-report`,
`transitiveInArgInverse`, `atomic_formula`, `atomic_sentence`, `relation_application`,
`at_least_binary_relation`, `at_least_ternary_relation`, `relation_type`, `:not-ground`,
`query-status`, `temporalDistance`, `qualitative-network`, `:export`,
`:path-not-served`, `VAELII_REQUEST_PATHS`, `:kb-diff`, `/kbs/load`, `/kbs/export`,
`IndexStore`, `p/index-rule`, `p/unindex-rule!`, `p/index-exception`,
`p/unindex-exception!`, `p/sentexes-in-context`, `p/count-in-context`,
`p/sentexes-with-term`, `p/terms`, `p/term-count`, `p/rules-by-antecedent`,
`p/rules-by-consequent`, `p/rules-with-exception-on`, `p/exception-rules`,
`p/exception-rule?`, `reads/stored-terms`, `reads/stored-term-count`,
`reads/as-stored-rules-by-antecedent`, `reads/as-stored-rules-by-consequent`,
`p/sentexes-with-arg`, `p/count-with-arg`, `p/unary-sentexes-with-arg`,
`reads/as-stored-with-arg`, `reads/stored-count-with-arg`,
`reads/as-stored-unary-with-arg`, `p/count-children`, `index-entries`, `:disk-log`,
`:disk-snapshot`, `disjointness-audit`, `vaelii-sandbox`, `/assert`, `abduce`, `genl`,
`disjoint`, `covering`, `partition`, `separating`, `disjoint_metatype`,
`sibling_disjoint`, `orthogonal`, `siblingDisjointException`, `arg`, `genlArg`,
`quotedArg`, `interArg`, `args`, `argsGenl`, `argAndRest`, `argAndRestGenl`,
`interArgs`, `interArgAndRest`, `is a value;`, `totalDuration`, `overlapDuration`

## 0.24.0 — 2026-10-07 — "Reified `contradicts` and `defeat` sentexes synced to KB, upper ontology improvements and more disjointness, indexing improvements"

**59 entries** — 8 Breaking, 1 Refusal, 11 Additive, 33 Fix, 6 Internal. A nogood is
stored as a `contradicts` sentex over `sentexHandle`s, with the `defeat` of its loser,
at the most general contexts that see its members and grounds, and an asserted `defeat`
is refused `:derived-only`. `arg`, `genlArg`, `interArg` and the covering and
homogeneity constraints derive the type they name and refuse no sentence on a
membership; `transitiveInArg` and `transitiveInArgInverse` swap names, a roster literal
keeps its written strength, and `orthogonal` states an overlap while
`siblingDisjointException` is the only separation-mark exemption. The upper ontology
divides `thing` by space, time and mass, renames `living_thing` to `organism` and gives
events a doer, inputs and outputs. The index is at layout 10, keyed by context with five
families added, the reasoning image is at `format-version` 11, and `open-kb :oplog?`,
`kb-integrity`, `relation?`, `direct-genls`, `direct-specs` and `separating-covers` are
new.

*Breaks:* `sentexes-matching`, `preview`, `why-not`, `belief-status`, `describe`,
`contradictions`, `conflicts`, `assert`, `genl?`, `isa?`, `genls`, `specs`, `disjoint?`,
`has-prop?`, `inverse-of`, `:disk-snapshot`, `transitiveInArg`, `transitiveInArgInverse`,
`check`, `check-edit`, `abduce`, `:arg-type`, `:arg-genl`, `:inter-arg-type`,
`defeat-class`, `props`, `ask`, `believed?`, `orthogonal`, `subsumption-status`,
`subsumption-statuses`, `disjointness-audit`, `caches`, `clear-caches`, `lookup`,
`sentexes-with-args`, `rules-by-consequent`, `index-rule`, `unindex-rule!`,
`index-entries`, `:disk-log`, `physical_object`, `spatial`, `abstract`, `artifact`,
`attribute`, `(disjoint substance artifact)`, `living_thing`, `(disjoint organism artifact)`,
`capability`, `(unary_predicate not)`, `(binary_predicate implies)`,
`(genl function relation)`, `(genl predicate relation)`, `(disjoint function predicate)`

## 0.23.0 — 2026-10-02 — "no definitional clash is refused, each reader decides a clash from its own view, and the definitional vocabulary is held known-true"

**78 entries** — 11 Breaking, 2 Refusal, 2 Additive, 63 Fix. `assert` refuses no
definitional clash (`disjoint`, `functional`, cover, `asymmetric`, `anti_transitive`,
`irreflexive`, `anti_symmetric`, arity); each reader below a vantage decides it. Relation
marks, definitional declarations and arity bindings are on a forced-monotonic roster; a
firing guarded by `unknown` or `exceptWhen` confers `:default`. The justification network
records no defeat, and a read naming no context answers at the handle's own context.
Refused: a durable fork remounted over a grown base (`:fork-base-overlap`), an
`exceptWhen` whose quantifier rebinds a rule variable (`:quantifier-not-local`).

*Breaks:* `defeat-class`, `why-not`, `violations`, `describe`, `retract!`, `edit!`,
`has-prop?`, `props`, `forced_monotonic_predicate`, `forced_monotonic_between_predicates`,
`relationTypeByArity`, `open-kb`, `fork`, `assert`, `check`, `:constraints`,
`VAELII_ARBITRATE_CONSTRAINTS`, `:disjoint`, `:functional`, `:cover`, `:asymmetric`,
`:anti-transitive`, `contradictions`, `supporting-justifications`, `exceptWhen`,
`unknown`, `believed?`, `conflicts`, `preview`, `:irreflexive`, `:anti-symmetric`,
`:unarbitrable-reach-truncated`, `ask?`, `belief-status`, `argue`, `:arity`,
`:arity-truncated`, `:arity-report-truncated`, `binary_predicate`, `variable_arity`,
`arityMin`, `same-class?`, `functional`, `functionalInArg`, `anti_symmetric`,
`injection`, `surjection`, `bijection`, `in?`, `believed`, `types-of`, `isa?`, `genl?`,
`disjoint?`, `:disk-snapshot`, `siblingDisjointException`, `exposed-clashes`

## 0.22.0 — 2026-09-29 — "prove answers what ask answers, a rule record names the engines that run it, and a clash is decided where its grounds come into view"

**57 entries** — 13 Breaking, 8 Refusal, 8 Additive, 28 Fix. `prove`, `ask` and `query`
answer the entailed goal where they answered the stored one, and a rule record holds
`:engines` and `:effect` in place of `:direction`, `:assumption` and `:constraint`. A
clash is decided where its grounds come into view, `violations` no longer files the
clashes the settle decides, and an argument-type mint gives way to a more specific
membership. An ASP solve stops at a conflict limit under a fixed seed, the LLM stack and
the taxonomy's scoped closure budget are gone, and a failed background rebuild ends
read-only. Malformed rules, an `except` naming no handle, a damaged log frame and unusable
server or browser input are refused; `set/solveRule`, the six named points of a temporal
thing, `rebuild-progress` and browser extensions are new.

*Breaks:* `prove`, `provable?`, `prove-within`, `resume`, `ask`, `query`, `query?`,
`query-status`, `search-tree`, `compare-tacticians`, `(:direction`, `(:assumption`,
`(:constraint`, `RuleSentex`, `violations`, `contradictions`, `assert`,
`:exposure-truncated`, `:not-defeasible`, `handle-of`, `sentexes-matching`, `why`,
`VAELII_PRUNE_SUBSUMED_MINTS`, `:disjoint`, `check`, `watch`, `VAELII_LLM_PROVIDER`,
`vaelii.llm.provider`, `VAELII_LLM_LIVE`, `VAELII_OLLAMA_HOST`, `VAELII_OLLAMA_MODEL`,
`VAELII_OLLAMA_GENERATION_MODEL`, `VAELII_OLLAMA_NUM_CTX`, `VAELII_OLLAMA_KEEP_ALIVE`,
`OLLAMA_HOST`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`,
`/propose`, `:llm`, `vaelii.host.llm`, `with-model`, `:taxonomy-scoped-closures`,
`*scoped-memo-budget*`, `vaelii.memo.budget`, `open-kb`, `:recover? :background`,
`rebuild-progress`, `lein cli`, `resolve-by-majority`, `admin-principal`,
`register-agent`, `set-trust!`, `ask?`, `ask-within`, `VAELII_ASP_SOLVE_LIMIT`, `settle`,
`do/label`, `do/labeling`, `do/classify`, `import!`, `thereExists`, `forall`,
`set/assumptionRule`, `set/hardConstraint`, `set/softConstraint`, `edit!`, `close!`,
`ClosedChannelException`, `Stream Closed`, `:overlay`, `:space`, `:dir`, `:base-stores`,
`set-cache-limit`, `--dir`, `vaelii.serve/start`, `vaelii.web/start`, `/levels`,
`/inference`, `/network`, `/term`, `/find`, `/assert`, `/edit`, `/edit/preview`,
`/retract`, `/sentex/:id`, `/why/:id`, `/justification/:id`, `/demo`, `/reasoning`,
`/jobs/cancel`, `/kbs/load`, `/kbs/unload`, `/kbs/activate`, `/kbs/export`,
`/caches/scale`, `POST /op`, `unload!`

## 0.21.0 — 2026-09-23 — "a definitional clash is decided at the context that sees it whole, and a relation can state that its arguments commute"

**61 entries** — 5 Breaking, 3 Refusal, 12 Additive, 41 Fix. A definitional clash whose
halves sit in two contexts is weighed under `:refuse` at the context that sees both, as
`:arbitrate` already did, and leaves `violations`; under `:arbitrate` a refusal reads the
derivation behind a clash as well as the fact it opposes, and `refuses-assert?` takes the
asserting context. A firing over an inherited claim is placed by the route that places it
highest, a context that disbelieves a `genl` or `genlCx` edge stops reaching over it, and a
firing whose route was defeated is re-derived over any second route its reader reaches.
`IndexStore` gains `unary-sentexes-with-arg` behind index layout 3, `KvBackend` names no
index family, and `ArgColumns` is gone. `commutative`, `commutativeInArgs`,
`commutativeInArgAndRest`, `covering`, `separating`, `partition`, `interArgs` and
`interArgAndRest` join the vocabulary; `watch` refuses an `(and …)` conjunction, one CLI
argument is one form, and `lein cli export --format` takes `text` or nothing.

*Breaks:* `violations`, `contradictions`, `assert`, `:constraints :arbitrate`, `:disjoint`,
`:functional`, `genl`, `check`, `refuses-assert?`, `sentexes-matching`,
`sentexes-in-context`, `IndexStore`, `unary-sentexes-with-arg`, `ArgColumns`,
`arg-scoped-members`, `arg-scoped-intersect`, `arg-agnostic-members`,
`arg-agnostic-count`, `watch`, `lein cli`, `read-arg`, `--format`

## 0.20.0 — 2026-09-17 — "a defeated fact stays believed outside the context that decided the clash, and the belief record is renamed Reasoning"

**42 entries** — 6 Breaking, 1 Refusal, 15 Additive, 20 Fix. A clash's defeated member is
disbelieved only at the vantage that sees the clash and below it, a conclusion follows its
reader so an `except` subtracts what rests on what it hides, `contradictions` takes a
reader, and `do/labeling` commits inside its context so two labelings stand side by side.
The record holding a KB's network, taxonomy and derived atoms is renamed `Reasoning`, its
durable image moves to `<dir>/reasoning/`, and seven extension-point protocols move to
held namespaces the development reloader never re-evaluates. A rule is refused an
`(ist Ctx S)` consequent; `open-kb` takes `:recover? :background`, `belief-status` reports
`:withdrawn?` and `:scoped-vantages`, and `lein cli upgrade` brings a store's images up to
the running build. `store-backend` names the backend a directory was written by, the
daemon, the CLI and the browser open a store under it, and only
`scripts/start-vaelii-dev.sh` turns hot reload on.

*Breaks:* `in?`, `believed?`, `except`, `sentexHandle`, `do/labeling`, `contradictions`,
`belief-image`, `:belief-image`, `belief_image`, `types.belief`, `map->Belief`,
`derived-state`, `belief-fingerprint`, `register-belief-image!`, `:belief-fp`, `Prover`,
`SupportingProver`, `Solver`, `SnapshotSink`, `SnapshotSource`, `KvBackend`, `kv-get`,
`:reload?`, `assert`, `assert-rule`, `check`

## 0.19.1 — 2026-09-14 — "five readers repaired after rules lost their sentence field, and the source digest re-parses only files that changed"

**3 entries** — 3 Fix, each a regression 0.19.0 shipped. Five readers that still asked a
rule record for the `sentence` slot 0.19.0 dropped — the NAT teardown, the index
fingerprint, the retired-spelling filter, the vantage supporter check and the QCN
refuted-pair read — take the `implies` form from `sentence-of` instead, so an index dump's
fingerprint over rules is again the digest earlier releases wrote. The source identity
memoizes each engine namespace's parse and re-reads only a file whose stat and digest
moved, taking a call from 1.1 s to 9 ms. The shipped `CxBiology` stores no
`(hasCapability ?x travelling)` record: the capability hierarchy answers it at retrieval,
where a forward rule had stored a second record and justification per flyer.

## 0.19.0 — 2026-09-13 — "stores reopen from a saved belief image instead of recomputing it, and records drop the fields that repeated their own sentence"

**23 entries** — 5 Breaking, 4 Refusal, 4 Additive, 9 Fix, 1 neither label. A
`:disk-snapshot` KB installs a stored belief image at open in place of a full `recover`,
keyed on the records fingerprint, the source identity and the policies, and declines to an
ordinary recover when any of the three moved. The sentex records stop restating what the
store already holds: a rule map carries no `:sentence` and a literal no `:polarity`, a
justification names its rule once as `:informant` and carries no `:out`, and `sentence-of`
reconstructs each form. `bravely` and `cautiously` classify a labeling's dilemmas with no
ASP backend, a `genlCx` cycle is refused at assert as a `genl` cycle already was, and three
write paths that stored a record no belief-filtered read could find now refuse. Seven hot
paths drop work that changes no answer, an operation log and seal for a `:disk-snapshot`
KB's public writes are built with no entry point that attaches them, and a settle-phase
instrument splits a settle's wall clock
into four cost centres. The engine's `project.clj` names no `vaelii-foreign` coordinate,
so an engine release no longer forces a plugin release.

*Breaks:* `:refuse`, `violations`, `sentex`, `sentexes-matching`, `canonical-sentex`,
`:sentence`, `:polarity`, `bravely`, `cautiously`, `justification`,
`supporting-justifications`, `dependent-justifications`, `vaelii.belief.snapshot`,
`genlCx`, `assert-inert`, `cardAtMost`, `cardAtLeast`

## 0.18.1 — 2026-09-11 — "every entry point refuses an out-of-range value by name, and the upper ontology splits things into spatial and temporal"

**14 entries** — 2 Refusal, 4 Additive, 6 Fix. Every bounded entry point refuses a value
outside its domain by name, reading one shared domain table, and `assert-inert` refuses an
open sentence. The upper ontology divides `thing` by space and time, renames
`spatial_thing` and `temporal_thing` to `spatial` and `temporal`, and adds a `CxUniverse`
collector context. A process-wide cache profile scales every derived cache's bound, and a
memory-pressure guard the servers install shrinks the caches as the old generation fills
and grows them back as it drains. A reified NAT or context constant is named by the
SHA-256 of its expression, so the same expression reifies to the same constant across
processes, and the one-shot clingo solve injects its ground program through the backend
accessors rather than a temp file.

*Breaks:* `:counters?`, `:believed?`, `:max-cost`, `:max-depth`, `:max-term-growth`, `add-evaluatable`, `assert-inert`, `describe`, `why-not`, `spatial_thing`, `temporal_thing`

## 0.18.0 — 2026-09-09 — "argument-type declarations create the types they constrain, and rules forward-chain only when asked to"

**16 entries** — 3 Breaking, 1 Refusal, 9 Additive, 3 Fix. Assertive argument types become
the default reading: an `arg` / `genlArg` / `interArg` declaration mints the type it
constrains rather than only testing for it. A bare `implies` rule defaults to `:backward`
and materializes nothing, and `set/forwardRule` adds forward chaining to the backward use
rather than replacing it, so a rule forward-chains only where its author asks. The arity
vocabulary gains a runtime floor — a variable-arity application below its `arityMin` is
refused — and `admitsArgnum` answers a position query from the declared arity. New
declaration vocabulary types a whole variable-arity tail (`args`, `argsGenl`, `argAndRest`,
`argAndRestGenl`) and names an `intersection` kind that derives its taxonomy edges, and new
readers report the brave and cautious status of a labeling dilemma, a cardinality bound over
ASP choice heads, and the subsumption status of every type pair. A state-of-affairs and
causality cluster joins the upper ontology in CxAbstract.

*Breaks:* `VAELII_ASSERTIVE_ARG_TYPES`, `(implies` asserted bare, `set/forwardRule`,
`arityMin`, `(lessThan`, `(greaterThan`, `(termsRelated`, `(functionCorrespondingPredicate`,
`vaelii.impl.llm.protocol/Provider` (now `vaelii.host.llm.protocol/Provider`; the
entry was added after the release)

## 0.17.0 — 2026-09-06 — "arity becomes declared vocabulary on every relation, and declarations stop restating what they already imply"

**14 entries** — 1 Breaking, 4 Refusal, 4 Additive, 5 Fix. A declaration that restates
what the taxonomy already concludes turns that conclusion into a precondition, so the
arrival order of two assertions decides which facts a KB holds. Four entries retire such a
declaration — on `genl`, on fifteen unary marks, on six arity marks, and in the `predAll`
pair's third argument — and the arity vocabulary underneath is rebuilt so `relation` is
the common parent of `predicate` and `function` and every relation lands in exactly one
arity policy. `predAllSpecified` and `predSpecifiedAll` go binary and derive the filler
type from the predicate's own slot contract. Three composite function marks — `injection`,
`surjection` and `bijection` — arrive as one declaration each, a `genlCx` edge's merge
sweep stops growing with the KB, and a late `symmetric` declaration folds a mirrored pair
no earlier version could fold.

*Breaks:* `(predAllSpecified`, `(predSpecifiedAll`, `specified-violations`,
`all-specified-violations`, `(binary_predicate P)` beside `(variable_arity P)`,
`:arg-type`, `*assertive-arg-types?*`, `VAELII_ASSERTIVE_ARG_TYPES`,
`(genlArg genl 1 thing)`, `(arg symmetric 1 predicate)`, `(arg functional 1 predicate)`

## 0.16.0 — 2026-09-04 — "the predAll quantifier family, refusals that carry a type, and declarations that apply to facts already stored"

**18 entries** — 3 Breaking, 1 Refusal, 7 Additive, 7 Fix. The `predAll` quantifier
family lands in all eight cells. Three refusals stop answering with the wrong keyword:
an unpinned indeterminate term is not provably `different` from anything, a missing
adapter is not an unknown backend, and a wrong operand count is not an unknown option.
Declarations arriving after the facts now reach them — a `(symmetric P)` mark folds
records already stored, a computed `genlCx` edge runs the reconcilers a stated one runs,
and `quotedArg` is answered along the `genl` closure. Every refusal declares what its
`ex-data` carries, and a throw that drops a key fails the build.

*Breaks:* `(different`, `indeterminate_term`, `:unknown-backend`, `:sqlite`, `:pg`,
`:unknown-option`, `:not-stratified`

## 0.15.0 — 2026-09-01 — "definitions that compute their own answer, and two renames"

**7 entries** — 2 Breaking, 5 Additive. Definitional membership is answered at query
time rather than only by a forward rule. Two renames: the sentex polarity slot is
`:polarity`, and the `AtomicSentex` record is `LiteralSentex`. A unary predicate is
snake_case and `assert` enforces the spelling in both directions, which retired the
camelCase marks. CxCore names the expression kinds and gains a curation vocabulary.

*Breaks:* `unaryPredicate`, `reifiableFunction`, `abduciblePredicate`,
`closedExtentPredicate`, `disjointMetatype`, `siblingDisjoint`, `warmBlooded`, `:truth`

## 0.14.0 — 2026-08-29 — "the index image becomes a storage backend, and the heap it no longer needs"

**10 entries** — 1 Refusal, 1 Additive, 5 Fix. The mapped index image becomes a backend
of its own, `:disk-snapshot`, rather than a property of the disk store, and stops
carrying the argument roots into heap. The disk store's live-handle sets become
compressed bitmaps. The writer refreshes a drifted image mid-life and can be told not
to. A `functionalInArg` declaration arriving after the facts it convicts is reported
rather than silently late. Neither adapter shipped at this version; both stayed at
0.13.0.

*Breaks:* `vaelii.index.snapshot`, `:argument-family-ceiling`

## 0.13.0 — 2026-08-25 — "calendar time, joined queries, and entry points that refuse invalid input"

**95 entries** — 5 Breaking, 14 Refusal, 32 Additive, 22 Fix. The largest release:
calendar time, joined queries and a sweep through the entry points that refuse.
`CxChange` ships an event calculus, calendar constructors give a date its own endpoints
so it orders itself, and a metric constraint narrows an interval relation. `or` is
accepted in a rule antecedent, stored as one rule per alternative, and refused as a
goal. Every search entry point takes a bound and the daemon holds them to its ceiling.
Fourteen refusals close inputs whose acceptance stored junk, and the `:disk` and
`:pg-disk` pairings are renamed to say that both halves are out of core.

*Breaks:* `:disk`, `:pg-disk`, `VAELII_TEST_BACKEND=disk`, `edit!`,
`edit-with-consequences!`, `apply-proposal!`, `contexts`, `count-in-context`,
`contextDenotingFunction`, `lein cli load`, `prove`, `provable?`, `query`, `argue`,
`forward-chain`, `ask`, `ask?`, `query-plan`, `abduce`, `sentexes-matching`,
`handle-of`, `assert`, `load-text!`, `lein cli assert`, `unaryPredicate`,
`binaryPredicate`, `ternaryPredicate`, `/kbs`, `lein serve --listen <flag>`,
`vaelii.client/client`, `:timeout-ms`, `:token`, `dereference`, `resolve-by-locator`,
`set-trust!`, `trust-of`, `display-name-of`, `:reserved-family` (a dense index past its
`(predicate, position)` ceiling is `:argument-family-ceiling`), `do/label` over an
`assumptionRule` with a negated head (`:choice-head-not-positive`); these two entries
were added after the release

## 0.12.0 — 2026-08-23 — "query contexts, bulk loading, and types for literal values"

**99 entries** — 3 Breaking, 3 Refusal, 7 Additive, 5 Fix. Query contexts, bulk loading,
and a literal's type. `resultIsa` and `resultGenl` become `result` and `genlResult`; the
four function marks classify what they mark, and the reifiability criterion is written
down. A records read stays lazy, and a proof's witness is one of its bindings. Three
reads that could not answer the question stop answering empty. First release of the two
adapters, `com.vaelii/postgres` and `com.vaelii/sqlite`, each at this version.

*Breaks:* `resultIsa`, `resultGenl`, `reifiableFunction`, `unreifiableFunction`,
`quotingFunction`, `contextDenotingFunction`, `ist`, `:proof?`, `?ctx`,
`qualitative-network`, `possible-relations`, `:arg-type`, `:quoted-arg-type`, `result`,
`genlResult`, `:arg-genl`, `character_string`, `:pg-disk`, `:dir`,
`:stale-index-records`, `register-modal-predicate!`

## 0.11.0 — 2026-08-22 — "contradiction solving, arrival order, and the durable log"

**67 entries** — 2 Breaking, 4 Additive. Contradiction solving, arrival order, and the
durable log. `antiTransitive` convicts the chain it forbids rather than being declared
and deferred. Definitional collection relations tie membership to a defining condition,
and sibling disjointness lets a collection's specializations separate themselves, with
an escape hatch for a pair that must overlap. A computed predicate or function is
registered in one line.

## 0.10.0 — 2026-08-20 — "more than one agent over one knowledge base"

**9 entries** — 4 Additive. Koinii: several agents coordinate over one shared knowledge
base, with belief projection for what each agent holds true. A context can be a reified
function application whose `genlCx` edges compute themselves. Mention-opacity arrives —
a quoting function reads its argument by spelling — and `quotedArg` types an argument
against a syntactic type. The `argIsa`, `argGenl` and `interArgIsa` spellings become
`arg`, `genlArg` and `interArg`.

## 0.9.0 — 2026-08-17 — "the truth-maintenance network defaults to dense"

**15 entries** — 5 Breaking, 8 Additive. The dense truth-maintenance network becomes the
default and gives a concurrent reader a consistent view. Four relation properties are
enforced rather than documented. A subsumption rests on its strongest route rather than
its shortest. An algebraic property becomes one predicate instead of a mark and a twin,
which retired the `...Predicate` spellings.

*Breaks:* `defeat-class`

## 0.8.0 — 2026-08-14 — "predicates inherit down the hierarchy"

**50 entries** — 1 Breaking, 1 Additive. Predicates inherit down the hierarchy. A KB
whose declared hazards are unresolved refuses writes rather than accepting them
unchecked, and a derived record's teardown is refused where belief was never built.
`check` and `check-edit` answer for the entry point they mirror. Five refusals close
recovery paths that believed records the store did not hold.

*Breaks:* `:unrecovered-kb`, `write-hazards`, `note-hazards!`, `contradictions`,
`violations`, `:constraint-exposure`

## 0.7.0 — 2026-08-12 — "contexts get a single naming convention"

**2 entries.** Contexts get one spelling. A context name is `Cx`-prefixed rather than
`Context`-suffixed, and the context-transitivity predicate is `genlCx`.

## 0.6.0 — 2026-08-12 — "stored rules become first-class"

**22 entries** — 2 Breaking, 4 Refusal, 2 Additive. Stored rules become first-class: a
rule can conclude a rule, and a rule carries a handle, TMS support and retraction with
no rule-specific machinery. A capability claim about a kind is `capabilityType` and
about a member is `hasCapability`. A NAF guard written as a conjunction now guards, and
the strictest policy stops being the leakiest.

## 0.5.1 — 2026-08-11 — "faster writes, and more of the engine exposed to monitoring"

**15 entries.** Faster writes, more to watch. A settle pays for the region it moved
rather than for what the KB holds. The arbitrating half of a bounded pass says when its
budget stopped it. Four places where arrival order decided an answer are closed.

## 0.5.0 — 2026-08-07 — "operating the engine as a service"

**23 entries.** Operating the engine as a service. The daemon authenticates and refuses
to bind an address without a token. One space number names a KB's stores, `:space`,
replacing the separate record and index spellings. `context-size` becomes
`count-in-context`, `different` descends into compound arguments, and a name can carry a
sense and a lexeme.

*Breaks:* `:record-space`, `:index-space`, `docs/storage.md`

## 0.4.0 — 2026-08-05 — "correctness fixes against the invariants"

**33 entries.** Correctness fixes against the four invariants. A conjunctive query could
answer nothing while each of its conjuncts answered, and no longer does. `assert`
refuses a sentence that is not an s-expression, an `exceptWhen` query's literals are
held to the naming invariants, and an `edit!` batch key nothing reads is refused.

## 0.3.0 — 2026-08-04 — "a type on every refusal"

**29 entries.** A type on every refusal: every `ex-info` the engine throws carries a
`:type`, and the daemon's refusal keywords become plain. Both servers hold one
request-body ceiling, and the browser serializes its writes. An `ist` form must have
exactly three elements.

## 0.2.0 — 2026-08-03 — "the public API boundary is drawn"

**17 entries.** The public API boundary is drawn — six public namespaces, everything
else `vaelii.impl.*` and free to change. Every handle-taking function refuses a
non-handle. `close!` releases a durable KB's directory, an argument-constraint refusal
names its convicting declaration in content order, and the five sweeps start running in
CI.

## 0.1.0 — 2026-07-31 — "the first release"

The first public release.

## 2026-07-19 .. 2026-07-30 — the pre-release dailies

Twelve dated entries before versioning began, one per day of the initial build: the
whole stack on day one (2026-07-19), then order independence made an invariant, equality
and a sudoku solved, sound negation as failure, performance fixes and an operational
surface, denser storage measured first, OpenCyc in the engine's own format, reads scoped
to the asking context, aggregation over query results, the gate (lint, suite and
scaling), one entry point for backward chaining, and declarations that re-check what
they change (2026-07-30).
