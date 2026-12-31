# Changelog

Notable changes to `vaelii`, newest first. Versions follow
[semantic versioning](https://semver.org/spec/v2.0.0.html); pre-1.0, a **Breaking**
entry raises the minor. What each class means, and why a **Refusal** is patch-eligible,
is [CONTRIBUTING.md §3](CONTRIBUTING.md).

**Releases before 0.38.0 are summarized rather than reproduced.** Each one
keeps its title and its class census, and each one from 0.14.0 on keeps every
`*Breaks:*` token, so an upgrade across those releases is still a grep for the name you
call; 0.8.0 through 0.13.0 keep a subset. The full entry prose for a
released version is in this file's git history, at the tag of the release that shipped
it — `git show v0.16.0:CHANGELOG.md`.

## Unreleased

### Additive: shipped ontology

- **`operational`, `busted` and `permabusted` state whether a thing can do what its kind
  does, at a time.** `abstract.txt` declares all three below `causal`. `operational` and
  `busted` are time-varying, and `permabusted` is a `busted` that is `stable_once_true`.
  `operational` means able to operate, whether or not operating at that moment: a
  seaworthy ship at a dock is operational, and so is an animal asleep.
  `(diachronicallyDisjoint operational busted)` refuses the two of one thing at one time.
  `orthogonal` records that neither type is disjoint from or a genl of the other; a car
  broken down and repaired is each in turn. A thing is in none of the three states before
  it begins to exist, and a permabusted thing stays permabusted after it ceases to exist,
  as a dead organism stays dead; `startDate` and `endDate` state its existence.
  `life.txt` declares `(intersection alive operational organism)`, so an operational
  organism is alive, and `(genl dead permabusted)`, so a dead organism is busted for good.
  The converse, that a permabusted organism is dead, is an inert rule, and `dead`'s
  `implementationNote` says why ([#391](https://github.com/vaelii/vaelii/issues/391)). An
  organism busted at a time is permabusted then: an organism in cardiac arrest whose heart
  can still be restarted still operates as an organism, so it is not busted. That rule is
  inert for the same reason.
  CxBiology's `alive` default and its denial of `alive`
  now read `busted` rather than `dead`, so a busted organism, dead or not, is not
  concluded alive. CxBiology acknowledges the rule pair the intersection forms with that
  denial. An argument constraint naming `operational` on a time-varying relation concludes
  it only in the slice the tuple holds in. A drive entered after the driver's death
  concludes the driver alive on the day of the drive. A drive on a later day is
  refused. The default still concludes an organism alive, and so operational, in a slice
  after its `endDate` when no death or busted state is stated: the existence bound reads
  only time-invariant types ([#390](https://github.com/vaelii/vaelii/issues/390)). The disjointness audit over the starter reads 45,451 pairs, 37,282 disjoint
  (82.03%) and 3,577 unknown (7.87%).
  *Migration:* none.

### Fix: inference

- **A monotonic denial of a separation conflicts with a separation derived through
  `:monotonic` `genl` edges.** `(not (disjoint A B))` beside `(disjoint C B)` and
  `(genl A C)` at `:monotonic` now places a `(contradicts …)` over the denial and the
  supports, as it does beside a stated `(disjoint A B)`. The conflict arrives in either
  order and names the support handles. Retracting one support keeps the conflict while
  another route stands, and a `:default` `genl` edge or `disjoint` declaration forms no
  derived clash. [nmtms.md](docs/nmtms.md#the-nogood-families)
  ([#371](https://github.com/vaelii/vaelii/issues/371))
  *Migration:* none.

### Fix: performance

- **A `genlCx` move finds its displaced placements without comparing every pair.** For each
  reader, the sweep asks whether one of the contexts it meets sees all the others. It now
  finds that context in one pass and checks it once, and it skips the ancestors of a context
  already covered. The placements found are unchanged.
  [contexts.md](docs/contexts.md#one-context-move)
  ([#404](https://github.com/vaelii/vaelii/pull/404))
  *Migration:* none.
- **A term's cover nogoods no longer grow with the pairs of its memberships of one type.**
  A cover refuted through separations took a denier for each part on its own, so two
  memberships of one type joined one nogood beside the smaller nogoods holding either. Each
  choice now takes one denier per type and polarity. Belief is unchanged. `conflicts` and
  `contradictions` no longer list the larger member set. Two types a
  `siblingDisjointException` exempts keep every choice.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none.
- **A KB with many stored `genlCx` edges reopens without planning each edge again.** On a
  restart every stored `genlCx` edge counts as newly believed, and the subsumed-mint sweep
  planned each one to look for placements it had left stale. The sweep now reads the
  support of each stored mint first, and plans the edges only when one of them is stale.
  The placements blocked and withdrawn are unchanged.
  ([#403](https://github.com/vaelii/vaelii/pull/403))
  *Migration:* none.
- **The contexts where a set of contexts meet are found in one pass over the `genlCx`
  edges.** `taxonomy/meet-closure` labels each context with the most specific member or meet
  it sees, in place of comparing every pair of the set to a fixpoint, so a chain of n
  contexts costs no n² comparisons. A set with few pairs for the size of the KB is still
  compared pair by pair, as is every set while the relation holds a cycle or an `except`
  reaches a `genlCx` edge. The answer is unchanged.
  [contexts.md](docs/contexts.md#how-the-closure-is-computed)
  ([#399](https://github.com/vaelii/vaelii/pull/399))
  *Migration:* none.

### Internal: performance

- **A settle shares ancestor walks across `genlCx` moves.** When several edges move at
  once, the sweeps can read the same reader's ancestors from one walk while the forward
  map holds still. Each move still walks without its own excluded edges.
  [contexts.md](docs/contexts.md#one-context-move)
- **A batch of `genlCx` moves shares the walks that leave its edges out.** Each drain,
  argument check and mint sweep walks a reader's ancestors without the batch's edges once,
  in place of once per move. Any `genlCx` sentence stored in both polarities keeps those
  walks local to each move. The gain of each move is unchanged.
  [contexts.md](docs/contexts.md#one-context-move)

## 0.38.0 — 2026-12-23 — "`agent` and `party` in the upper ontology, hosted objects and media causal, `unbounded_arity` and the retirement of `arityMax`, one rule for asymmetric converses and membership nogoods, a fork following its base and `preview`'s `:read` function"

| Area | Change |
|---|---|
| shipped ontology | `agent`, `party` and `software_agent`; `running_software` replaces `computational_system`; hosted objects and media causal; `computer_program` a `conceptual_work`; filesystems, mount namespaces and execution environments; `desires`; `holdsSince`/`holdsFor` to an observation watermark; `holdsReadyLatch` retired |
| inference | asymmetric converse from one rule; membership nogoods, `:grounds` and cover denials from one rule; a ground `genl` read completes and stops on the heap mark; `unbounded_arity` replaces `variable_arity`; `arityMax` retired; `try-assert` refuses related-type `disjoint`s and reads an exact length binding as its class; reflexive equality cycles refused; `argue` on denials; `ConjunctiveProver`; `BackingProver` and `BackingContexts`; `remove-prover`, `registered-provers`, `remaining-ms` and `:backed-excluded`; `abduce` granted specs; `negate`; `why-not` at the asked context; `preview` `:read` |
| time | membership-fluent audit; a result membership and `pull_request` existence-bounded; `holdsSince` and `holdsFor` under the default cost planner |
| storage | a fork follows its base's writes, adopts duplicates and merges back with `merge!` |
| integrity | `:unstated-unbounded-kind`; `:missing-arg` arity `:unbounded`; `:undeclared-term` reads a context by spelling |
| browser | Assert in the term bar; left-right drawings; graph pan and fit; 20ch Browsed panel; disclosure caret; hidden derived rows counted |
| performance | settle re-check memos; `genl` edge move reads only where it can move; N5 and tuple-mark sub-keys recomputed at read |
| tooling | `lein test-matrix --owed` runs every owed configuration; greenshift history for pushes and pull requests; `VAELII_TEST_VERDICTS`; `:covered-by` on register rows; `lein gate` reports |

Eleven entries are **Breaking** and four are **Refusal**. Each carries its own
`*Migration:*` line, and the table indexes them by what a 0.37.0 caller changes.

| If your code… | Then |
|---|---|
| asserts a claim preserved to a converse under an `asymmetric` or `anti_symmetric` mark, or relies on `same-class?` for an `anti_symmetric` pair across a swap edge | a `:default` preserved claim is stored and undercut as a `:default` claim is; a known-true one is refused; a monotonic `anti_symmetric` pair across a swap edge derives the equality and `same-class?` merges it |
| relies on a `siblingDisjointException` to exempt a `diachronicallyDisjoint` pair, or a cover the exception does not change | the exception exempts neither; `conflicts` and `contradictions` report the diachronic dilemma, and its defeat is in force where the exception is stored |
| matches `:violation :arg-type` on a refused `arity` write, or asserts `(arity P N)` after the exact class or an `unbounded_arity` membership | match `:violation :disjoint` too; a second exact length is still `:functional`; a store keeps the rows it holds, and `recover` rebuilds the same clash and pair |
| catches `:cover` from `try-assert` for a sentence whose cover member set a `:disjoint` or `:supertype` nogood holds | `try-assert` stores the sentence; `:opposing-handles` names every other stored member of the nogood in content order |
| reads a membership clash report's `:grounds` | `clashes/clash-grounds` reads `membership/membership-routes`, so a report names the declarations its placement's routes read and a cover route a separation above the cover's whole subsumes names no ground |
| reads a pull request, a hosted repository, a Discord message, a communication channel or a hosted media file as `information` or `acausal` | state the content as `information` and relate the object to it with `carries`; `hosted_object` is `causal`, `aspatial`, and disjoint from `organization` and `sempiternal`; a kind stated `acausal`, or a `hosted_object` stated `spatial`, is now a clash |
| queries `media_resource` as a `digital_artifact`, or puts a `resourceUrl` on an `image` or `video` | `media_resource` is a `hosted_object` and `causal`; `image` and `video` stay `information` below `digital_artifact` and are reached through `carries`; a `media_resource` stated `spatial` is a clash |
| reads `(causal ?tool)` of a software tool, or asserts a non-temporal thing in a tool position | `software_tool` is below `computer_program` and reads `acausal`; a run of a tool is `running_software`; position 2 of `agentHasTool` and position 1 of `toolEnablesAbility` take `temporal` |
| names `computational_system` | replace it with `running_software`; `upgrade --sync` rewrites a stored premise that names the old spelling |
| queries `holdsReadyLatch` | replace it with `(able ?x (MergeAccessFn ?r))`, `(pullRequestOf ?r ?n ?pr)` and `(ready_pr ?pr)`; a stored `holdsReadyLatch` fact can be retracted |
| matches `:arity :variable` on a `:missing-arg` finding | match `:arity :unbounded` |
| writes a `disjoint` over two types a `genl` path relates, or a `genl` edge or cover that completes the path, with `try-assert` | `try-assert` refuses it as `:definitional-clash` with `:violation :disjoint-related`; `assert` stores it and places one nogood per declaration over the interval of believed edges at each reader |
| writes a forward rule concluding `equals`, `sameAs` or `rewriteOf` from a rule that negates a `reflexive` predicate | the rule set is refused `:not-stratified` in every arrival order; break the cycle, or conclude the equality with a `set/backwardRule` where no stored merge is meant |
| names `variable_arity`, `variable_arity_predicate` or `variable_arity_function` | rename to `unbounded_arity`, `unbounded_arity_predicate` and `unbounded_arity_function`; `upgrade --sync` rewrites stored premises; state `(unbounded_arity_predicate P)` or `(unbounded_arity_function F)` where the kind class followed from the membership |
| states an `arityMax`, or an `arityMin` of a fixed-arity relation | split the relation into fixed-arity relations, one per argument it may take, and retract its `arityMax` premises; drop an `arityMin` of a fixed-arity relation, which `try-assert` refuses as `:arg-type` |

### Breaking: inference

- **One rule answers the asymmetric converse.** `tuple/opposing-converses` answers the
  claims whose converse
  opposes a tuple under the `asymmetric` or `anti_symmetric` marks, over the `genl` and
  swap edges; the index, `inherit/converse-claim` and `checks/asymmetry-problems` call
  it. A preserved claim opposes only when its strongest reading is known-true, so a
  `:default` general claim preserved to a converse no longer refuses a write at
  `try-assert` and is undercut as a `:default` claim is. A preservation declaration on
  the sentence's predicate under a super-predicate's `asymmetric` mark, and a converse
  across a `genlInverse` or `inverse` edge, are now reported, refused and paired. A
  monotonic `anti_symmetric` pair reached across a swap edge now derives the equality, so
  `same-class?` merges it. The tuple index, `tuple/routes` and `tuple/kind-of` read the
  signed closure for converse marks. The checks probe each parity a marked predicate is
  reachable at. [inherit.md](docs/inherit.md),
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none; `try-assert` stores a `:default` preserved converse and refuses a
  known-true one.
  *Breaks:* `try-assert`, `contradictions`, `conflicts`, `:asymmetric`, `same-class?`

- **A `siblingDisjointException` exempts no `diachronicallyDisjoint` pair, and a cover
  only where the exception removes a conviction the reader would otherwise read.**
  `membership/exempt-at?` returns false for a diachronic pair and for a cover no exception
  changes.  A placed diachronic dilemma is reported and its defeat is in force where an
  exception over the pair is stored.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none; `conflicts` and `contradictions` report a diachronic dilemma an
  exception previously suppressed.
  *Breaks:* `conflicts`, `contradictions`

- **`try-assert` refuses an exact length binding where it refuses the class the binding
  spells** ([#296](https://github.com/vaelii/vaelii/issues/296)). `(arity P N)` states what
  the exact class `(relationTypeByArity C N)` maps `N` to states, so `try-assert` reads the
  binding as `(C P)` and refuses it as `:definitional-clash` `:violation :disjoint`, as it
  refuses `(C P)`. Fixes #296: after `(unbounded_arity_predicate P)`, `(arity P 2)` is
  refused as `:disjoint`, where it was refused as `:arg-type`. A second exact length of
  `P` is still refused as `:functional`. `(arity P 3)` after
  `(binary_predicate P)` is refused as `:disjoint`, where it was stored. `assert` stores
  each write as it stores the class, and the settle reports the clash and the
  `:arity-descension` pair. A `genl` edge between two predicates whose exact lengths differ
  is still stored by `try-assert` in either arrival order, with the pair. The shipped
  classes stop at five, so an `N` above five spells no membership. After an
  `unbounded_arity` membership it is refused as `:arg-type`. After an exact class it is
  stored with the pair.
  [taxonomy.md](docs/taxonomy.md#arity)
  *Migration:* a caller matching `:violation :arg-type` on a refused `arity` write
  matches `:disjoint` too. A store may already hold an exact length beside an
  `unbounded_arity` membership, or beside a different exact class. It keeps them: recover
  and `upgrade` rebuild belief from the records without the write-time refusal, and the
  settle places the same clash and pair. A restore that replays a logged `try-assert` of
  such a write finds it refused and a stored record no frame accounts for, so it declines
  and the store opens with the caller's `:recover?`.
  *Breaks:* `try-assert`, `:arg-type`

- **A cover refutation whose member set a `:disjoint` or `:supertype` nogood holds is that
  nogood, not a `:cover`.** `checks/cover-problem` skips a cover member set another
  membership arm holds, reads the sentence under assertion as an entry, and excludes a
  membership of the held membership's own type as a denier of another part.  `try-assert`
  stores such a sentence where it refused it as a bare `:cover` violation, and `assert`
  stores it.  `:opposing-handles` names every other stored member of the nogood, in content
  order.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none; `try-assert` no longer throws `:cover` for a sentence whose cover
  member set another membership nogood holds.
  *Breaks:* `:cover`, `try-assert`

- **A membership clash report's `:grounds` are the declarations its placement's routes
  read.** `clashes/clash-grounds` reads `membership/membership-routes` for a `:disjoint`,
  `:diachronic`, `:supertype` or `:cover` report at each vantage, so a cover route a
  separation above the cover's whole subsumes names no ground. `clashes/separated-cover-keys`
  is deleted.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none; a report's `:grounds` no longer name a cover declaration of a route
  the placement left out.
  *Breaks:* `:grounds`

### Breaking: shipped ontology

- **A pull request, a hosted repository, a Discord message and a communication channel
  are causal.** People act on each of them, and each stays one object while its content
  changes. `CxTra.txt` adds `hosted_object`, an object that running software creates
  and holds, which people act on through it. It is placed below `causal`, `aspatial` and
  `intangible`, and stated disjoint from `organization`; `aspatial` keeps it apart from
  `person`, `running_software` and `hollow`, which are spatial. `(hostedBy ?object ?system)` relates a
  `hosted_object` to the `running_software` that hosts it. `pull_request`,
  `forge_repository`, `discord_message` and `discord_channel` are placed below
  `hosted_object`, and the first three no longer below `digital_artifact`. So none of
  them, nor `open_pr`, `merged_pr`, `closed_pr`, `draft_pr` or `ready_pr`, reads
  `information` or `acausal`. `hosted_object` is stated disjoint from `sempiternal`, which
  also keeps it apart from `situation`, so it and its kinds stay existence-bounded at position 1, as they were through
  `digital_artifact`; `discord_channel` becomes existence-bounded too.
  `communication_channel` is placed below `causal` in place
  of `acausal`, and stated disjoint from `situation` and `organization`. CxTra states
  `(not (genl communication_channel hosted_object))`: a mailing list or a telemetry link
  need not be hosted. The content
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

- **A software tool is a program, and a tool position takes a `temporal` thing.**
  `CxTra.txt` places `software_tool` below `computer_program` and no longer below
  `running_software`, so a software tool and its specs read `acausal`. A run of a tool is
  `running_software`, and an invocation is an event; both stay `causal`. Position 2 of
  `agentHasTool` and position 1 of `toolEnablesAbility` declare `temporal` in place of
  `causal`. A tangible tool and a program are both accepted there. A number is
  atemporal, and is convicted there.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* a query that read `(causal ?tool)` of a software tool reads its run, a
  `running_software` related to the tool by `runsProgram`.
  *Breaks:* `software_tool`, `agentHasTool`, `toolEnablesAbility`

- **CxTra renames `computational_system` to `running_software`.** `running_software` is a
  program running: an execution of a computer program in progress. Its genl edges, its
  rigidity mark and its separations are unchanged. `resources/renames/unreleased.edn`
  records the rename, so `upgrade --sync` rewrites a stored premise that names
  `computational_system`.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* replace `computational_system` with `running_software`.
  *Breaks:* `computational_system`

- **`holdsReadyLatch` is removed.** `CxTra` no longer declares it, and
  `resources/renames/unreleased.edn` retires it. Whose call a pull request waits on is
  read from the merge grant: a ready pull request, not yet merged, of a repository where
  `(able ?x (MergeAccessFn ?repository))` holds waits on ?x.
  *Migration:* replace a query of `(holdsReadyLatch ?x ?r)` and a draft with
  `(able ?x (MergeAccessFn ?r))`, `(pullRequestOf ?r ?n ?pr)` and `(ready_pr ?pr)`; a
  stored `holdsReadyLatch` fact can be retracted.
  *Breaks:* `holdsReadyLatch`

### Breaking: integrity

- **A `:missing-arg` finding names an unbounded-arity predicate's arity `:unbounded`.**
  The `:arity` value of a `:missing-arg` finding is the predicate's exact length or
  `:unbounded`, where it was `:variable`, following the `unbounded_arity` spelling.
  [integrity.md](docs/integrity.md#what-a-missing-arg-finding-means)
  *Migration:* a caller matching `:arity :variable` on a `:missing-arg` finding matches
  `:arity :unbounded`.
  *Breaks:* `:missing-arg`

### Refusal: inference

- **`try-assert` refuses a `disjoint` over two types a `genl` path relates, and a `genl`
  edge or cover that completes a path between a stored `disjoint`'s arguments.** The
  sentence is refused as `:definitional-clash` with `:violation :disjoint-related`,
  `:clashes-with` naming the route's edges or the stored declaration, and `:detail`
  holding `:types` and `:count`. Accepting the sentence stored two declarations whose
  conjunction cannot hold. `assert` stores the write and places one nogood per
  declaration over the interval of believed edges at each reader.
  [nmtms.md](docs/nmtms.md#declarations-over-related-types),
  [api.md](docs/api.md#refusing-a-clash)
  *Migration:* none; a `try-assert` of the second sentence now throws, and `assert`
  stores it as before.
  *Breaks:* `:disjoint-related`

- **A rule concluding an equality closes a cycle through a reflexive read.** `(reflexive R)`
  answers `(R a b)` where `a` and `b` name one equality class, so a stored merge adds to
  the extent of `R` and of every predicate above it. The stratification check read no
  `reflexive` mark, so a rule negating `R` and a forward rule concluding `equals` from
  what the first concludes were both stored. A merge the second rule stored then withdrew
  the first rule's conclusion, and belief depended on arrival order. Each such rule set is
  now refused `:not-stratified` in every arrival order. The fact that arrives last is
  refused too: a `reflexive` mark, a `genl` edge above a reflexive predicate, and a `genl`
  edge that puts a concluded predicate under an equality relation. A derived mark or edge
  that closes such a cycle is dropped. Re-asserting a backward-only rule as forward is
  checked with the rule's stored exceptions. A `set/backwardRule` concluding an equality
  stores no merge and closes no such cycle.
  [exceptions.md](docs/exceptions.md#the-graph)
  *Migration:* break the cycle, or conclude the equality with a `set/backwardRule` where
  no stored merge is meant.
  *Breaks:* a forward rule concluding `equals`, `sameAs` or `rewriteOf` from a rule that
  negates a `reflexive` predicate

- **`unbounded_arity`, `unbounded_arity_predicate` and `unbounded_arity_function` are the
  one spelling of a relation released from one exact length.** `variable_arity`,
  `variable_arity_predicate` and `variable_arity_function` are gone from `core.txt`, with
  their declarations, comments, inert intersection rules and
  `(partition relation fixed_arity variable_arity)`.
  `(partition relation bounded_arity unbounded_arity)` and `(genl fixed_arity bounded_arity)`
  keep `fixed_arity` apart from `unbounded_arity`. Each unbounded kind is an arity binding:
  forced-monotonic, decontextualized and a `definitional_predicate`, and the retraction of
  its forcing is refused. `(genl associative unbounded_arity_function)` classifies an
  associative relation as an unbounded-arity function. `(orthogonal not_assertible associative)` is
  retracted: an associative relation is a function, so it is disjoint from `not_assertible`. The rules stating `unbounded_arity_predicate` and `unbounded_arity_function`
  as the intersections of `unbounded_arity` with `predicate` and `function` are inert, as
  the `fixed_arity` ones are. A relation that is `unbounded_arity` and a `predicate` or
  `function` is not concluded a member of the kind class, and every shipped member states
  its membership. `resources/renames/unreleased.edn` records the three renames, so
  `upgrade --sync` rewrites a stored premise that names an old spelling.
  [taxonomy.md](docs/taxonomy.md#relations-and-arity-policy)
  *Migration:* rename `variable_arity` to `unbounded_arity`, `variable_arity_predicate` to
  `unbounded_arity_predicate` and `variable_arity_function` to `unbounded_arity_function`
  in KB text, rules and queries.
  State `(unbounded_arity_predicate P)` or `(unbounded_arity_function F)` for a relation
  whose kind class followed from its `unbounded_arity` membership and its kind.
  `kb-integrity`'s `:unstated-unbounded-kind` pass names each such relation.
  *Breaks:* `variable_arity`, `variable_arity_predicate`, `variable_arity_function`

- **`core.txt` retires `arityMax`: a bounded range of lengths is unsupported.** A relation
  whose length may be any of several bounded values takes optional arguments, and a rule
  over it is written once per length. `arityMax`, its forcing and the `admitsArgnum`
  backward rule that read it are gone from `core.txt`. `(arg arityMin 1 unbounded_arity)`
  narrows `arityMin` to an `unbounded_arity` relation. `bounded_arity` stays, the partner
  of `unbounded_arity` in the partition of `relation`.
  `resources/renames/unreleased.edn` lists `arityMax` as retired. The starter load warns of
  a stored premise that names it.
  [taxonomy.md](docs/taxonomy.md#relations-and-arity-policy)
  *Migration:* split a relation that states an `arityMax` into fixed-arity relations, one
  per argument it may take, and retract its `arityMax` premises. `upgrade --sync` lists
  them. `try-assert` refuses an `arityMin` of a fixed-arity relation as `:arg-type`, and
  `assert` stores it and concludes the relation `unbounded_arity`. Drop such an
  `arityMin`: the relation's exact length states its floor.
  *Breaks:* `arityMax`, `arityMin`

### Additive: core

- **`preview` takes a `:read` function of the KB with the batch in force.** The function
  is called as `(f kb contexts)` after the settle and before the rollback, and its value
  is returned under `:read`; `contexts` are the contexts the batch writes in, in content
  order. Every write is taken back whatever the function returns or throws.
  [preview.md](docs/preview.md#reading-inside-the-preview)
  *Migration:* none.

### Additive: inference

- **A federated prover declares its backed predicates through `BackingProver`, and the
  engine refuses closed-world negation over one.** `vaelii.impl.types.prover/BackingProver`
  adds `backs?`; `provers/shadowing-channels` opens the `:backed` channel when a
  registered prover backs the goal's predicate, so no prover claiming completeness 100
  runs alone. A `closed_extent_predicate` or `closedExtentForArg` grant over a backed
  predicate is refused as `:backed-closed-world` at `assert`, `check` and `try-assert`,
  a stored grant stops answering once its predicate is backed, and `unknown` over a body
  naming a backed predicate refuses the same way.
  [inference.md](docs/inference.md#backed-predicates)
  [naf.md](docs/naf.md#a-closed-extent-not-p-a-without-a-stored-negative)
  *Migration:* none.

- **A backing prover can be removed and listed, names the contexts a joint read asks, and
  refuses a `:max-cost` ceiling that excludes it.** `remove-prover` removes a registered
  prover and `registered-provers` returns the registered values. A `BackingContexts`
  prover's `backed-contexts` joins `provers/ingredient-contexts`, so `ask` at a variable
  context and `CxInference` ask a context named only in a prover's configuration.
  `remaining-ms` returns the milliseconds left on a bound read's deadline. `:max-cost`
  below the tier of a `BackingProver` that would answer the goal is refused as
  `:backed-excluded` instead of answering from the stored facts alone.
  [inference.md](docs/inference.md#backed-predicates) [anytime.md](docs/anytime.md)
  *Migration:* none.

- **A prover answers a group of a conjunction's literals in one read through
  `ConjunctiveProver`.** `vaelii.impl.types.prover/ConjunctiveProver` adds
  `claim-conjunction` and `solve-claimed`. `res/prove-from` consults a claim before its
  ordered join and removes the claimed literals and the comparison filters the claim
  applies. It projects onto the variables the rest of the frame and the query need and
  joins the remaining goals with the group's bindings. A claim runs only when no other
  prover answers a claimed literal or comparison filter and no candidate rule can fire on
  either. A claimed literal with a candidate rule the depth cut refuses sets the search's
  `:truncated?` flag.
  [inference.md](docs/inference.md#conjunctive-provers)
  *Migration:* none.

- **`vaelii.core/negate` flips a literal.** It returns `(not P)` for `P` and `P` for
  `(not P)`, canonicalized to a list with interned symbols. It takes a sentence, not a
  sentex.
  ([#350](https://github.com/vaelii/vaelii/issues/350)) [api.md](docs/api.md)

### Additive: shipped ontology

- **`agent` is a causal thing that acts for ends of its own.** `abstract.txt` declares
  `agent` below `causal`, time-invariant, and places `person`, `organization` and `animal`
  below it. `person` and `organization` reach `causal` through `agent`, so their direct
  `genl` edges to `causal` are gone. `(disjoint agent situation)` replaces
  `(disjoint person situation)`, so an organization is now separated from every situation
  as well. A thermostat, a plant turning toward the sun and a market are its negative
  examples: each is goal-directed or causal without ends of its own. `agent` names a
  kind, not a state, so a person asleep or in a coma is still one. The disjointness audit over the starter reads 44,551
  pairs, 36,684 disjoint (82.34%) and 3,328 unknown (7.47%).
  *Migration:* none.

- **`party` is an agent that can hold rights and obligations.** `abstract.txt` declares
  `party` below `agent`, time-invariant, and places `person` and `organization` below it,
  so their direct `genl` edges to `agent` are gone. `owns` takes a `party` first, which
  states the differentia: an animal or a software agent is an agent and not a party.
  `person`'s comment says what a person is, a human or a sentient construct standing in
  social relations, rather than defining a person by agency.
  *Migration:* none.

- **Argument positions that hold an acting party take `agent`.** Position 1 of
  `memberOf`, `custodianOf`, `may`, `can`, `believes`, `agentHasTool` and `agentClaims`
  declares `agent`, and so does position 2 of `performedBy`. An organization can be a
  member or a custodian. A permission, a belief, a tool's use, a claim and an
  intentional initiation each belong to something acting for ends of its own. `able` keeps `causal`,
  and `can`, declared `(intersection can able may)`, takes `may`'s `agent`. The `CxTra`
  rule reading `able` from a tool is guarded by `(agent ?agent)` rather than
  `(causal ?agent)`.
  *Migration:* none.

- **`agent` is disjoint from `substance`, and from `plant` by default.**
  `(disjoint agent substance)` is monotonic: a creature made of gas or of liquid metal is
  an individual made of that stuff, not a portion of it. `(disjoint agent plant)` is a
  default in CxUniverse, because Groot in *Guardians of the Galaxy* is a tree that acts for
  ends of his own, and `CxRealWorld` restates it monotonic, as it does
  `(disjoint animal vehicle)`. The two close 16 unknown pairs each for `agent` and
  `person`: `substance` and its nine specs, `plant` and its five.
  *Migration:* none.

- **`agent` is disjoint by default from `vehicle`, `building`, `container`, `furniture`
  and `clothing`.** Fiction has a member of each pair (KITT, the Casita in *Encanto*, the
  Luggage, the enchanted furniture in *Beauty and the Beast*, the Sorting Hat), so each is
  a default in CxUniverse and `CxRealWorld` restates it monotonic. An animal is an agent,
  so a fiction that holds an animal that is also a vehicle, like the Catbus, now denies
  `(disjoint agent vehicle)` as well as `(disjoint animal vehicle)`.
  *Migration:* a fiction that states an animal or person is also one of these five kinds
  denies the `agent` pair too.

- **`software_agent` is running software that acts for ends of its own.** `CxTra`
  declares `(intersection software_agent agent running_software)`, time-invariant. A
  repair program that wants a failing build green is one; a cron job and a webhook are
  not.
  *Migration:* none.

- **A registered koinii participant is an `agent`.** `CxRegistry` places
  `registered_agent` below `agent` instead of `thing`, so a registered id reads `agent`
  and `causal` where `CxRegistry` is seen, and takes `agent`'s separations from
  `situation`, `substance` and, by default, `plant`.
  *Migration:* none.

- **`doneBy` and `runsOn` take a `causal` second argument.** A doer brings a happening
  about, so it is a cause, whether a person, a machine or a storm; a host does the
  executing, whether a computer or running software. Both positions declared
  `thing`. [oe-defenses.md](docs/oe-defenses.md) states the doer's defence over `causal`.
  *Migration:* none.

- **A perceiver is `causal`.** Position 1 of `perceives`, `sees`, `seeImage` and
  `watchVideo` declares `causal` instead of `thing`: an acausal thing perceives nothing,
  and `agent` admits organizations, which have no senses.
  *Migration:* none.

- **A conceptual work is temporal.** `CxTra.txt` places `conceptual_work` below
  `temporal`: a work begins to exist when it is made and stops existing when every copy
  and memory of it is lost. A `computer_program` is temporal too.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* none.

- **CxTra states a program apart from a run of it, and relates a work to its copies and
  performances.** `computer_program` is a `conceptual_work`, and so `acausal`.
  `running_software` is placed below `spatiotemporal` as well. `(performanceOfWork ?performance
  ?work)` relates a `causal` performance to the `conceptual_work` it enacts, and its
  spec `(runsProgram ?run ?program)` relates a `running_software` to the
  `computer_program` it executes. `(copyOfWork ?copy ?work)` specializes `carries` for a
  carrier that holds the whole of a work and was produced from it. The three relations are
  time-agnostic and not functional.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* none.

- **CxTra states filesystems, mount namespaces, execution environments and the filesystem
  objects they hold.** `filesystem`, `filesystem_object`, `mount_namespace` and
  `execution_environment` sit under `intangible`; `mount_namespace` specializes
  `filesystem_namespace`, and `seat`, `software_container` and `virtual_machine`
  specialize `execution_environment`. `(inFilesystem ?object ?filesystem)` places a
  filesystem object in its filesystem, `(namesObject ?namespace ?path ?object)` names the
  object an absolute path resolves to, functional in position 3, and
  `(seesMount ?environment ?namespace)` gives an environment its mount namespace. A mount
  is the fluent `(MountedAtFn ?reference ?filesystem)`, with `mountedAtOf` its
  corresponding predicate and `(functional_at_instant MountedAtFn)` its per-instant
  functionality.
  ([#70](https://github.com/vaelii/vaelii/issues/70))
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* none.

- **`core.txt` states `desires`, a relation between an agent and a proposition.**
  `(desires ?agent ?proposition)` means that the agent wants the proposition to hold in
  the real world. Argument 1 is an `agent`. Argument 2 is a `proposition`, so two
  sentences that express one proposition state one desire. `(not (modal_predicate desires))`
  keeps belief
  projection off `desires`: what an agent believes neither creates nor meets a desire.
  [belief.md](docs/belief.md)
  *Migration:* none.

- **CxChange measures how long a fluent has held, up to an observation watermark.**
  `(observedThrough ?fluent ?moment)` in `time.txt` states that every event initiating
  or terminating the fluent is stated up to the latest clock reading on `?moment`, the
  fluent's watermark. Three backward rules in `CxChange.txt` conclude
  `(holdsSinceThrough ?fluent ?since ?watermark)`, `(holdsSince ?fluent ?since)` and
  `(holdsFor ?fluent ?duration)`. A stretch runs from an initiation to a watermark with
  no terminator between, and `holdsFor` measures the stretch to the watermark that proved
  it. `instantAtOrBefore` in `time.txt` names the at-or-before test that `holdsAt` and
  `holdsSinceThrough` negate for a terminator at the start, and the default registry
  answers it from its `genl` edges and its `reflexive` and `transitive` declarations.
  `observedThrough`, `holdsSinceThrough` and `instantAtOrBefore` are eternal, and
  `holdsSince` and `holdsFor` are time-varying.
  [time.md](docs/time.md#how-long-a-fluent-has-held-holdssince-and-holdsfor)
  *Migration:* none.

### Additive: time

- **The membership-fluent audit reports a moment where one subject holds two types a
  declaration separates.** `vaelii.core/membership-fluent-violations kb f context` audits
  a binary fluent function `f` whose application `(f subject type)` carries a type
  membership over time. It returns a `{:function :subject :instant :types :kind}` map for
  each moment where two types both hold and a declaration `context` reads separates them.
  `:kind` is `:disjoint` for a `disjoint`, `disjoint_metatype`, `sibling_disjoint`,
  `partition` or `separating` declaration, the states-of-matter separation included, and
  `:diachronic` for a `diachronicallyDisjoint` one alone.
  `all-membership-fluent-violations` audits every binary fluent function with a filler.
  The audit never refuses a write. It files each violation in the `violations` ledger
  under `:membership-fluent`, and `kb-integrity`'s `:membership-fluent` pass reports the
  same violations without filing them.
  ([#189](https://github.com/vaelii/vaelii/issues/189))
  [time.md](docs/time.md#membership-fluents)
  *Migration:* none.

### Additive: storage

- **A fork reads its base's later writes, resolves a duplicate sentence to the base's
  handle, and merges its writes into its base with `merge!`.** A base arrival joins the
  fork's belief, taxonomy, matches and counts, and a base retraction sweeps what the fork
  derived from it. A sentence the fork and base both hold reads one handle, the base's,
  while the fork's handle keeps resolving to it. A key the fork emptied shows a base
  member added later, and a fork's counts follow a base that changes. `(merge! fork)` moves
  the fork's records into its base at the handles they hold and leaves the fork following
  its base.
  [overlay.md](docs/overlay.md#following-the-base) [overlay.md](docs/overlay.md#merge)
  *Migration:* none.

### Additive: integrity

- **The `:unstated-unbounded-kind` pass names an unbounded relation's missing kind
  class.** `core.txt` states `unbounded_arity_predicate` and `unbounded_arity_function`
  as inert intersections, so a relation that is `unbounded_arity` and a `predicate` or a
  `function` is not concluded a member of the kind class. For each such candidate term
  the pass reports `{:term :kind :class}`, and it asserts nothing. `describe` leaves the
  kind class out of a term's kind block whether or not it is stated. The `:missing-arg`
  census reads an `unbounded_arity` predicate as it reads an `unbounded_arity_predicate`.
  [integrity.md](docs/integrity.md#what-an-unstated-unbounded-kind-finding-means)
  *Migration:* none.

### Additive: browser

- **The layered drawings switch between top-down and left-right.** A control inside the
  term graph, the closure picture, the proof drawing, the vantage drawing and the sign
  network draws over the picture's top-left corner. The control is a picture of the
  orientation the drawing is in, and its `title` and `aria-label` name the orientation the
  link switches to. The control carries `?orient=lr` or `?orient=td` and sets a
  persistent `vaelii-orient` cookie. A left-right drawing puts supertypes on the left and
  subtypes on the right, with the relation flank above and below the term. The radial
  graph has no layers and is unchanged.
  [web.md](docs/web.md#turning-the-layered-drawings-on-their-side)
  *Migration:* none.

- **A press-drag on a concept graph pans it inside its box.** The drag scrolls the box
  where the picture overflows and translates the `<svg>` where it fits, moving the whole
  drawing, while a drag on a node still moves that node. A touch pointer keeps the box's
  native scroll.
  [web.md](docs/web.md#a-terms-shape-drawn)
  *Migration:* none.

- **The term graph fits the term page's picture column without scrollbars.** Wide rows
  wrap onto lines, the flank band keeps only the gap it needs around the centre, and a
  graph still wider than the column scales to it.
  [web.md](docs/web.md#a-terms-shape-drawn)
  *Migration:* none.

- **The Browsed panel lays its terms at 20ch tab stops and lists each kind newest
  first.** A term spans as many 20ch columns as its label needs, so every term starts at
  a column boundary and the columns it skips stay empty. A term wider than the row clips
  to an ellipsis and keeps its whole label as the link's title. Each kind lists its newest
  entry first.
  [web.md](docs/web.md#pages)
  *Migration:* none.

- **The regions drop the btop box and its index digits.** A region is a title row over a
  rule, and a disclosure caret beside the title folds it. The digit key that folded a
  region by its number is gone. A statistic stays a box, with the count over its label.
  [web.md](docs/web.md#chrome--typography)
  *Migration:* none; a stored folded set keeps its digits.

- **A term page with derived rows hidden counts what the reading left out.** Every index
  group whose rows the filter dropped names the number under its heading, and carries
  "at least" when its scan stopped at its bound.
  [web.md](docs/web.md#hiding-what-the-engine-concluded)
  *Migration:* none.

- **A term page's Assert control is a button in the term bar.** The bar ends in an
  **Assert** link to the assert form seeded with the term; the "Assert a sentex" line
  under the definitional block is gone.
  [web.md](docs/web.md#editing-sentexes)
  *Migration:* none.

### Fix: inference

- **A ground `genl` that does not hold completes a rule-expanding read instead of running
  until the clock ends it.** `query`, `query-status` and `argue` of a ground `genl` with
  no closure edge complete with no answers; `query` of a ground `genl` the closure holds
  returns its answer instead of `:timeout`. A clock-bounded node-engine search stops on
  the heap mark and reports `:timeout` instead of exhausting the heap.
  ([#360](https://github.com/vaelii/vaelii/issues/360))
  [inference.md](docs/inference.md#the-node-engine-vaeliiimplinference),
  [anytime.md](docs/anytime.md#the-budget)
  *Migration:* none.

- **`holdsSince` and `holdsFor` answer under the default cost planner.** `query`,
  `prove` and `argue` of a stretch answer the same with the planner on as with it off.
  [time.md](docs/time.md#how-long-a-fluent-has-held-holdssince-and-holdsfor),
  [stp.md](docs/stp.md#bind-or-check)
  *Migration:* none.

- **A stored justification under a guard defeat covers no firing of a tagged rule, and
  drops no justification it outranks.** `covering-justification` accepts a stored
  justification only where the context it concludes at reads no `:guard`, `:blocked` or
  `:void` verdict on it, so a firing arriving beside a guard-defeated justification is
  placed and the believed justification keeps its handle. `place-conseq` checks the cover
  before the refusal check: a covered firing places nothing and records no refusal, and the
  re-ask records the refusal once the cover ends. A `defeat` stored, removed or relabelled
  re-decides the drop at its target, so a lifted guard verdict drops the justification it
  outranks.
  [inference.md](docs/inference.md#a-rule-that-stores-one-justification-per-conclusion)
  *Migration:* none.

- **A firing over an inherited reading that a later covering claim replaces is dropped.**
  The conclusion stays believed on the covering reading's firing, and a conclusion the
  covered firing alone supported goes OUT. Retracting the covering claim revives the
  covered reading's firing, and `recover` drops a covered firing a store already holds.
  [inherit.md](docs/inherit.md#forward-chaining-on-a-claim-nobody-stored),
  [preview.md](docs/preview.md#the-mechanism)
  *Migration:* none.

- **A result type of a structural application answers only where the value exists.** A
  `ResultTypeProver` goal and a forward rule's `(k ?x)` join check the value's visible
  existence factors at the query context's time when `k` is existence-bounded there. The
  minimal case with a non-reifiable `FirstbornChildFn` reads
  `(human (FirstbornChildFn Albert))` unknown in a 1890 slice and true in a 1903 slice,
  in `CxMonad` and `CxUniverse` slices. A result on a non-reifiable function with no
  bound and an eternal result type still answer. A bound in a deployment context filters
  the reader that sees it and not a sibling reader.
  ([#317](https://github.com/vaelii/vaelii/issues/317))
  [inference.md](docs/inference.md#a-type-an-applications-function-declares),
  [nat.md](docs/nat.md#typing-an-application-that-is-never-minted)
  *Migration:* none.

- **A `formula` declaration re-decides the stored rules on its predicate whose
  antecedent is negated, `(stored S)` or `(monotonic S)`.** `nat/formula-position-rules`
  reads the negated antecedent bucket `[:not p]` beside `p`'s and the term index for
  `stored` and `monotonic`, since the rule index files those antecedents under other
  keys (`rules/antecedent-key`). A rule held beside no declaration arrives believed,
  fires and answers backward once the declaration arrives, in every arrival order, and
  is held again when the declaration leaves.
  [nat.md](docs/nat.md#a-rule-or-a-goal-that-names-an-open-application),
  [indexing.md](docs/indexing.md#3-the-rule-index)
  *Migration:* none.

- **`argue` on the denial of a defeated sentence answers `:true` and cites the defeat.**
  When neither side is provable and the placed defeats of `(negate asent)` are in force at
  the argued context, the verdict is `:true`. `:for-why` is then a why graph rooted at
  `asent`, not a premise, whose support entries name each defeat's winners and grounds.
  ([#352](https://github.com/vaelii/vaelii/issues/352))
  [nmtms.md](docs/nmtms.md#observation-beats-expectation), [api.md](docs/api.md)
  *Migration:* none.

- **`argue` checks the positive claim when asked about its denial.** With only
  `(hungry Muffet)` asserted, asking about `(not (hungry Muffet))` answers `:false`
  rather than `:unknown`. The opposing query and the comparison of proof strengths use
  the same opposite literal.
  ([#350](https://github.com/vaelii/vaelii/issues/350)) [api.md](docs/api.md)

- **A nogood placement whose grounds outside the members are no longer IN is
  re-justified or dropped when the nogood is placed again.** `place-justified-with` drops
  an earlier placement over the same members whose grounds outside the members are no
  longer IN. A merge that supersedes a ground then leaves one placement resting on the
  live ground and no stale defeat beside it.
  [nmtms.md](docs/nmtms.md#a-nogood-placed-as-a-conclusion)
  *Migration:* none.

- **`abduce` offers the granted `genl` specs of an ungranted dead end.** A dead end on a
  predicate no `abducible_predicate` grants also proposes, as candidates, the sentences
  of its granted `genl` specs over the same arguments, at either edge strength. A spec
  sentence is a candidate only when `abducible?` admits it in the scratch context, and
  the dead end is not also listed in `:refused`; a dead end with no such candidate stays
  refused.
  ([#342](https://github.com/vaelii/vaelii/issues/342))
  [abduction.md](docs/abduction.md#the-loop)
  *Migration:* none.

- **A stored claim against an inherited claim of a negating predicate is reported.**
  `inherit/negating-claims` pairs a stored positive claim with a preserved claim of a
  predicate a `negates` declaration sets against it, reached at the same argument list;
  `inherit/negates-support-handles` adds the declaration and the `genl` climbs to the
  nogood. `contradictions` and `conflicts` now report the clash that `argue` already
  answered, and `why` names the inherited claim and its reading.
  [inherit.md](docs/inherit.md)
  *Migration:* none.

- **A `disjoint` over `genl`-related types is one nogood per declaration and reader
  context, not one per route.** Its members are the declaration and every active `genl`
  edge and cover supporter on a route between its arguments believed at that context,
  read over the scoped closure there. A cover that is the only supporter is the cover
  pair. `conflicts` and `contradictions` list one member set per declaration, and a
  declaration over two types the shipped lattice relates at 462 routes places one nogood
  of 33 members instead of 462.
  [nmtms.md](docs/nmtms.md#declarations-over-related-types)
  *Migration:* none.

- **The membership checks and the exemption read one cover-denier rule and one monotonic
  soundness rule.** `membership/cover-deniers` answers each cover part's deniers for
  `membership/term-nogoods` (unscoped) and `checks/cover-problem` (at the asserting
  context under the monotonic soundness rule).  A denier is a denial of the part or of a
  supertype of it, or a membership of another type a separation holds apart from it.
  `checks/cover-problem` reads the sentence under assertion as an entry, excludes a
  membership of the held membership's own type as a denier, and skips a member set a
  `:disjoint` or `:supertype` nogood already holds.
  `checks/disjoint-problems` holds each separation route's climbs to `:monotonic` as the
  placement does. `membership/exempt-at?` exempts no `diachronicallyDisjoint` pair and a
  cover only where the exception removes a refutation the reader would otherwise read.
  `membership/membership-routes` moves from `chain` so `clashes` reads the placement's
  routes.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none.

### Fix: core

- **`why-not` of a sentence reads the context it is asked about.** `(why-not kb sentence
  context)` reported `:believed? true` for a sentex stored in a context `context` inherits
  from when an `except` or a placed `defeat` hid it at `context`, while `ask?` and
  `believed?` answered false there. It now reads belief at `context` and answers
  `:excepted` or `:defeated`; `:context` still names the context that stores the sentex.
  [api.md](docs/api.md#contract-notes-why-not)
  *Migration:* none.

### Fix: time

- **A result membership is placed in the declaring context's time alone, and the value's
  existence is checked at the read.** A slice whose time misses the value's existence
  answers unknown while the stored row stays put. A bound stated in a deployment context
  bounds the membership for a reader that sees it and not for a sibling reader that does
  not. The default `(CxTimeFn CxMonad …)` slice gives the same answers as a `CxUniverse`
  slice when the declaration and the bound are there, and a `:monotonic` membership is
  filtered at the read.
  [time.md](docs/time.md#reading-a-membership-through-the-values-existence),
  [nat.md](docs/nat.md#an-application-as-a-sentences-predicate)
  *Migration:* none.

- **A pull request is existence-bounded: `(pull_request K)` reads unknown before `K`'s
  `startDate` and true after, and the status partition derives no status before creation
  under a closed extent.** `CxTra.txt` separates `digital_artifact` from `sempiternal`, so
  `media_resource`, `image`, `video`, `forge_repository`, `pull_request` and
  `discord_message` are existence-bounded at position 1. The membership the `result`
  declaration and the argument-type entailment store in `CxTra` is filtered at the read,
  and a sibling reader that does not see the bound is not restricted.
  ([#317](https://github.com/vaelii/vaelii/issues/317))
  [time.md](docs/time.md#reading-a-membership-through-the-values-existence)
  *Migration:* none.

### Fix: integrity

- **`kb-integrity`'s `:undeclared-term` check reads a context by its spelling.** A `Cx…`
  name and a `cx/` constant are contexts (`naming/context?`), and the engine writes no
  `(context K)` membership for the constant a context application mints. A sweep over a KB
  holding an assertion in a context application reports no finding for that constant. A
  used constant outside `cx/` and `nat/` with no stated membership is still reported.
  ([#326](https://github.com/vaelii/vaelii/issues/326))
  [integrity.md](docs/integrity.md#what-an-undeclared-term-finding-means)
  *Migration:* none.

### Fix: performance

- **A `genl` edge move reads the arity pairs and class memberships only where they can
  move.** `sync-arity-pairs!` skips a predicate with no exact binding stored in
  CxUniverse. `at-or-below` answers `#{t}` from one adjacency read when `t` has no direct
  spec. `reaches-class?` reads the `genl` relation once for all fifteen classes.
  `arity-class-seeds` skips a class-membership sync whose input set is empty.
  [taxonomy.md](docs/taxonomy.md#relations-and-arity-policy)

- **The settle's exception re-check walks each handle's support once per pass.** Its
  candidates share one reach memo, one except-closure predicate per placement and one
  support region per handle; the blocked set is unchanged.
  [exceptions.md](docs/exceptions.md#narrowing-the-re-check-to-the-firings-a-trigger-can-reach),
  [contexts.md](docs/contexts.md#except)

- **A write whose exception re-check does not converge runs one settle round.** When the
  pass loop reaches `max-settle-passes`, the rules it queued stay in the re-check atom;
  `settle` starts another round for that queue only after a converged `settle*`. A round
  for the re-check a region placement's defeat posts still runs.
  [nmtms.md](docs/nmtms.md#the-other-half-a-spelling-an-un-merge-gives-back)

### Fix: browser

- **A term page leaves out a kind that an inert intersection rule states.** `describe`
  reads a believed rule that concludes a kind from exactly an `arity_type` and
  `predicate`, `function` or `relation` as it reads an `intersection` fact, whatever the
  rule's direction. `InstantFn` lists no `fixed_arity_function` kind, since the arity line
  says the same.
  [web.md](docs/web.md#a-term-page-lists-its-definitional-block) *Migration:* none.

- **A term page's heading sits directly under the header.** The heading's top margin is
  dropped inside the term layout, so the grid adds no second gap under the header.
  [web.md](docs/web.md#chrome--typography)

- **An extension's menubar links start on a line of their own.** The `:menu` links sit in
  a block under the browser's own links, so the built-in row keeps its order and ends
  with Jobs.
  [web.md](docs/web.md#extensions)

- **A long graph label breaks at `_` before it breaks inside a run.** A term longer than
  the label cap splits after its underscores where the piece would overflow, so
  `forced_decontextualized_predicate` draws as `forced_decontextualized_` and `predicate`.
  [web.md](docs/web.md#a-terms-shape-drawn)

- **A graph node shows the link pointer, and the graph background shows the pan hand.**
  The box's cursor is `grab` over the picture and `pointer` over a node, since a click
  opens the node's term; a pan or a node drag shows `grabbing`.
  [web.md](docs/web.md#a-terms-shape-drawn)

- **A concept graph's box opens at the viewport height.** The box's height cap is
  `calc(100vh - 7rem)`, so a picture that fits the screen, such as a tall closure picture
  on a portrait display, opens whole without the reader dragging the resize grip. The
  grip still grows the box past the screen.
  [web.md](docs/web.md#a-terms-shape-drawn)

- **The browsing history draws a literal or rule row only as the server's sentex row.**
  vaelii.js no longer puts plain links there while `/history/sentexes` loads, and the
  fragment's links keep the body's `#main` navigation.
  [web.md](docs/web.md#pages)

### Internal: inference

- **One merge decision answers a functional or converse collision, and one function
  answers a functional slot's determinant fillers.** `checks/collision-merges?` decides
  a functional or converse collision; `checks/functional-merges?` is its functional arm.
  `tuple/merges?` and `special/monotonic-pair?` are deleted. `tuple/determinant-fillers`
  answers the determinant fillers of a functional slot, shared by `tuple/found-for` and
  `checks/functional-clashes`.
  [equality.md](docs/equality.md), [nmtms.md](docs/nmtms.md#the-nogood-families)

### Internal: performance

- **Three N5 sub-keys are deleted and recomputed at read, and N5 names its covering perf
  checks.** The membership candidate index drops `::types`, `::denials` and `::live-mem`:
  a term's memberships and denials by type are read off `::mem`, and its live members off
  `::ngs`.  `:membership` stays as the O(1) candidate-handle index for Locality:
  recomputing it from `::ngs` scans the whole index on every journaled handle, and no
  perf check fails without it.  N5's `:covered-by` names the checks that fail without
  each other kept sub-key.  `::mem` fails `membership-beside-held-types`
  and `membership-placement-over-a-fetch-cache`.  `::ngs` fails
  `cover-beside-kept-denials`, `cover-subsumed-by-a-separation` and
  `membership-placement-over-a-fetch-cache`.  `::sep`/`::dsep`, `::sep-inputs` and
  `::genl-seen` fail `separation-beside-kept-terms`.  `::reach` fails
  `separated-membership-beside-held-types`, `::no-pos` fails `negation-load`, and
  `::moved`/`::left` fail `standing-nogood-write` and
  `context-edge-beside-membership-placements`.  `::edge-moved`/`::edge-lows` fail
  `taxonomy-edge-arbitration`, `context-edge-beside-membership-nogoods` and
  `context-edge-beside-membership-placements`.  `::genl-seen` fails
  `installed-image-reads`.  N5 leaves `COVERAGE_OWED`.
  [caches.md](docs/caches.md#the-derived-state-register)

- **The tuple-mark candidate index drops `::det-ctx` and N9 names its covering perf
  check.** `::det-ctx` is read off `::det` when asked. N2's `:at` adds `::slot-moved`
  and `::determinacy-moved`. `recover-tuples-under-a-mark` measures
  `tuple/*functor-marks*` across one recover; N9 leaves `COVERAGE_OWED`, while N1 and N2
  stay on it pending per-sub-key replacement measurements.
  [caches.md](docs/caches.md#the-derived-state-register)

- **A `genlCx` move reads only the `except`s stated in contexts its readers see, and a
  settle pass reads its moves' reach in one walk.** `lein perf`'s
  `genlcx-edge-beside-unseen-excepts` bounds the `except` read at 2x per edge beside 64x
  the `except`s stated where no reader under `sub` sees them, and
  `genlcx-chain-moved-beside-a-nogood` now bounds a chain moved in one pass at 2x per
  edge. [contexts.md](docs/contexts.md#one-context-move)

- **A `lein perf` check and a `lein perf-ab` probe cover the settle that repeats its
  re-check fixpoint for an intersection membership rule.** The
  `intersection-rule-beside-a-supertype` check times one `may` assert under an
  `able`/`may`/`can` intersection rule whose combined predicate is a `genl` of both
  conjuncts. The check reads that assert at a kind with no `genl` supertype and with
  one. The settle's re-check queue stays non-empty at the second size, and the check
  bounds the growth at 100x per assert. The `intersection-assert` probe times the same
  assert in absolute milliseconds.

- **`lein perf-ab`'s `arity-read` probe times the arity read apart from `describe`, and
  `arity-describe` times `describe` over the same 100 predicates.** `arity-read` asks
  `admitsArgnum` alone; `arity-describe` carries the `:definitional-block` work.

### Internal: tooling

- **`lein test-matrix --owed` runs every configuration the change owes.**
  `MATRIX_OWED_MAX` defaults to `0`, which starts every owed configuration; a whole
  number caps the run at that count, the configurations a changed file names first.

- **CI records each test's outcome and time as greenshift history.** On a push to `main`
  or `develop`, the `memory` and `disk-log` shards print one verdict line per test, and
  the `history` job of `.github/workflows/test.yml` ingests each leg's lines as a
  greenshift run and publishes it to `refs/greenshift/history`. A leg with a shard
  missing, a JVM that stopped before the last namespace, or a nonzero exit with no
  failure recorded goes in as a partial run. A test with more than one verdict line in a
  leg goes in once, with its median time and its most severe outcome. The suite still
  runs once per leg.

- **`VAELII_TEST_VERDICTS` prints the outcome and the time of each test, and a closing
  line.** A verdict line reads `TESTVERDICT <ns/name> <outcome> <ms>`, the outcome `pass`,
  `fail`, `error` or `skip`. A `:once` fixture's failure prints a `<ns>/fixtures` line, and
  `TESTVERDICT-END <namespaces>` follows the last namespace. `lein test-red` lists a
  skipped red test apart from the passing ones and exits 2.

- **`check-derived-state.py` requires `:covered-by` on every register row not on its
  frozen list.** The list names the rows present at the freeze that name no `lein perf`
  check or perf-ab probe; it only shrinks, and an entry naming a row outside those present
  at the freeze fails as an addition. A new row with no `:covered-by` fails, and so does a
  `:covered-by` naming a check or probe that `bench/` does not define.
  [caches.md](docs/caches.md#the-derived-state-register)

- **CI records a pull request's test run as greenshift history too.** When a pull request's
  run of `.github/workflows/test.yml` passes or fails, `.github/workflows/history-pr.yml`, a
  `workflow_run` workflow, records each leg's verdicts on the pull request's head commit and
  branch, keyed by the run's id and attempt. `greenshift history publish --pending
  --test-workflow` saves one leg per run attempt, the memory leg first, under
  `refs/greenshift/pending-pr/`, and the next push to `develop` folds it into
  `refs/greenshift/history`. It runs no code from the pull request: only the default
  branch's scripts and the greenshift release test.yml names, now 0.13.0. A leg is full or
  partial as on a push, and a run with no suite leg in it records nothing. A run from a
  fork is recorded only when the `trust` job vouches for it: the head repository is on the
  step's allowlist, and `scripts/ci-fork-trust.sh` runs vaelii/.github's
  `check-authorship.py` at the SHA `authorship.yml` pins and requires the head commit the
  run tested before and after the check, the DCO app's newest check run on that commit
  concluded success, and the pull request a draft, open on the same head and base refs,
  still a draft after the check. Both history jobs convert and ingest through
  `scripts/ci-history-ingest.sh`.

- **`lein gate`'s perf stage reports the failing checks and the lock wait, and a lint that
  finishes during the slot wait reads its verdict.** `perf_digest` prints the FAIL blocks
  and the harness's REGRESSED line in place of the log tail, and the perf frame paints the
  lock wait, its holder's age, command and requester, and that the run starts when the lock
  is released. The fallback lint check matches `^lint: [0-9]+/[0-9]+ clean` without a
  backreference. The `recover-tuples-under-a-mark` check builds its hierarchy from a legal
  shape.

## 0.37.0 — 2026-12-13 — "every situation can be a cause, time points and temporal defeats, `diachronicallyDisjoint`, argument-type checks on context applications, the Provers page"

**43 entries** — 8 Breaking, 0 Refusal, 9 Additive, 20 Fix, 6 Internal. Every situation can be a cause, and `causal_event` and `acausal_event` are retired. A believed `time_point` membership makes a symbol a moment, a `:default` temporal or sign fact defeated by the strictly stronger facts alone leaves belief, a mixed-dimension `temporalDistance` pair is a placed region, and `(diachronicallyDisjoint A B)` separates two types over memberships whose contexts' times meet. A context application's arguments are checked against the function's declarations before it reifies, `Cx` and `Fn` are reserved markers, and a durable fork's mount reads the base's stored summary. The Provers page replaces the Network page, `:unmentioned` names a predicate the asking context has never seen, and the browser draws a zooming graph box.

*Breaks:* `causal_event`, `acausal_event`, `situation`, `event`, `tool_receipt`, `time_point`, `StartFn`, `EndFn`, `ask`, `ask?`, `believed?`, `contradictions`, `:default`, `recover`, `:metric-temporal-mixed-dimensions`, `:metric-temporal-inconsistency`, `:dimensions`, `try-assert`, `:diachronic`, `:violation`, `assert`, `assert-inert`, `check`, `query`, `prove`, `provable?`, `sentexes-matching`, `Cx`, `Fn`, `:naming :warn`, `(:records kb)`, `vaelii.impl.summary/SummaryRecords`, `RecordStore`, `ImageFingerprinting`, an index written under layout 26 or earlier

## 0.36.0 — 2026-12-01 — "Context time stated with `cxTimeOf` and an unstated time read as unknown, a time-varying fact refused at `Forever`, `(stored S)`, `(monotonic S)` and `(storedTupleLength P n)` query operators, sibling excepts read together, an `unbounded_arity` membership binding a relation's length, the handbook moving to its own repository"

**44 entries** — 4 Breaking, 1 Refusal, 12 Additive, 25 Fix, 2 Internal. Context time is stated with `cxTimeOf`, and a context that states no time covers an unknown time. A time-varying fact cannot hold at `Forever`, and a fact whose context time extends beyond the value's existence is defeated. Three query operators read the store directly — `(stored S)`, `(monotonic S)` and `(storedTupleLength P n)` — beside `(proxy_term T)` and `(calculus_predicate P)`. A context below two sibling contexts reads both siblings' excepts together, and an `unbounded_arity` membership binds a relation's length. An `except` whose argument is not a `(sentexHandle H)` is refused, and `CxRealWorld` states its time `Forever`.

*Breaks:* `monad_context`, `time_slice_context`, `cxTimeOf`, `logical`, `atemporal`, a positive fact of a `time_varying_relation` stated in a `Forever` context, `CxRealWorld`, `folk_species`, `folk_biological_class`, `origin_type`, `spatiality_type`, `temporality_type`, `type_type_by_order`, `arity_type`, `arity_independent`, `(except <integer>)`, `:quoted-arg-type` on an `except`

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
