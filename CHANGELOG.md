# Changelog

Notable changes to `vaelii`, newest first. Versions follow
[semantic versioning](https://semver.org/spec/v2.0.0.html); pre-1.0, a **Breaking**
entry raises the minor. What each class means, and why a **Refusal** is patch-eligible,
is [CONTRIBUTING.md §3](CONTRIBUTING.md).

**Releases before 0.37.0 are summarized rather than reproduced.** Each one
keeps its title and its class census, and each one from 0.14.0 on keeps every
`*Breaks:*` token, so an upgrade across those releases is still a grep for the name you
call; 0.8.0 through 0.13.0 keep a subset. The full entry prose for a
released version is in this file's git history, at the tag of the release that shipped
it — `git show v0.16.0:CHANGELOG.md`.

## Unreleased

### Breaking: shipped ontology

- **CxTra renames `computational_system` to `running_software`.** `running_software` is a
  program running: an execution of a computer program in progress. Its genl edges, its
  rigidity mark and its separations are unchanged. `resources/renames/unreleased.edn`
  records the rename, so `upgrade --sync` rewrites a stored premise that names
  `computational_system`.
  [contexts.md](docs/contexts.md#the-context-topology)
  *Migration:* replace `computational_system` with `running_software`.
  *Breaks:* `computational_system`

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

### Breaking: inference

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

### Breaking: integrity

- **A `:missing-arg` finding names an unbounded-arity predicate's arity `:unbounded`.**
  The `:arity` value of a `:missing-arg` finding is the predicate's exact length or
  `:unbounded`, where it was `:variable`, following the `unbounded_arity` spelling.
  [integrity.md](docs/integrity.md#what-a-missing-arg-finding-means)
  *Migration:* a caller matching `:arity :variable` on a `:missing-arg` finding matches
  `:arity :unbounded`.
  *Breaks:* `:missing-arg`

### Refusal: inference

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

### Breaking: shipped ontology

- **`holdsReadyLatch` is removed.** `CxTra` no longer declares it, and
  `resources/renames/unreleased.edn` retires it. Whose call a pull request waits on is
  read from the merge grant: a ready pull request, not yet merged, of a repository where
  `(able ?x (MergeAccessFn ?repository))` holds waits on ?x.
  *Migration:* replace a query of `(holdsReadyLatch ?x ?r)` and a draft with
  `(able ?x (MergeAccessFn ?r))`, `(pullRequestOf ?r ?n ?pr)` and `(ready_pr ?pr)`; a
  stored `holdsReadyLatch` fact can be retracted.
  *Breaks:* `holdsReadyLatch`

### Additive: shipped ontology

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

- **`agent` is a causal thing that acts for ends of its own.** `abstract.txt` declares
  `agent` below `causal`, time-invariant, and places `person`, `organization` and `animal`
  below it. `person` and `organization` reach `causal` through `agent`, so their direct
  `genl` edges to `causal` are gone. `(disjoint agent situation)` replaces
  `(disjoint person situation)`, so an organization is now separated from every situation
  as well. A thermostat, a plant turning toward the sun and a market are its negative
  examples: each is goal-directed or causal without ends of its own. `agent` names a
  kind, not a state, so a person asleep or in a coma is still one. The disjointness audit over the starter reads 46,056
  pairs, 37,950 disjoint (82.40%) and 3,459 unknown (7.51%).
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
- **`doneBy` and `runsOn` take a `causal` second argument.** A doer brings a happening
  about, so it is a cause, whether a person, a machine or a storm; a host does the
  executing, whether a computer or running software. Both positions declared
  `thing`. [oe-defenses.md](docs/oe-defenses.md) states the doer's defence over `causal`.
  *Migration:* none.
- **A perceiver is `causal`.** Position 1 of `perceives`, `sees`, `seeImage` and
  `watchVideo` declares `causal` instead of `thing`: an acausal thing perceives nothing,
  and `agent` admits organizations, which have no senses.
  *Migration:* none.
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

### Additive: inference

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

- **`vaelii.core/negate` flips a literal.** It returns `(not P)` for `P` and `P` for
  `(not P)`, canonicalized to a list with interned symbols. It takes a sentence, not a
  sentex.
  ([#350](https://github.com/vaelii/vaelii/issues/350)) [api.md](docs/api.md)

### Fix: browser

- **A term page leaves out a kind that an inert intersection rule states.** `describe`
  reads a believed rule that concludes a kind from exactly an `arity_type` and
  `predicate`, `function` or `relation` as it reads an `intersection` fact, whatever the
  rule's direction. `InstantFn` lists no `fixed_arity_function` kind, since the arity line
  says the same.
  [web.md](docs/web.md#a-term-page-lists-its-definitional-block) *Migration:* none.

### Fix: performance

- **A write whose exception re-check does not converge runs one settle round.** When the
  pass loop reaches `max-settle-passes`, the rules it queued stay in the re-check atom;
  `settle` starts another round for that queue only after a converged `settle*`. A round
  for the re-check a region placement's defeat posts still runs.
  [nmtms.md](docs/nmtms.md#the-other-half-a-spelling-an-un-merge-gives-back)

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

### Fix: inference

- **A stored claim against an inherited claim of a negating predicate is reported.**
  `inherit/negating-claims` pairs a stored positive claim with a preserved claim of a
  predicate a `negates` declaration sets against it, reached at the same argument list;
  `inherit/negates-support-handles` adds the declaration and the `genl` climbs to the
  nogood. `contradictions` and `conflicts` now report the clash that `argue` already
  answered, and `why` names the inherited claim and its reading.
  [inherit.md](docs/inherit.md)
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

- **`argue` checks the positive claim when asked about its denial.** With only
  `(hungry Muffet)` asserted, asking about `(not (hungry Muffet))` answers `:false`
  rather than `:unknown`. The opposing query and the comparison of proof strengths use
  the same opposite literal.
  ([#350](https://github.com/vaelii/vaelii/issues/350)) [api.md](docs/api.md)

- **`argue` on the denial of a defeated sentence answers `:true` and cites the defeat.**
  When neither side is provable and the placed defeats of `(negate asent)` are in force at
  the argued context, the verdict is `:true`. `:for-why` is then a why graph rooted at
  `asent`, not a premise, whose support entries name each defeat's winners and grounds.
  ([#352](https://github.com/vaelii/vaelii/issues/352))
  [nmtms.md](docs/nmtms.md#observation-beats-expectation), [api.md](docs/api.md)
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

### Fix: integrity

- **`kb-integrity`'s `:undeclared-term` check reads a context by its spelling.** A `Cx…`
  name and a `cx/` constant are contexts (`naming/context?`), and the engine writes no
  `(context K)` membership for the constant a context application mints. A sweep over a KB
  holding an assertion in a context application reports no finding for that constant. A
  used constant outside `cx/` and `nat/` with no stated membership is still reported.
  ([#326](https://github.com/vaelii/vaelii/issues/326))
  [integrity.md](docs/integrity.md#what-an-undeclared-term-finding-means)
  *Migration:* none.

### Fix: core

- **`why-not` of a sentence reads the context it is asked about.** `(why-not kb sentence
  context)` reported `:believed? true` for a sentex stored in a context `context` inherits
  from when an `except` or a placed `defeat` hid it at `context`, while `ask?` and
  `believed?` answered false there. It now reads belief at `context` and answers
  `:excepted` or `:defeated`; `:context` still names the context that stores the sentex.
  [api.md](docs/api.md#contract-notes-why-not)
  *Migration:* none.

### Internal: tooling

- **CI records each test's outcome and time as greenshift history.** On a push to `main`
  or `develop`, the `memory` and `disk-log` shards print one verdict line per test, and
  the `history` job of `.github/workflows/test.yml` ingests each leg's lines as a
  greenshift run and publishes it to `refs/greenshift/history`. A leg with a shard
  missing, a JVM that stopped before the last namespace, or a nonzero exit with no
  failure recorded goes in as a partial run. A test with more than one verdict line in a
  leg goes in once, with its median time and its most severe outcome. The suite still
  runs once per leg.
- **CI records a pull request's test run as greenshift history too.** When a pull request's
  run of `.github/workflows/test.yml` passes or fails, `.github/workflows/history-pr.yml`, a
  `workflow_run` workflow, records each leg's verdicts on the pull request's head commit and
  branch, keyed by the run's id and attempt. `greenshift history publish --pending
  --test-workflow` saves one leg per run attempt, the memory leg first, under
  `refs/greenshift/pending-pr/`, and the next push to `develop` folds it into
  `refs/greenshift/history`. It runs no code from the pull request: only the default
  branch's scripts and the greenshift release test.yml names, now 0.12.0. A leg is full or partial
  as on a push, and a run with no suite leg in it records nothing. Pull requests from
  forks are not recorded. Both history jobs convert and ingest through
  `scripts/ci-history-ingest.sh`.
- **`VAELII_TEST_VERDICTS` prints the outcome and the time of each test, and a closing
  line.** A verdict line reads `TESTVERDICT <ns/name> <outcome> <ms>`, the outcome `pass`,
  `fail`, `error` or `skip`. A `:once` fixture's failure prints a `<ns>/fixtures` line, and
  `TESTVERDICT-END <namespaces>` follows the last namespace. `lein test-red` lists a
  skipped red test apart from the passing ones and exits 2.

## 0.37.0 — 2026-12-13 — "every situation can be a cause, time points and temporal defeats, `diachronicallyDisjoint`, argument-type checks on context applications, the Provers page"

| Area | Change |
|---|---|
| shipped ontology | `(genl situation causal)`; `causal_event` and `acausal_event` retired; `travelling` below `event`; `tool_receipt` below `information` |
| time | a `time_point` membership makes a symbol a moment; a `:default` temporal or sign fact defeated by the strictly stronger facts alone; a mixed-dimension `temporalDistance` pair placed as a region; an Allen entailment rechecked when a membership moves the point network; a default `time_point` defeat; the mixed-dimension metric keys |
| inference | `diachronicallyDisjoint`; `:unmentioned` on `why-not`, `query-status`, `ask-within` and `prove-within`; a backward proof and level 7 drop a conclusion the argument declarations hold inert; a preview rollback bounded by `:rollback-max-ms` |
| argtypes | a context application's arguments checked against `arg`, `genlArg`, `quotedArg` and `interArg`; a stored `(not (T x))` convicts under the constraint-only reading |
| naming | `Cx` and `Fn` reserved markers; `_` and `-` in individuals and contexts; a function name is any `Fn` ending |
| storage | a fork's mount reads the base's stored summary (index layout 29); a reindexed fork reopens over a base changed below its end; a fork mount over a sparse base reads its records |
| integrity | the `:genl-arg-widening` pass reads `genlInverse` edges and marks the finding `:genl-inverse` |
| qcn | a lifted fact's own class in the stronger-alone test |
| taxonomy | a diachronic declaration move retests only the changed separations |
| generators | the cycle check follows a forward rule's feed and a symmetric predicate's mirror, and reaches every frontier pattern |
| browser | the Provers page and `(provers kb)` in place of the Network page; a zooming, resizing graph box; the handle badge's Vaelii Mono glyph; `∈` before a context |
| performance | a settle reads a computed literal's answers once; the arity register names each kept structure's perf check; mutable closure walks, one separation-frame visibility fn, existence reads for cover denials, the starter restored from its dump |
| tooling | one sync restates a rule held backward at `:monotonic`; `lein test-parallel` prints rerun lines; a memory claim is charged against the larger of `footprint -p` and the process RSS |
| refusals | `(set/monotonic …)` and `(set/inert …)` inside an argument term are part of the term |

Eight entries are **Breaking**. Each carries its own `*Migration:*` line, and the table
indexes them by what a 0.36.0 caller changes.

| If your code… | Then |
|---|---|
| states a situation `acausal`, or names `causal_event` or `acausal_event` | replace `causal_event` with `event`; state the abstract content, such as `information`, as `acausal`; `acausal_event` is retired |
| relies on a symbol covered by a believed `time_point` membership having an extent | its six points equal the symbol; `(StartFn Noon)` and `(EndFn Noon)` as `Noon` are consistent, and a calculus goal whose argument holds a variable enumerates the network's nodes |
| relies on a `:default` temporal or sign fact staying believed beside strictly stronger facts that conflict with it | the fact leaves belief, its region is reported, and a read through it is withheld; the next settle places the verdicts and `recover` does the same at open |
| reads `:metric-temporal-mixed-dimensions` off the ledger, or relies on a mixed-dimension pair refusing the context's whole metric network | read `:metric-temporal-inconsistency` with `:dimensions`; the pair is a placed region and the network is built from the facts left believed |
| asserts or reads a context application whose arguments violate the function's `arg` declarations | write an argument the declaration admits, or retract the declaration; a stored fact keeps its reading and `recover` rebuilds it |
| names an individual starting with `Cx` or ending in `Fn`, a predicate ending in `Fn`, or a function that is not `Fn`-spelled | rename to a spelling that carries no marker, or open the KB with `:naming :warn` to store and log it |
| reads `(:records kb)` or opens a fork over a base | `(:records kb)` holds the `SummaryRecords` wrapper; an index written under layout 26 or earlier is rebuilt from its records at open |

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

### Breaking: time

- **A symbol a believed `time_point` membership covers is a moment: its six points equal
  it, and stating `(StartFn Noon)` and `(EndFn Noon)` as `Noon` is consistent.** The point
  calculus's KB-reading narrowing reads the membership in the reader context's view and
  equates the moment's six points with it, the pair supported by the membership's handle.
  A symbol thing no membership covers keeps its extent, `(StartFn ?thing) < (EndFn
  ?thing)`, which `time.txt` records as an inert rule whose stated exception is the
  membership. The extent rests on the `arg StartFn 1 temporal` and `arg EndFn 1 temporal`
  declarations and on the thing's `temporal` membership when one is stated, so a
  conclusion drawn through it names them. A membership arriving after a rule's firing
  re-joins the rules carrying a point antecedent, and a firing whose entailment it
  replaced is withdrawn. The interval
  network's point narrowing skips a moment, since a degenerate interval fits no Allen
  signature at another interval's boundary. A calculus goal whose argument holds a
  variable now enumerates the network's nodes for it
  ([time.md](docs/time.md#the-points-of-a-temporal-thing),
  [qcn.md](docs/qcn.md#a-network-can-have-a-second-reader)).
  *Breaks:* `time_point`, `StartFn`, `EndFn`: a read naming a symbol a membership covers
  now has its points equal to it and no extent. A calculus goal whose argument holds a
  variable answered nothing and now enumerates the network's nodes.
  *Migration:* none; the next read answers from the membership, and `recover` rebuilds the
  same network.

### Breaking: inference

- **A `:default` fact that conflicts with strictly stronger temporal or sign facts alone
  leaves belief, and the facts outside its region answer.** The settle places a region's
  `(contradicts …)` with no verdict, then searches each `:default` member against the
  region's strictly stronger facts. A conflict through the member is placed as its own
  nogood with the member's `(defeat …)`. The member leaves belief and the remaining facts
  answer. An equal-strength cycle defeats no member and stays reported. A read withholds a
  goal whose answer would read a member of a region it believes.
  *Breaks:* `ask`, `ask?`, `believed?` and `contradictions`: a `:default` temporal or
  sign fact whose conflict the strictly stronger facts decide leaves belief, a read that
  used to answer through it is withheld, and its region is reported. *Migration:* none;
  the next settle places the verdicts and `recover` does the same at open
  ([qcn.md](docs/qcn.md#support-what-an-entailed-relation-rests-on)).

- **A mixed-dimension `temporalDistance` pair is a placed region, not a refusal of the
  context's whole metric network.** Two `temporalDistance` facts that share an instant or
  a calendar moment and disagree on dimension form a region of two. The settle places one
  `(contradicts …)` over the pair, defeats the weaker fact by strength, and builds the
  metric network from the facts left believed; an equal-strength pair is a dilemma and
  both facts stay believed. `try-assert` refuses the write that closes the pair. The
  `:metric-temporal-mixed-dimensions` kind is gone; the pair files the metric network's
  `:metric-temporal-inconsistency` entry, which names the two dimensions under
  `:dimensions`. A context whose believed facts still span two dimensions answers no
  metric goal, as before. A negative cycle among one dimension's facts stays reported when
  a mixed-dimension fact arrives in its component.
  *Breaks:* the ledger's `:metric-temporal-mixed-dimensions` kind, and a context whose
  mixed pair has a weaker fact, which answered no metric or Allen goal and now answers
  from the surviving dimension. *Migration:* none; the next settle places the pair's
  region and `recover` does the same at open, and a read branches on
  `:metric-temporal-inconsistency` with `:dimensions`
  ([stp.md](docs/stp.md#constraints-are-measures)).

- **`(diachronicallyDisjoint A B)` separates two types over the memberships whose
  contexts' times meet, and `try-assert` refuses a write stating one term of both in
  slices that share time.** The declaration fills a taxonomy index of its own; `disjoint?`
  reads none of it, so `caterpillar` and `butterfly` stay not timlessly disjoint. The
  membership family places the pair's nogood at a context that sees the two memberships
  and the declaration and where `nat/times-meet?` holds of the two memberships' contexts'
  times. `checks/disjoint-problems` asks the same of a write, under `:type :diachronic`:
  `assert` stores the pair and the settle reports the clash, while `try-assert` throws
  `:definitional-clash` with `:violation :diachronic`. `(genl disjoint
  diachronicallyDisjoint)` keeps a `disjoint` pair clashing wherever both memberships
  hold, whatever their times. The shipped KB states no individual of both types at one
  time, so `disjointness-audit` is unchanged.
  ([#259](https://github.com/vaelii/vaelii/issues/259))
  [time.md](docs/time.md#a-diachronically-disjoint-pair)
  *Breaks:* `try-assert` of a write stating one term of a diachronically disjoint pair in
  slices whose times meet, which stored the pair and threw nothing, and `:diachronic` as a
  `:violation` no caller read.
  *Migration:* none; write the two memberships in slices that share no time, or use
  `assert`, which stores the pair and reports the clash the settle places.

### Breaking: argtypes

- **A context application's arguments are checked against the function's argument
  declarations before it reifies, and a read naming an application the declarations convict
  is refused.** `assert`, `assert-inert` and `check` read `(arg CxTimeFn 2 time)` and the
  `genlArg`, `quotedArg`, `interArg` and covering forms beside it at each argument
  position. The declarations and the argument memberships are read through the `genlCx`
  ancestors of the context the application reifies into, so a declaration stated in a
  monad binds the slice's arguments. `(CxTimeFn CxStory CxStory)` and `(CxTimeFn CxStory
  2000)` are refused `:arg-type`, while `(CxTimeFn CxStory (YearFn 2000))` stores. The
  check runs under the constraint reading, since a context application is not stored as a
  sentence. A read
  naming an ill-typed application is refused `:arg-type` too, so a fact stored before its
  declaration arrived answers by its `cx/` constant and not by the application.
  ([#259](https://github.com/vaelii/vaelii/issues/259))
  [context-nat.md](docs/context-nat.md#the-representation-reify-the-outer-function-keep-the-argument-structural)
  *Breaks:* `assert`, `assert-inert` and `check` of a fact whose context application's
  arguments violate the function's argument declarations, and a read naming such an
  application, which answered empty or by its constant.
  *Breaks:* `ask`, `ask?`, `query`, `prove`, `provable?`, `sentexes-matching`.
  *Migration:* none; write an argument the declaration admits, or retract the declaration.
  A KB holding such a fact keeps it, and `recover` rebuilds the same reading.

### Breaking: naming

- **A name starting with `Cx` must be a context, and a name ending in `Fn` must be
  function-spelled.** `Cxstory` and `Cxavier` are refused as individuals, the bare `Fn`
  as a function, and `fooFn` as a predicate. `Cx_foo` keeps the refusal it had. A context
  name ending in `Fn` (`CxTimeFn`) stays a context. A reified constant's argument spelling is not judged,
  since the engine mints its `nat/` name. [naming.md](docs/naming.md)
  *Breaks:* `assert` of a name starting with `Cx` that is no context, and of a name
  ending in `Fn` that is no function. *Migration:* rename the name to a spelling that
  carries no marker, or open the KB with `:naming :warn` to store and log it.

### Breaking: storage

- **A durable fork's mount compares the base's stored summary and reads no base record.**
  The index layout moves 26 to 29. A mount over an unchanged base reads no base record,
  and a mount over a grown base reads the summary and the handles at or above the recorded
  end. An index written under layout 26 or earlier is rebuilt from its records at open,
  and an open that recovers rebuilds a summary a crash left short.
  *Breaks:* `(:records kb)`, which now holds a `vaelii.impl.summary/SummaryRecords` wrapper
  that forwards every `RecordStore` method and answers the optional capabilities for any
  store (`ImageFingerprinting` only where the store has it), and an index written under
  layout 26 or earlier. *Migration:* none.
  [overlay.md](docs/overlay.md#a-base-changed-below-its-end) [indexing.md](docs/indexing.md)

### Additive: integrity

- **The `:genl-arg-widening` pass reads a binary predicate's visible `genlInverse`
  edges beside its `genl` edges.** A `(genlInverse P Q)` edge compares P's declared type
  at position 1 with Q's demanded type at position 2, and P's at position 2 with Q's at
  position 1. The finding has the `genl` finding's shape plus `:genl-inverse true`, with
  `:arg` naming P's position. An equal or narrower stated type is not reported.
  `tax/direct-genl-inverses` reads the generals one visible `genlInverse` edge above a
  predicate. The write-path argument check reads the `genl` closure alone, so a
  `:genl-inverse` finding reports a declaration mismatch `assert` does not enforce.
  ([#322](https://github.com/vaelii/vaelii/pull/322))
  [integrity.md](docs/integrity.md#what-a-widening-finding-means)
  *Migration:* none.

### Additive: inference

- **`why-not`, `query-status`, `ask-within` and `prove-within` name a predicate the
  asking context has never seen.** `:unmentioned` lists each such predicate with
  `:stored-in` the contexts that store it out of the reader's view, `nil` when the KB
  names it nowhere, or `:unscanned` when its postings exceed the walk's bound. A predicate counts as
  mentioned when a stored sentex names it or a registry prover claims it by name. The
  read is of stored vocabulary, not belief, so a defeated fact still names its predicate.
  The key rides the first step of an anytime read and every `query-status` depth;
  `why-not`'s sentence arity adds it beside `:not-stored` and `:closed-extent`.
  [troubleshooting.md](docs/troubleshooting.md#a-query-answers-nothing)
  *Migration:* none.

### Additive: naming

- **An individual may carry an underscore or a hyphen, a context may carry either, and a
  function name ends in `Fn` with at least one character before it.** `Baby_Penguin` and
  `South-Pole` are individuals, `CxStory_Time` and `CxStory-Time` contexts, and
  `Start_Of_DayFn` and `Quantity_Fn` function-spelled. Sentences `assert` refused under
  `:naming :strict` for these spellings now store.
  [naming.md](docs/naming.md) *Migration:* none.

### Additive: storage

- **A durable fork whose index half `reindex` rebuilt reopens over a base changed below
  the end it recorded, and keeps every handle it minted.** The reopen posts the merged
  records over the rebuilt index copy, and applies the same record rewrite and firings a
  half holding differences gets. `:fork-base-overlap` remains for a fork whose bookkeeping
  holds digests until a mount over its own base accepts it, and for a fork with no summary
  over a base that grew.
  [overlay.md](docs/overlay.md#a-base-changed-below-its-end)
  *Migration:* none.

### Additive: browser

- **The menubar's Network item and its `/network` page are replaced by Provers, and
  `(provers kb)` answers the registry as data.** The page lists every prover registered on
  the KB in registry order. Each row gives the predicate names it claims, the predicates
  it reads, its cost tier, its completeness claim, and whether it is a built-in or was
  registered on this KB. The read is served as the daemon op `:provers`, so the page works
  under `--attach`. It answers a map per prover with `:name`, `:pred`, `:answers`,
  `:sources`, `:cost`, `:completeness` and `:default?`.
  [web.md](docs/web.md#the-provers-page)
  [inference.md](docs/inference.md#the-pluggable-prover-engine-vaeliiimplprovers-ask)
  *Migration:* none; the qualitative network remains in `qualitative-network`,
  `qualitative-scenario` and `calculi`.

- **The Provers page plans a goal named in `q`, links each claimed functor to its term
  page, and shows an evaluatable's arities and result slot.** The plan is the same
  `query-plan` table `/levels` renders; `ctx` names its context. A census line counts the
  registry by cost tier and completeness, and the reads column names `support-sources`
  and the `SupportingProver` protocol it belongs to.
  [web.md](docs/web.md#the-provers-page) *Migration:* none.

- **The concept graph box zooms and resizes, and a dragged node redraws its edges.** A
  press on a node and a drag moves it, and the box zooms and resizes with the page.
  [web.md](docs/web.md#a-terms-shape-drawn) *Migration:* none.

- **The handle badge draws a shape per sentex family, and `VAELII_FONT` selects the mono
  font.** With Vaelii Mono loaded the badge is one private-use glyph: a circle for a fact,
  a square for a rule, a diamond for a meta-sentex; a ring means derived, a bar negation, a
  dot a defeasible rule, and a split a rule running both ways. The web UI's estimates use
  the shipped Italic face at 400. `VAELII_FONT=system` keeps
  the system monospace stack and the drawn circle, and a font that fails to load falls
  back to the drawn circle. [web.md](docs/web.md#rendering-sentences)
  [operations.md](docs/operations.md) *Migration:* none.

- **A sentence's context is written `∈` in the context's colour.** The separator between
  a sentence and its context is U+2208, which Vaelii Mono carries, and it takes the
  context role colour like the context name.
  [web.md](docs/web.md#rendering-sentences) *Migration:* none.

### Fix: inference

- **A backward proof answers no conclusion the forward chainer holds inert for an argument
  declaration.** A rule's conclusion is checked where it becomes ground in both engines, so
  a convicted answer is not produced and a rule above it reads no answer from it.
  ([#330](https://github.com/vaelii/vaelii/issues/330))
  [argtypes.md](docs/argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)

- **A `preview`'s rollback runs under a bound, so a batch whose forward settle hits
  `:max-derivations` answers instead of holding the writer for hours.** The rollback's
  settle runs under the batch's `:max-derivations` and the new `:rollback-max-ms`, a wall
  clock the caller sets. The audit and the record removal stay outside the bound, so a
  stopped rollback holds no record the batch wrote. A stopped settle answers
  `:rollback-truncated` with `:bounded? true` and leaves its unfinished re-checks on the
  queue for the next settle; a rollback that cannot put the batch back refuses the preview
  (`:rollback-failed`).
  [preview.md](docs/preview.md#cost) *Migration:* none.

- **A preview that removes a supporter of a placed nogood leaves the KB at the same
  handles and reports the placed nogood's removal.** The placed `(contradicts …)` stays
  stored and goes OUT while the batch is in force, and the rollback's settle keeps it at
  its handle or drops it.
  [preview.md](docs/preview.md#what-the-rollback-restores-and-what-it-does-not)
  *Migration:* none.

- **`prove`, `query` and level 7 drop a conclusion the argument declarations hold inert,
  including one whose predicate the head match or an antecedent binds.** The forward
  chainer and both backward chainers agree.
  [argtypes.md](docs/argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)

- **A retracted unit-table row queues the functional-measure pairs naming its unit, so
  the clash the row excluded returns in every arrival order.** `integrate/sentex-removed!`
  hands the departing row to `special/note-unit-row-left!`, which queues the stored tuple
  members naming its unit (`tuple/note-members`); the settle then re-places the pair. The
  clash returned before only when the row's arrival had left the placement owed.
  [quantity.md](docs/quantity.md#a-functional-measure-slot) *Migration:* none.

### Fix: time

- **A conjunction whose open `startOf` or `endOf` goal waits for the literal that binds
  its calendar term answers with the planner on.** The calendar clock reports an endpoint
  goal whose term slot is a variable as applicable at `provers/deferred-est`, where the
  planner had costed it at the zero stored `startOf` facts and run it first.
  ([#324](https://github.com/vaelii/vaelii/issues/324))
  [time.md](docs/time.md#the-calendar-clock)

- **An Allen entailment is rechecked when a `time_point` or `temporal` membership moves the
  point network, so a firing the entailment no longer supports is withdrawn and one it
  supports again rejoins.** [time.md](docs/time.md#the-points-of-a-temporal-thing)

- **A `:default` `time_point` membership that decides a conflict against strictly stronger
  facts alone is defeated.** The point defeat search reads the narrowing's equalities and
  extents. [time.md](docs/time.md#the-points-of-a-temporal-thing)

- **A mixed-dimension `:metric` source names the same two `[dimension base-unit]` keys
  under `:dimensions` as the `:metric-temporal-inconsistency` entry.**
  [stp.md](docs/stp.md#an-unsatisfiable-network-is-a-stored-contradiction)

### Fix: qcn

- **A monotonic sub-predicate fact lifted by a default `genl` edge counts as strictly
  stronger when the region tests whether its stronger facts alone are unsatisfiable.** The
  test reads the fact's own class; the lifting edge is a ground.
  [qcn.md](docs/qcn.md#support-what-an-entailed-relation-rests-on)

### Fix: taxonomy

- **A diachronic declaration move retests only the types whose separations changed.**
  [taxonomy.md](docs/taxonomy.md#the-belief-reconcile-is-scoped-to-the-moved-region)

### Fix: argtypes

- **Under the constraint-only reading, a stored `(not (T x))` convicts an argument declared
  to be a `T`.** The premise sweep reports a premise whose argument's declared type a
  believed denial refutes, where the reading had convicted only by a taxonomy separation. A
  closed extent's negation as failure is not read, so a theory revision is still admitted.
  `assert` stores the sentence and a firing stores its conclusion, so the write does not
  depend on which of the denial and the sentence arrives first.
  ([#306](https://github.com/vaelii/vaelii/issues/306))
  [argtypes.md](docs/argtypes.md#an-argument-constraint-derives-try-assert-refuses-a-separated-argument)

- **A withheld mint a membership nogood holds is placed in the same settle that re-creates
  it, so pruning answers a disjoint `:default` membership OUT in every arrival order.**
  `chain/sync-edge-readings!` re-creates the withheld mint as an edge reading when a
  membership nogood holds its type. `special/withheld-releases` draws the mint rule onto
  the record after the membership family's planning read, so the record's term is queued
  for placement (`membership/note-replan`) and a settle pass with a queued placement runs
  another. Before, `(rock Fred)` answered IN in the 24 orders that end with it under
  `VAELII_PRUNE_SUBSUMED_MINTS=1`.
  [argtypes.md](docs/argtypes.md#pruning-what-the-kb-says-more-specifically--vaelii_prune_subsumed_mints-on)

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

- **The generator cycle check reaches a forward rule from every frontier pattern that
  triggers it, so `:not-stratified` does not depend on assertion order.** A pattern nested
  deeper than `res/default-max-term-growth` stays in the reach as a feed candidate.
  [generators.md](docs/generators.md#what-is-refused)

### Fix: storage

- **A fork mount over a sparse base reads the base's records instead of every handle in
  the empty range.** [overlay.md](docs/overlay.md#a-base-that-grew-between-mounts)

### Fix: refusals

- **A `(set/monotonic …)` or `(set/inert …)` inside an argument term is part of the
  term, so a quoted formula holding one asserts.** `(mentionsFormula Doc1 (Quote
  (set/monotonic (dog Rex))))` was refused `:shape`; the check now reads the sentence's
  formula positions — a connective's operands, a rule wrapper's rule, an `exceptWhen`'s
  query and rule, a query wrapper's query — and stops at a literal, whose arguments are
  terms. A wrapper in an antecedent, a consequent, a query or under `not` is still
  refused `:shape`.
  [kbs.md](docs/kbs.md#text-you-exported-yourself)
  *Migration:* none.

### Fix: browser

- **A click on a graph node opens its term page again; a press and drag still moves it.**
  [web.md](docs/web.md#a-terms-shape-drawn) *Migration:* none.

### Fix: tooling

- **One sync restates a rule held backward at `:monotonic` when the shipped files state
  it forward at `:default`.** A store that held the rule backward at `:monotonic` kept
  that strength through the sync, and the next sync retracted and restated it. The
  strength is now lowered in the same sync, and a second sync's plan is empty.
  [catalog.md](docs/catalog.md#a-loaded-kb-states-this-engines-shipped-contexts)

### Internal: performance

- **A settle re-decides a computed firing by comparing its bound answer against the
  computed literal's answer set, read once per settle pass.** A recover that re-decides
  every firing of a rule with computed antecedents costs the firing count, not the firing
  count times the extent.
  [inference.md](docs/inference.md#what-a-computed-answer-rests-on)

- **The arity register names the perf check or probe that fails without each structure it
  keeps, and the structures no perf check needs are deleted.** The arity length entries
  name `arity-refresh-under-bound-chain` and the `arity-edge-move` and `arity-recover`
  probes; the inert-shape record's queues name `mint-beside-binary-predicates`,
  `bound-type-load` and the new `settle-beside-negates-declarations`. The per-functor
  inert-length record and the class-reach entries are gone, and `check-derived-state.py`
  fails a `decide.arity` row with no `:covered-by`. The taxonomy's flat `(arity P n)`
  cache is deleted: `arity/declared-length` answers a reader from the `:declared`
  bindings it sees, and the perf check
  `declared-length-beside-unseen-declarations` holds the read to its ancestor set. The
  index layout moves to 29, so an index written earlier is rebuilt from its records at
  open.
  [caches.md](docs/caches.md#the-derived-state-register)

- **A closure walk, a separation frame and a cover denial each read less per operation.**
  The closure walk keeps its visited set and stack in mutable collections, a separation
  frame builds one entry-visibility fn and reads the except presence check and the
  reader's `genlCx` ancestor set at most once, and a cover denial reads existence and a
  one-literal prover instead of the conjunction planner.
  [taxonomy.md](docs/taxonomy.md)

- **A KB with no durable store restores the starter from a dump on a later start.** The
  dump root is `vaelii.starter.dump` when set, else `~/.vaelii/starter-dump`, and a KB
  with a durable store loads in full. [web.md](docs/web.md#the-starter-dump)

### Internal: tooling

- **`lein test-parallel` prints each failing test's `lein test :only` line on every run.**
  The block named each FAIL or ERROR by file and line only, and the rerun lines printed
  only at a terminal, so a CI log never named a failing test's namespace.
  ([#323](https://github.com/vaelii/vaelii/issues/323))

- **A memory claim is charged against the larger of `footprint -p` and the process RSS.**
  `footprint -p` can report less than a process's resident memory, so a server already
  past its claim charged headroom it already held, and the slot count read lower than the
  free memory admits.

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
