# Ontological Engineering Principles

- **Covers:** the working rules for adding vocabulary and knowledge to a KB, each with an audit step to run on a vocab PR.
- **Not here:** why a particular piece of the shipped ontology is shaped as it is → [oe-defenses.md](oe-defenses.md). The vocabulary itself → [taxonomy.md](taxonomy.md).
- **Assumes:** you know the KB's metatypes (`genl`, `disjoint`, `partition`, `arg`) from [taxonomy.md](taxonomy.md).

Working rules for adding vocabulary and knowledge to a vaelii KB. Each principle has a short handle, used to cite it, with its full name below; `genlPrinciple` and `specPrinciple` relate a special case to the principle it specializes. `overridesPrinciple` names a principle that this one wins over when the two conflict. Most end with an audit step to run on a vocab PR before it ships.

## give the rationale
*State the context and reason with every principle and design decision*
Every principle and every design decision states its context and its reason: the problem it solves, the case that prompted it, and what it costs. Someone who later weighs whether to keep, override or remove it needs to know why it is there before taking it down. A rule stated without its reason can be followed but not judged: nobody can tell whether the case it guards against still applies.

**Example:** **room for theory revision** says what weakening a fact in advance costs: "A fact weakened in advance gives up inference now for a refutation that may never come." A reader who finds a real counterexample can weigh that cost against the counterexample.

**Audit:** for every new principle or design decision, check that its text says what problem it solves and why. A bare imperative fails.

## name the settling principle
*A modelling decision names the principle that settles it, or what that principle leaves open*
Every modelling decision a PR makes or asks for names the principle that settles it. Most modelling questions are already settled by a principle stated in `docs/oe-principles.md`. A decision that names its principle can be checked against the principle. A decision that names none can be checked only against whoever made it. The principle that settles it then stays unapplied. Naming the principle costs one sentence per decision. A principle named wrongly is visible to the next reviewer.

An ask for a decision names the principle that applies and completes one sentence: "The principle says ___; what it leaves open is ___." When the principle leaves nothing open, the principle decides. No ask is sent. When no principle covers the case, the ask names the closest principle and why it does not fit. The owner's time then goes to what the principles leave open or do not cover. That open or uncovered part is where a principle gets minted or refined.

**Audit:** for every modelling decision a PR makes or puts to the owner, ask which principle settled it, or what that principle left open. A decision that names no principle is a finding, and so is a case no principle covers that does not name the closest principle and why it does not fit.

**Example:** whether to separate a new type from `sempiternal` went to the owner as a choice between two options, with no principle named. A member of the type ends when it is deleted, so the separation is true. **classify before you constrain** settles where the separation is stated. No true parent of the type would derive the separation, so the separation is stated on the type itself. No ask is needed.

## strongest form
*State knowledge in its strongest form*
**specPrinciple:** tightest parent, partition over disjoint, classify before you constrain, room for theory revision
If you're about to assert P, but Q is also true and Q implies P, assert Q instead. The weaker fact stays derivable, so nothing is lost, and the stronger one carries more.

This applies to instance facts, argument types and disjointness alike:
- **Instances:** if a more specific true type exists, use it. If it doesn't exist yet, mint it with its genl and a differentia (a fact its members have that the parent's members lack) rather than settling for the general one. A type whose only content is its name is not stronger, because the engine can conclude nothing more from it: see **no OE calligraphy** and **differentia from near-misses**.
- **Argument types:** type each argument as tightly as the truth allows. If only one kind of thing can fill a position, the arg should name that kind.
- **Disjointness:** state it at the highest level that is true. If `(disjoint A B)` holds and A′ ⊂ A, don't also state `(disjoint A′ B)`.

**Audit:** for every line, ask whether a more specific true fact entails it.

## room for theory revision
*Don't weaken a fact for a counterexample nobody has found*
**genlPrinciple:** strongest form · **specPrinciple:** consistent at each commit
There's always room for theory revision. Don't let a hypothetical future counterexample stop you from stating a fact in its strongest, most useful form today. If one turns up, revise the theory then. A fact weakened in advance gives up inference now for a refutation that may never come.

**Example:** `hollow` is time-varying: a hollow box crushed flat is no longer hollow and is still a box. Nobody could name a thing that is essentially hollow, but that rests on a search, not a proof. State `(set/monotonic (time_varying_relation hollow))` anyway, not a default kept weak against an essentially hollow thing someone might name later.

**Audit:** for every fact written weaker than its author believes it, ask whether a real counterexample is known. If none is, state it at full strength.

## consistent at each commit
*Assume the KB is consistent; revise a theory in one atomic commit*
**genlPrinciple:** room for theory revision
Write as if the KB is consistent. A theory revision is a single atomic, transactional commit: every fact, rule and test it changes lands together. Consistency and soundness must hold at each commit, and need not hold partway through one. vaelii does not enforce this. A KB's authors and the tools they use hold to it.

**Audit:** for a PR that revises a theory, check that the KB is consistent at every commit, and that no commit leaves half a revision behind.

## falsify the antecedent
*Fix a cause by making its condition false, not by retracting a true rule*
A causal rule `(implies C E)` that was true before a fix stays true after it. A fix that removes the cause makes C stop holding: retract the fact C rests on, or bound that fact's time so C holds only until the fix. The KB then keeps the rule, and the rule records why the fix matters. If C recurs, the rule fires again and concludes E. Retracting the rule instead asserts the false claim that C never led to E.

One exception applies. A fix that changes the mechanism makes C no longer lead to E, even if C recurs. The rule is then true until the fix and false from the fix on. Bound the rule's time to the period that ends at the fix rather than deleting the rule, so the KB keeps the rule's history.

**Audit:** for every rule a fix retracts, ask whether the rule was true until the fix. If the rule was true, the fix makes the antecedent false instead, or bounds the rule's time where the mechanism changed. A retracted rule comes with the reason the rule was never true.

**Example:** a rule states that a service with an expired certificate refuses connections. Renewing the certificate makes the expiry fact stop holding, and the rule stays. When the certificate lapses again, the rule concludes the refusals again. A fix that removes the service's certificate check changes the mechanism, so that fix bounds the rule's time to the period that ends at the fix.

## check where both sides are visible
*Check a `…Specified` invariant in the most general contexts that see both assertions*
An invariant such as `predAllSpecified` is checked in each maximal context that can see both the invariant assertion and the assertion being assessed. A narrower context can miss an assertion that the invariant governs.

## look before you mint
*Search everywhere before minting a term*
**genlPrinciple:** DRY
Before declaring a term new, search every place a definition can live: the starter KB, every overlay and knowledge directory, setup and migration code, test fixtures (they show intent), all branches, the live KB, and the discussion history where vocabulary gets proposed. A term "not found" in one place is often defined in another.

## tightest parent
*Parent types: the tightest true one*
**genlPrinciple:** strongest form · **specPrinciple:** walk down, broad under thing
Choose the closest existing parent, not a broad one that happens to be true. If you settle on a broad parent because nothing closer exists, say so in a comment and mark it provisional.

## factor out commonalities
*Name recurring meta-type combinations once*
**genlPrinciple:** DRY · **specPrinciple:** reify a repeated join
Facts can keep stating `(A P)` plus `(B P)` for the same P, where neither A nor B is a genl of the other. Then mint the intersection of A and B and use the intersection. Stating a combination once beats repeating two facts everywhere.

**Check first:** if one type is a genl of the other, stating both is a case of **strongest form**: drop the weaker fact. Example: `core.txt` derives `(genl instance_relation_predicate binary_predicate)` from `(separatedByType binary_predicate relation_kind)`, so `(binary_predicate P)` next to `(instance_relation_predicate P)` is redundant, not a reason to mint an intersection.

## reify a repeated join
*Reify a query of several literals that gets asked often*
**genlPrinciple:** factor out commonalities
A query of several literals that gets asked repeatedly is a candidate for reification as a predicate of its own, with a defining rule. Whether the defining rule runs forward or backward is a separate decision.

Repeated antecedent predicates are a review trigger, not a reason to reject a rule. A rule whose antecedent uses one predicate three times, or uses several predicates twice each, often joins a positive concept the KB has not named. Derive that concept with a defining rule of its own, and use the concept once in the rule. One predicate used twice is common, as in a transitivity rule, and is no trigger on its own.

**Audit:** for every new or changed rule, count each predicate's uses in the antecedent, counted as **large rules are a smell** counts literals. For a predicate used three times, or for two or more predicates used twice each, name the positive concept the uses join and derive it, or state why the rule needs each use.

A join repeated across rules is the same smell as one repeated inside a rule. A rule whose antecedent restates another rule's antecedent, or the body of a definition, copies a decision the KB already makes in one place. When the decision changes, every copy has to change with it. A copy nobody finds still gives an answer the KB no longer gives anywhere else. The fix names the concept the copied literals join and derives it once, or reads the existing rule that owns the decision. Where the engine cannot read that rule from the copy's position, the gap is an engine limitation to file as an issue. A forward join over a predicate concluded only backward is one such position. Keeping the copy is a workaround that weakens the ontology, so it needs an explicit decision (see **ontology over quirk**). A kept copy carries a comment naming the rule it restates and the issue that tracks the gap.

**Audit (across rules):** for every new or changed rule whose antecedent restates another rule's antecedent or a definition's body, name the existing rule that owns the decision, or a case where the two should answer differently. Ask: "If we changed how this decision takes effect, how many rules would we have to edit?" More than one means the decision was copied. For every new domain-specific term, ask: "If I created a sibling of this term for another domain, how much would I have to duplicate?" Anything more than the sibling's own kind term and its own defining facts and rules needs a stated reason.

**Example:** a rule concluded that a noticed defect had a cause on record at the time it was noticed. Its antecedent restated, literal for literal, the inertia test that concludes `holdsAt`: an initiating event before the noticing, and no terminating event that the KB does not place at or before that event or at or after the noticing. A change to how a terminating event takes effect would then need edits to both rules. The decision belongs to the inertia rules alone.

## large rules are a smell
*A rule with many antecedent literals or many terms is a review trigger*
A rule whose antecedent has many literals, or whose text has many terms, often states several concepts at once that the KB has not named. The KB joins each unnamed concept again in every rule that needs it, and no query or fact can name the concept. A large rule is a review trigger, not a reason to reject the rule. Some true conditions need many literals, and a rule whose reviewer finds every literal needed stays as written.

A count of a rule's antecedent literals includes the literals inside `and`, `thereExists` and `unknown`. A count of a rule's terms covers the whole rule, consequent included, and includes the terms inside `and`, `thereExists` and `unknown` too. The oe-review lens that holds this principle sets the threshold for each count.

The fix names the concepts the literals join, and derives each concept with a defining rule of its own (see **reify a repeated join**). The large rule then uses each derived concept as one literal.

**Audit:** for every new or changed rule, count its antecedent literals and its terms. For a rule over either threshold, name the concepts its literals join and derive each one, or state why the rule needs every literal.

## nesting values aren't individuals
*If values want a hierarchy, they aren't individuals*
Individuals take no genl. When an enumeration of individuals (`ReadAccess`, `WriteAccess`, …) starts wanting "write implies read", it was the wrong representation: make the distinctions predicates (`hasWriteAccess` genl `hasReadAccess`) or collections.

**Example:** with access kinds as individuals (`ShellAccess`, `WriteAccess`, `AdminAccess`), "admin implies write" has nowhere to live. As predicates, or as denotational functions with their corresponding predicates (see **don't skip the predicate**), it is a `genl` edge.

## unions are a smell
*A union type or a disjunctive argument usually marks a needed refactor*
A type defined as the union of two kinds, or an argument that accepts either of two kinds, often marks a concept split badly between terms. A union type usually separates into two coherent types. A predicate whose argument takes either of two kinds usually overloads two predicates, or wants the common parent of the two kinds.

**Example:** a `claims` whose argument 1 takes an information-or-carrier union overloads two relations. `agentClaims` relates an author to a sentence, and `carries` relates a message to the quoted sentence the message bears.

**Audit:** for every union type, every argument typed by a union and every `or` in a definition, name the split or the common parent that removes the union, or state why neither exists.

## one relation, one kind of fact
*A relation's comment and its uses state the same kind of fact*
A relation's comment defines one kind of fact, and every use of the relation states that kind. A relation whose uses need a second kind conflates two relations. A rule or query written for one kind then reads facts of the other kind, and concludes what nobody stated. Split the relation into one relation per kind, each with its own comment and arg constraints, and move each use to the relation whose kind the use states.

**Audit:** for every relation a PR adds or uses, read the relation's comment, then name the kind of fact each use states. A use whose kind differs from the comment's kind is a finding: split the relation, or correct the use.

**Example:** a "subgoal" relation's comment defined a world fact, a condition necessary for a goal to hold. The relation's uses stated a plan fact, a step an agent adopted toward the goal. A necessary condition holds whether or not any agent adopts it, and an adopted step can be unnecessary. The fix splits the relation into a necessary-condition relation and a plan-step relation.

## steps don't prove the goal
*Don't promote a plan decomposition to a truth condition without warrant*
A rule `(implies (and A B) G)` that states a justified truth about the world may prove G, and an argument for G that uses the rule still argues G. An agent's adopted steps toward G carry no such warrant. Calling the steps subgoals does not make them jointly sufficient for G, so no rule concludes G from the steps being done. A separate status for G, such as "every subgoal done", kept beside the sentence G can disagree with G, and nothing reconciles the two. Where the implication is wanted, state it as a check that flags every step done while G does not hold. The check reports an incomplete decomposition and asserts nothing about G.

**Audit:** for every rule that concludes a goal sentence, name the world fact that makes the rule's antecedent sufficient for the goal. A rule whose only warrant is that its antecedents are an agent's adopted steps becomes a check. For every status kept beside a sentence, ask whether the status can disagree with the sentence, and read the sentence instead where it can.

**Example:** a plan listed the steps an agent adopted toward a goal, and a proposed rule concluded the goal once every listed step was done. Nobody had shown the steps complete, so the rule could assert a goal that does not hold. A check that flags every step done while the goal does not hold reports the incomplete decomposition, and the goal sentence stays the one record of whether the goal holds.

## different-type genl
*Beware predicate genls between differently typed args*
`(genl P Q)` where P's args are typed more broadly than Q's can silently widen types: every P fact mints memberships Q's arg types require. Prefer a guarded rule:
```
(implies (and (P ?x ?y) (T1 ?x) (T2 ?y)) (Q ?x ?y))
```
T1 and T2 are named separately because Q's two arguments can have different types.

**Example:** `(genl parentOf Q)`, where `parentOf` takes any animal and Q takes persons, makes every dog's parent a `person`. The guarded rule concludes Q only where both arguments are persons.

## meaning, not name
*Comments state the meaning, not the term again*
**specPrinciple:** references in seeAlso, implementation details out of comment
A comment that restates the term's name adds nothing. Say what membership or the relation *means*, and give examples, including the hard ones, as the term's example lines (`positiveExample`, `negativeExample`, `borderlineExample` or their `…ExampleComment` siblings).

## no natural-language reading
*A modelling choice never rests on how a natural language reads*
A predicate's name, its argument order, its direction and the split between an attribute and a relation are chosen from what the KB states, never from how the sentence reads in English or any other language. A natural language's syntax and idioms evolved, and they are not a model of the domain. A reading that pulls toward one choice stands in for a distinction the KB does not state yet: an argument role, a correspondence position, a direction of functionality. State that distinction as a fact or a rule, and the choice follows from it.

**Audit:** for each naming, argument-order or modelling choice in a vocab PR, the stated reason cites KB content, not how the result reads.

**Example:** `(startOf ?interval ?instant)` puts the interval first because `(functionCorrespondingBinaryPredicate StartFn startOf)` reads the function's value from the last argument (time.txt), not because "start of" reads that way in English.

**Example:** English phrases of the form adjective-noun suggest a `genl` edge from the phrase's type to the noun's. Blue paint is paint, a cute kitten is a kitten, and a snarky construct is a construct. The same form gives three other answers:
- **Never a member:** no fake diamond is a diamond at any time. The pair is `disjoint`.
- **Never a member at the same time:** a former president of the chess club held that office earlier and does not hold it now. The pair with "president of the chess club" is `diachronicallyDisjoint`. A `disjoint` is false, since one person is the club's president first and its former president later. The club has to be named, because a former president of one club can be president of another at the same time.
- **Sometimes a member:** some alleged thieves are thieves, some are not, and some thieves were never accused. The pair is `orthogonal`.

One adjective can give different answers for different nouns, and **what ends a member** settles this pair. A dead cat is not a cat, since an organism ends at death. A dead heart is still a heart, since a body part does not end when its organism dies.

So the edge rests on whether every member of the phrase's type is a member of the noun's type (see **walk down**), never on the form of the phrase.

## classify before you constrain
*Classify before you constrain*
**genlPrinciple:** strongest form
When you're about to assert a constraint (especially `disjoint`), first check whether the types are classified as tightly as the truth allows. If a missing true genl would make the constraint derive, add the genl and drop the constraint.
- One genl does the work of many disjoints, and keeps working as the KB grows.
- It says *why* the separation holds.

**Example:** a type X with only a social genl needs a hand-written `(disjoint X Y)`. If X also has a true physical genl P, and `(disjoint P Y)` holds upstream, the disjointness derives and the hand-written line is redundant. The gap is the missing genl, not the missing constraint.

Classify before you constrain covers `genl` and the declarations like `genl`, `disjoint` among them. It loses to **no silent side effects** for `arg` and the declarations like `arg`: arg constraints are stated on every predicate of arity 2 and up, even where a better classification entails them.

**Audit:** for every `disjoint` and every arg constraint, walk both terms up their genl chains. An explicit `disjoint` that a better classification entails is a smell. Where a better classification entails an arg constraint, add the missing genl and keep the arg constraint.

## DRY
*One thing, one representation*
**specPrinciple:** factor out commonalities, look before you mint, state it once
If the same thing is represented two ways at the vocabulary level, merge them when feasible: two encodings drift apart, get queried inconsistently, and contradict silently.

Merging is infeasible when the encodings put some dimension (time, modality, provenance) in structurally different places. Example: a Davidsonian event encoding gets time from an assertion about the event, while an n-ary predicate gets it from the context it's asserted in. Then keep both, bridge them with explicit rules, and say why in a comment.

This is about vocabulary. Instance-level duplication can be fine for a good reason, e.g. two sources asserting the same fact, kept separately for provenance.

DRY loses to **no silent side effects** for `arg` and the declarations like `arg`: a constraint that should hold after an edit to the facts it follows from is stated directly, though the KB derives it.

## state it once
*Don't state what the KB already derives*
**genlPrinciple:** DRY
If a fact follows from facts already stated (a genl implied by an intersection or a chain of genls, a disjoint implied by a partition or by two types' placements), don't state it. A stated redundancy is a second source for the same knowledge: when the facts it follows from change, it stays behind and asserts something nobody chose.

Two exceptions, each marked with a comment saying which one applies:
- **Implementation:** the engine needs the fact stated, for example because it reads the fact directly and doesn't derive it, or because it must hold in a context that can't see the facts it follows from.
- **Documentation:** stating it makes the KB easier to read or browse, for example the parent edges an intersection implies.

The same holds for comments. A comment doesn't restate a definitional assertion the KB already makes: no "the complement of X", "with Y it partitions Z" or bare member list when a `partition`, `intersection` or `genl` says it. The comment says what membership means, and leaves the examples to the term's example lines (`positiveExample`, `negativeExample`, `borderlineExample` or their `…ExampleComment` siblings) and the structure to the assertions.

State it once loses to **no silent side effects** when the two conflict. Arg constraints are stated on every predicate of arity 2 and up, even where the predicate's `genl` edges derive them.

**Audit:** for every new `genl`, `disjoint` or arg constraint, ask whether the rest of the KB already entails it. If so, drop it, mark which exception applies, or, for an arg constraint, keep it under **no silent side effects**. For every comment, delete any clause that a definitional assertion already states.

## no silent side effects
*Make an edit's consequences explicit*
**overridesPrinciple:** DRY, state it once, classify before you constrain
When a constraint should hold however another part of the KB is later edited, state it directly on the term it constrains, even if the KB derives it today. A derived constraint changes whenever a fact it follows from changes, and the edit that changes it does not mention it. A stated constraint changes only through an edit that names it.

**Scope:** this principle covers `arg` and the declarations like it, which state what a predicate's positions accept. It does not cover `genl` and the declarations like `genl`, `disjoint` among them: a `genl` or `disjoint` the KB derives follows **classify before you constrain** and is dropped.

**Example:** state arg constraints on every predicate of arity 2 and up. A predicate inherits arg constraints through its `genl` edges, so an edit to those edges would change which arguments the predicate accepts. Stated on the predicate, its arg constraints stay the same when its `genl` edges change.

**Limit:** a unary predicate carries no arg constraint, because its `genl` edges conclude its argument's types and an `arg` declaration would duplicate that hierarchy with a second justification for each conclusion: unary predicates give types, other predicates require types ([argtypes.md](argtypes.md#a-unary-predicate-carries-no-arg-declaration)). A stated arg constraint strictly weaker than one the predicate inherits is redundant either way. While the inherited constraint holds, it entails the weaker one. After an edit removes the inherited constraint, the weaker one does not keep the constraint the predicate had.

**Audit:** for every constraint a vocab PR leaves to derivation, ask whether it should hold after an edit to the facts it follows from. If so, state it. For every edit to a `genl` edge, list the arg constraints it changes on the terms below it.

## don't skip the predicate
*Don't skip the predicate*
Whenever you define a function, also define the predicates that relate each of its arguments to its result, and write rules in terms of those predicates. Skipping them forces a syntactic commitment (terms must be represented as non-atomic terms), and the representation should be semantic and syntax-agnostic. A waiver is a named decision, not a default.

## abilities factor out
*A predicate named for an ability splits into `able` and an activity*
A proposed predicate whose name starts with "can" or "able" bundles an ability with an activity. State the activity as a term of its own, and state the ability with `able`, `may` or `can`. The activity's `genl` hierarchy then carries over to the ability, because `(transitiveInArg able 2 genl)` holds.

**Example:** `(able ?x flying)` with `(genl flying travelling)` answers `(able ?x travelling)`. A predicate `canFly` supports no such conclusion.

**Audit:** for every new predicate named `can…` or `able…`, rewrite the predicate as `able`, `may` or `can` with an activity term, or state why the split fails.

## walk down
*Tighten genls by walking down*
**genlPrinciple:** tightest parent
To find a type's most specific genl, start at its current genl and try each direct spec: is every member of the type really a member of that spec, in the real world? If so, tighten, and recurse. Query the direct specs from the KB rather than recalling them.

A type that states no `genl` starts the walk at `thing`. Arity makes a predicate a type ([naming.md](naming.md)), so a type with no `genl` path to `thing` is still a type.

## broad under thing
*Few direct specs of thing, all broad*
**genlPrinciple:** tightest parent
Very few types should be direct specs of `thing`, and those should be very broad. A narrow type directly under `thing` usually means a missing intermediate genl, and that gap also hides disjointness (see **classify before you constrain**). Tighten it with **walk down**.

## match the siblings
*Keep a type consistent with its siblings*
When ontologizing a type, check its siblings: everything it is `disjoint` with, and its `seeAlso` and `termsRelated` partners. Siblings should be placed at the same level and described in the same terms. An asymmetry between siblings is either a finding or a comment, never an accident.

## partition over disjoint
*Can `disjoint` be a `partition`?*
**genlPrinciple:** strongest form
A special case of **strongest form**. For every `(disjoint A B)`, look for a C whose members are exactly A ∪ B (plus any other pairwise-disjoint siblings). If the parts cover C, state `(partition C A B …)` and drop the disjoints it implies.

## measure a removed separation
*Measure a removed separation before shipping it*
Removing or narrowing a `disjoint`, `partition` or `separating` changes what the KB rules out, often far below the pair it names: dropping `(disjoint organism artifact)` turned 320 pairs unknown, `dog × building` among them. Run `disjointness-audit` before and after, list the pairs that turn unknown, and restate at the tightest true level the ones that still hold (see **strongest form** and **classify before you constrain**). `disjointness-coverage-ratchet` fails a drop; lowering its floor names the pairs given up.

**Audit:** the PR states the disjoint and unknown pair counts before and after, and names the lost pairs it does not restate.

## top unknowns
*A disjointness audit always reports the top unknowns*
Alongside inconsistencies, list the top 5 type pairs whose relationship is unknown (neither disjoint, nor genl-related, nor declared `orthogonal` or witnessed by a shared instance), ranked by how many open pairs one decision would settle, each with a proposed decision.

## does it have rules?
*Include X in concept Y? Compare what's true of each side*
**genlPrinciple:** no OE calligraphy
For a boundary question ("are prosthetics body parts?"), list the facts and rules true of X-with-Y and of X-without-Y. A side with nothing of its own, or only exceptions, isn't worth representing. Both sides rich usually means two concepts, often a type plus a role relation. A word naming each side counts for nothing (**no natural-language reading**).

## no teleology
*No teleology in a type's definition*
**specPrinciple:** kinds in arg constraints
A type says what a thing *is*, not what it's for. A type defined by purpose, capacity for a role, or designer intent ("can serve as", "used for", "made to") sweeps in every idle instance. Most pacemakers are nobody's body part; most are old trash.

**Audit:** if a type's comment defines membership by purpose or role, make it a relation (`bodyPartRoleOf ?thing ?body`), put the role's rules on the relation, and type its args by what the fillers are.

**Verb test:** read the verb that defines membership. A process or agency verb (operates, is used, serves, does work) brings purpose in. A stative verb (contains, has as a part, is made of) defines by structure, and the type it defines is rigid.

**Example:** a candidate `device` defined as "operates when powered" admits a brick warming in sunlight and a one-piece whistle. A `tool` defined as "used to perform work" admits a rock used as a hammer. `electronic_device`, "contains an electronic circuit", admits a dead phone and excludes the whistle. `machine`, "has parts that move relative to each other, driven by an energy source", admits a stopped clock.

**Examples:** a type `necessarily_part_of_something` is purpose in disguise. A broad `body_part` meaning "anything that can do the work of a body part" takes in every prosthetic; the kind plus a role relation keeps the two apart.

## kinds in arg constraints
*An arg constraint names a kind; a capacity that comes and goes is a time-varying fact*
**genlPrinciple:** no teleology
An arg constraint concludes its type in each context that sees the fact and the constraint ([argtypes.md](argtypes.md#where-a-mint-is-placed)). A fact of a `time_varying_relation` stated in a time slice holds in that slice and in the slices under it. The arg constraint of a time-varying relation therefore concludes its type only in the slices where the fact holds, and that type may be time-varying. A fact of a `time_invariant_relation` holds at every time its fillers exist. A `time_agnostic_relation` can have an eternal spec, as `parentOf` has genetic `parentOf`, and `genl` concludes the general relation wherever a fact of the spec holds. A fact of an `eternal_predicate` stated in a time slice is copied into the context the slice slices, so every slice of that context sees the fact ([contexts.md](contexts.md#eternal_predicate-a-fact-stated-in-a-time-slice-holds-in-what-it-slices)). The arg constraint of a relation that is not time-varying therefore names a rigid type, a `time_invariant_relation`. A capacity such as sight, or being able to act right now, can be lost by a thing that goes on existing. Such a capacity is anti-rigid, a `time_varying_relation`. On a relation that is not time-varying, state the capacity as a time-varying fact, with `able` and an activity term or with a sense fact, and type the argument by the kind. So `(arg parentOf 1 alive)` would conclude a dead genetic parent alive in every slice.

**Audit:** for every arg constraint a vocab PR adds or changes, check that the type it names is time-invariant, unless the constrained relation is a `time_varying_relation`. Where a relation that is not time-varying has an argument typed by a time-varying type, name the kind its fillers belong to, type the argument by that kind, and state the capacity as a time-varying fact.

**Examples:** a person in a coma is still an agent. Agency is the kind, and acting right now is a time-varying fact about the person, so an argument that takes an agent names the agent kind. A per-sense type such as `seer` would be anti-rigid, because someone who goes blind goes on existing. The only differentia `seer` has is "can see", and `(able ?x seeing)` already states that (see **abilities factor out** and **differentia from near-misses**).

## beware entity
*Beware "entity" (a discrete, countable object)*
It looks like a natural kind and is far slipperier. Temporal and spatial slices of a thing ("Einstein while at the patent office", "Einstein minus his left pinky toe") behave almost exactly like the thing. Don't make discreteness a type's differentia; pick one that slices and parts inherit (made, grown, alive, has mass), or say explicitly how they're treated.

**Example:** "discrete objects whose form came from being made" excludes a slice of a made thing. `made`'s differentia, being shaped by an agent's action (found with **differentia from near-misses**), holds of a slice as of the whole.

## what ends a member
*Can one thing be both? Ask what ends a member of each*
Before stating an `orthogonal` between two kinds, or removing a `disjoint` between them, ask what ends a member of each. An organism ends at death; an artifact survives breakage as a defective one (a sunk ship is still a ship). Kinds whose members persist under incompatible conditions share no instance, and a case that seems to be both is one kind plus a relation: an engineered bacterium is an organism with an `engineeredBy`, and a bamboo fence is a plant in a role. Being made on purpose doesn't change what a thing is. (Symons, "The Individuality of Artifacts and Organisms", 2010; OntoClean's incompatible identity criteria.)

**Audit:** every `orthogonal` between kinds names a witness and says what ends it under each kind.

## differentia from near-misses
*Find a type's differentia from its complement*
**genlPrinciple:** no OE calligraphy
List the members, then the near-misses: things under the same parent that aren't members. A property is the differentia only if every member has it and no near-miss does. If none survives, the type has no differentia and isn't worth reifying. The near-miss list is often a list of sibling types waiting to be named.

**Refinement audit:** before accepting a proposed classifier:
1. State what membership means under its parent, not just a list of familiar members. Fix the intended reading and context where a word has episodic, habitual or modal uses.
2. Give positive controls and close non-members under that parent, with a reason each belongs or does not. Challenge the proposed differentia with cases sharing its arity, argument types or temporal variation; those features need not capture its meaning.
3. Separate essential meaning from accidental association. A relation may be asserted, learned or changed in a happening without that relation itself describing a happening. For a proposed happening classifier, contrast an occurrence with a held state, not merely a changing truth value with a fixed one.
4. Ask what each classification would let the KB conclude or rule out (**does it have rules?**). Examples test a proposed definition; a finite list does not establish its necessity or sufficiency. Revise the definition when a real counterexample defeats it.
5. State the defining facts or rules where possible (**represent the definition**). For two encodings, make their argument/role mapping and context or temporal correspondence explicit; do not substitute an unrelated existential witness or assume a unique occurrence from the same participants.
6. Distinguish the semantic criterion from what the current engine can check (**truth, not provability**). Record which expected conclusions are derivable, which exclusions have explicit support, and which cases remain open. Failure to derive membership is not a negative control's proof of non-membership.

## no naked terms
*Hypothesized vocabulary comes with its definitional assertions*
Every proposed term, even in a thought experiment, ships as a block: its metatype(s), `genl`, its arg constraints (arity 2 and up), its `disjoint`/`separating`/`orthogonal` relations to siblings, and its `comment`. Where they apply, also relation properties (`transitive`, `functional`, …) and `termsRelated`/`seeAlso`. A term without its definitional block can't be evaluated yet.

## ontology over quirk
*Ship the right ontology over an engine quirk*
When the right form (an intersection, a partition, a definitional rule, removing a redundant edge) collides with an engine quirk, test fragility or extra work, ship the right form and fix the engine or the tests. Workarounds that weaken the ontology need an explicit decision. A real engine bug that would corrupt answers is surfaced, not quietly worked around.

## truth, not provability
*Whether a sentence is true doesn't depend on how the engine proves it*
**specPrinciple:** no pragmatic literals, avoid unknown
A KB author states true facts in their natural form, without knowing anything about the inference engine. The truth of a sentence doesn't depend on the order its conjuncts are written in, or on the path the engine takes to prove it ([from-prolog.md](from-prolog.md#what-your-habits-will-do-here) covers clause order). Where the natural form costs too much or proves less, the gap is an engine limitation to surface and fix, not a reason to change what the KB says (see **ontology over quirk**). Example: a definition stated as two genl edges instead of an intersection proves that each member of the defined type is a member of both parents, but doesn't prove the converse, that a member of both parents is a member of the defined type. The missing converse is lost entailment, and the fix belongs in the engine. Failure to prove a sentence is not evidence of its negation. Example: a rule that concludes "nothing of kind K holds" from an `(unknown …)` over a registry is sound only where the registry is the complete record of K. Such a rule states where its closed world comes from, for example a `closed_extent_predicate` or `closedExtentForArg` grant on the registry's predicate.

## no pragmatic literals
*Never add a literal to a rule only to steer the engine*
**genlPrinciple:** truth, not provability
A rule's antecedent states the conditions under which the rule's conclusion is true. A literal added only to suppress a false positive, prune a search or order a proof makes the rule state a condition its author does not believe. vaelii is not Prolog. When a rule fires where the rule should not, find the missing fact, declaration or check, and state that fact, declaration or check instead.

**Audit:** for every literal in a new rule, ask whether the conclusion is false when the literal fails. A literal whose only job is steering the engine comes out, and the fact the literal stood in for goes in.

## avoid unknown
*State the positive fact where the data is complete, rather than conclude from an `unknown`*
**genlPrinciple:** truth, not provability
A conclusion drawn from `(unknown S)` rests on the absence of S. A justification has no out-list ([naf.md](naf.md#nothing-is-stored)), so the conclusion's justification names no handle for that absence. When S arrives, the TMS has no support to withdraw, and the conclusion goes only when a re-check re-decides the firing. Every consequence of the conclusion waits on that re-check too. Where the inference path can reach its conclusion without the `unknown`, re-architect the path.

Prefer the positive fact, stated where the data is complete. The observer that read the complete record asserts the positive fact. The fact has a handle, so when new evidence leads the observer to retract the fact, the TMS takes every conclusion resting on the fact OUT. The fact's warrant is bounded by a watermark: the observation covers the record up to the last point the observer read completely. Past the watermark, a missing entry means "not observed yet", not "observed none". So the positive fact claims only what the observation covered.

**Example:** an `unknown` inside an `unknown` fails in opposite directions on missing data. The rule below concludes that every reviewer of a change approved the change.
```
(implies (and (change ?c)
              (unknown (thereExists ?r (and (reviewerOf ?r ?c)
                                            (unknown (approved ?r ?c))))))
         (fullyApproved ?c))
```
A reviewer assignment not yet recorded makes the inner `thereExists` fail, so the rule concludes `fullyApproved` too early. An approval not yet recorded makes the inner `unknown` hold, so the rule withholds `fullyApproved` from a change every reviewer approved. A `forall` antecedent desugars to the same nested form ([from-prolog.md](from-prolog.md#negation)). The first fix derives the positive concept the double negation hides, an outstanding review, and negates once: the review record asserts `(reviewPending ?r ?c)` for each requested review not yet approved, and the rule reads `(unknown (thereExists ?r (reviewPending ?r ?c)))`. The better fix states the positive fact where the data is complete. The importer that read the change's complete review record up to its watermark asserts `(fullyApproved ChangeA)`. When the importer reads a reviewer assigned after the watermark, the importer retracts the fact, and the TMS takes every conclusion resting on the fact OUT.

**Audit:** for every rule with an `unknown` antecedent, derive a conclusion from an incomplete registry, then add the missing evidence. The conclusion and every consequence of it must lose support. Where they keep it, restate the inference path with a positive fact. An `unknown` nested inside another `unknown` is a finding unless the PR states why no positive concept replaces the inner one.

## ignorance-based solutions
*Relevance comes from the query, not from what the KB happens to reify*
An ignorance-based solution works only because the KB reifies exactly the terms one case needs. Test an inference path against hundreds of analogous facts, rules, predicates or contexts. For a quantity, including time, test the path against infinitely many values. A path that then fails, or stops answering in useful time, conflates "is this relevant?" with "is this reified?". Relevance is relative to the query, and a design keeps the two questions apart.

**Example:** a proposed temporal network for a context took only the intervals that the context's own facts mention. One context with a hundred unrelated intervals breaks such a network, so the network has to choose intervals by the query.

**Audit:** for every rule, test or algorithm that reads the facts present, ask whether the result stays correct, and arrives in useful time, after a hundred unrelated facts of the same shape are added.

## quoted terms are opaque
*Inference and canonicalization stay outside a `Quote`*
A quoted term is opaque: no relation property, such as commutativity, applies inside a quotation, and no rule canonicalizes a quoted term's parts. A representation that needs inference or canonicalization over some parts keeps those parts outside the `Quote`, and quotes only what must stay a mention.

**Example:** `(RulePairFn (Quote R1) (Quote R2))` quotes each rule and keeps the pair outside both quotations. `(commutative RulePairFn)` then makes the two orders of the pair one term (core.txt).

**Audit:** for every `Quote` in new vocabulary, list what the KB must conclude about the quoted term's parts. Each part on that list moves outside the quotation.

## event arg1
*The Davidsonian convention: the event goes in argument 1*
Any relation of arity 2 or more that takes an event takes it as argument 1.

**Audit:** for every relation with an argument typed `event` (or a spec of it), the event is argument 1.

**Example:** `(output ?event ?thing)`, not `(productOf ?thing ?event)`. `doneBy ?event ?doer` follows the same convention.

## events for comparisons across time
*Reify events when a rule compares one time with another*
A rule whose literals all hold at one time needs no reified event. State its facts in time slices, and the engine intersects the slices: the conclusion holds wherever every literal holds. The common case, such as one fact that holds while another holds, gets its time for free.

A rule that compares one time with another needs reified events. "How long since" and "whether anything happened in between" are comparisons of this kind. A time-dependent predicate takes its time from the context, and a rule is refused `ist` in every position ([contexts.md](contexts.md#ist-find-or-create-in-a-context)). So a rule over context slices has no way to name the earlier slice. Reified events give the times through `happens`, and CxChange fluents carry what holds between them.

**Example:** "the count has run for at least N days" compares the present with the moment the count started. The rule reads `(holdsAt (RunFn ?service ?start) ?now)` and `(happens ?start ?began)`, and measures from `?began` to `?now`. Written over slices alone, the rule would need the slice in which the run began, and no rule can name it.

**Audit:** for every new rule, ask whether its conclusion at a time depends only on facts at that same time. If it does, state the rule without events. If it depends on an earlier time, state it over reified events and CxChange fluents.

## unbounded arity for same-type lists
*Unbounded arity suits a list of same-type arguments, not optional arguments*
An unbounded-arity predicate suits a relation over any number of arguments of one type, as `different` and `commutativeInArgs` are. Unbounded arity used for optional arguments makes rules hard to write and factors the relation poorly. Give each optional argument's relation a fixed-arity predicate of its own instead.

**Audit:** for every new `unbounded_arity_predicate`, check that every argument position takes the same type and that no position is optional.

## default or enumerate
*Default + exception vs. enumeration*
When choosing between a default rule with exceptions and an explicit list of every known case, ask about a member that isn't listed:
- If something new were discovered, would you expect the default rule to apply?
- If you hypothesized something, would you want the default rule to apply?
- In a fictional or counterfactual context, would you expect the default rule to apply?

These are considerations, not a required check. The more you'd expect or want the default to reach new, hypothesized and fictional members, the better a default with stated exceptions fits. Where it shouldn't reach them, enumerate the known cases and conclude nothing about new ones.

**Example:** `metal_stuff` is a `solid` by default, and the stated exception is a portion in a phase other than solid, as a portion of liquid mercury is. A newly found, hypothesized or fictional metal should come out solid.

## catbus principle
*Monotonic until a real fiction needs the overlap*
**specPrinciple:** default or enumerate
State a separation `:monotonic` in CxUniverse unless an existing fictional work shows a member of both types. One such example is enough: weaken the CxUniverse statement to default strength and restate it `:monotonic` in CxRealWorld, which fiction contexts do not inherit. A hypothetical example is not enough.

**Example:** the Catbus in *My Neighbor Totoro* is both a cat and a bus, so `(disjoint animal vehicle)` is a default in CxUniverse and monotonic in CxRealWorld.

A type `genl` edge follows the same rule: state it `:monotonic` unless an existing member of the subtype is not a member of the supertype. A fictional member weakens the edge in CxUniverse and leaves a `:monotonic` copy in CxRealWorld; a real member weakens it everywhere. A `:default` edge gives each member of the subtype a supertype membership that a denial undercuts ([inference.md](inference.md#an-edges-reading)).

**Example:** a watch taken apart and rebuilt is tangible and intermittent, so `(genl tangible uninterrupted)` is a default.

**Audit:** for every default-strength separation that has a monotonic copy in CxRealWorld, name the fictional work and the member that justify it. For every default-strength type `genl` edge, name the member that justifies it.

## no OE calligraphy
*True and useful, not OE calligraphy*
**specPrinciple:** does it have rules?, differentia from near-misses
The KB exists so an inference engine can conclude useful, true things about the world. When making a modelling choice, weigh what is useful as well as what is true: list what each option lets the engine conclude (new derivations, clash checks, persistence over time) and what it forbids. An option that is true but licenses nothing, or that defines a class almost nothing can belong to, loses to one that is true and does inference work.

**Audit:** What would common sense let someone conclude or rule out about a particular case? Test that consequence, not just the classification that explains it. Hold the other facts fixed so the test turns on the distinction the edit makes.

**Example:** Suppose fictional characters are acausal in CxRealWorld. A test that derives `acausal` for Claudius stops short: it can pass while the KB still lets Claudius poison someone. Can Claudius be the doer of a poisoning? Keep the poisoning and its victim fixed and valid in both contexts. Use the constraint-only reading (`tu/without-entailing`). The default reading derives the argument's type instead of convicting the argument. In CxRealWorld, look for a problem matching `{:type :arg-type :position 2 :expected causal}` in the result of `tu/check-or-conviction` for `(doneBy Poisoning1 Claudius)`. Check two positive controls. In CxRealWorld, replace only Claudius with a real person. In a story context CxHamlet that sees CxWell and not CxRealWorld, keep Claudius as the doer. Assert each control sentence and check with `v/ask?` that the KB believes the sentence.

## references in seeAlso
*References go in seeAlso/termsRelated, not comment prose*
**genlPrinciple:** meaning, not name
A pointer to another term belongs in `seeAlso` (one-way) or `termsRelated` (a symmetric cluster), not in a comment. The comment says what the term means.

## OE over code over text
*Prefer representation over code over prose*
**specPrinciple:** represent the definition, state the comment, references in seeAlso, state the expected data first, implementation details out of comment
Knowledge stated in the KB beats knowledge enforced only in code. Knowledge enforced only in code beats knowledge written only in prose. A representation is the most precise form, and the engine can check it. Code is checked, but the KB cannot read it. Prose is neither checked nor readable by the KB. In general, the more logical a form is, the better, and the more freeform its text, the worse.

**Example:** a term's examples climb the same ladder. An example in a `comment` ("such as a process") is the worst form: nothing marks it as an example. A `positiveExampleComment` is better, because it states that the string is an example, of which term, and of which kind. A `positiveExample` is better still, because `curation_test` proves its quoted sentence in the example's own context. A rule that concludes the membership is best.

**Audit:** for each constraint a PR adds in code or in prose, ask whether the KB could state it. For each example a PR adds to a comment ("such as", "for example", "e.g."), state it as a general fact or rule where the KB can (a `genl` edge, a rule). Otherwise move it to `positiveExample`, `negativeExample` or `borderlineExample` where the KB can state it as a sentence, and otherwise to their `…ExampleComment` string siblings.

## represent the definition
*State a new term's definition as rules, not only in its comment*
**genlPrinciple:** OE over code over text
An inferentially inert defining rule is still better than text, because it is more precise. For new vocabulary:
- Consider its `seeAlso` and `termsRelated` partners.
- For every sentence of its comment, state the sentence as a fact or a rule where vaelii can. Use `set/inertRule` for a rule that must not fire. The comment keeps only what cannot be represented.
- Run `kb-integrity` over the new terms.

**Audit:** apply those three steps to every new term.

## state the comment
*Each declarative sentence in a comment is a candidate fact*
**genlPrinciple:** OE over code over text · **specPrinciple:** possessives are relations
Ask whether vaelii can state each declarative sentence of a comment as a fact or a rule. The comment can be on a term, a context, a rule or a test. If vaelii can, state it, and keep the sentence only as a gloss of the stated fact. A claim made only in a comment is neither checked nor readable by the KB, so the claim can go false without any query noticing. **represent the definition** asks this question of a new term's comment, and state the comment asks it of every comment.

**Audit:** list each declarative sentence a PR's comments add or change, with the fact that states it or the reason none can.

## possessives are relations
*"X's Y" asserts a relation between X and Y*
**genlPrinciple:** state the comment
Name the relation the possessive claims (made by, owned by, part of, about), and query the KB for the fact that states it. If the query comes back empty, state the fact, or rewrite the comment so it claims only what the KB states. A possessive leaves its relation unnamed, so the claim goes unexamined until a reviewer names the relation.

**Example:** a context `CxFeedImport` holds the facts an importer reads from a feed. Its comment says "the feed's cutoff", which claims that the feed produces the cutoff. The importer takes the cutoff as a parameter, and the KB states the cutoff in `CxFeedImport`. The comment says "`CxFeedImport`'s cutoff" instead, a possessive the KB states.

## implementation details out of comment
*Keep implementation details out of `comment`*
**genlPrinciple:** OE over code over text
A `comment` states what a term means (see **meaning, not name**). An implementation detail states how the engine or the KB text carries that meaning out: which prover answers a goal, whether a conclusion is stored, whether a rule runs forward, backward or inert, which code realizes a move. A comment that restates the term's own declaration ("declared transitive") is covered by **state it once**: the declaration already says it. A rewrite of the implementation can keep every promise the term makes and still make the detail false. Nothing in the KB checks a comment against the code, so the false detail stays in the comment.

An implementation detail in a comment also breaks factoring. The comment is the one place that states the term's meaning, and the detail ties that meaning to one implementation. A change to the implementation then edits the meaning's text, though the meaning has not changed. A sibling term that reuses the comment for another domain copies a detail its own implementation may not share.

Err on the side of removing an implementation detail: an implementation note goes stale just as the detail would, and nothing checks the note against the code either. A detail goes in `(implementationNote <term> "…")` where a reader of the term needs it and the code does not show it, such as a limit of the implementation. `implementationNote` is a sibling of `comment`, and no inference path reads it. The cost is a second place to look: a reader who wants the mechanism reads the term's implementation note or the code.

**Example:** `tangiblePartOf`'s comment says "A part of a part is a part." That sentence stays true however the engine answers a chain of parthood. The term's implementation note says that the transitive prover answers a chain of parthood at query time and stores no conclusion of it (abstract.txt). A forward rule that stored each conclusion would make the note's sentence false and keep the comment's sentence true.

**Audit:** for each sentence a PR adds to or changes in a `comment`, ask: "If the implementation were rewritten tomorrow and kept the term's promises, would this sentence still be true?" A sentence that stays true may stay in the `comment`. A sentence that goes false is deleted, or moved to an `implementationNote` if a reader of the term needs it.

## bank the decision
*If you think about something and decide not to do it, bank that decision*
When a modelling question is weighed and answered no, state the no in the KB as an explicit negation. A relation decided not transitive gets `(not (transitive R))`. The decision is then visible to the engine and to the next reviewer, and a later PR that would reverse it meets the stated decision instead of a silence. The negation belongs in the KB rather than in a code comment or a review thread, as **OE over code over text** has it. Absence is not negation: a missing `(transitive R)` says only that nobody stated it. So a `(not …)` is asserted only for a decision actually made, never to fill a gap.

**Audit:** for each property, edge or declaration a vocab PR weighed and declined, the KB states its negation. Behind each `(not …)` mark stands a decision someone made.

**Example:** `partOf` is not antisymmetric, since two coextensive regions stay two regions, so abstract.txt states `(not (anti_symmetric partOf))`. `anti_symmetric` is forced-monotonic, so that denial is believed while no `(anti_symmetric partOf)` is, and loses to one that is. core.txt's `(not (transitiveInArg orthogonal 1 genl))` is another.

## state the expected data first
*Before adding instance data, state which data the KB expects*
**genlPrinciple:** OE over code over text
After the vocabulary exists, and before instance data goes in, state the metaknowledge of which data the KB wants. The `…Specified` predicates are the place to start. A statement such as `(predAllSpecified runsOn seat)` records that every seat's host is wanted. With that statement in the KB, a one-off sweep becomes a knowledge-acquisition requirement that the `predAllSpecified` audit checks.

**Audit:** for a PR that adds a batch of instance facts, the PR also states which facts of that shape the KB expects, or says why no `…Specified` statement fits.
