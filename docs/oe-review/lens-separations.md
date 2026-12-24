# oe-review lens: Separations

- **Covers:** the separations lens: disjoint, partition, covering, separating and orthogonal declarations, the questions it asks of a diff, and its regression cases.
- **Not here:** how a review runs, the finding format and the other lenses → [README.md](README.md). The principles in full → [oe-principles.md](../oe-principles.md) and [oe-defenses.md](../oe-defenses.md).
- **Assumes:** you know disjointness and covering from [taxonomy.md](../taxonomy.md).

- **Scope:** disjoint, partition, covering, separating and orthogonal declarations, and what a change to them does to the pairs the KB rules out.
- **Principles:** 10: P15, P24, P25, P30, D01, D03, D07, D11, Y5, Y6.
- **Input:** this file and the diff under review. [README.md](README.md) gives the run, the finding format and the coverage table.

## Principles

### P15: classify before you constrain

Source: [`docs/oe-principles.md` § classify before you constrain](../oe-principles.md#classify-before-you-constrain).

> *Classify before you constrain*
>
> **genlPrinciple:** strongest form
>
> When you're about to assert a constraint (especially `disjoint`), first check whether the types are classified as tightly as the truth allows. If a missing true genl would make the constraint derive, add the genl and drop the constraint.
> - One genl does the work of many disjoints, and keeps working as the KB grows.
> - It says *why* the separation holds.
>
> **Example:** a type X with only a social genl needs a hand-written `(disjoint X Y)`. If X also has a true physical genl P, and `(disjoint P Y)` holds upstream, the disjointness derives and the hand-written line is redundant. The gap is the missing genl, not the missing constraint.
>
> Classify before you constrain covers `genl` and the declarations like `genl`, `disjoint` among them. It loses to **no silent side effects** for `arg` and the declarations like `arg`: arg constraints are stated on every predicate of arity 2 and up, even where a better classification entails them.
>
> **Audit:** for every `disjoint` and every arg constraint, walk both terms up their genl chains. An explicit `disjoint` that a better classification entails is a smell. Where a better classification entails an arg constraint, add the missing genl and keep the arg constraint.

### P24: partition over disjoint

Source: [`docs/oe-principles.md` § partition over disjoint](../oe-principles.md#partition-over-disjoint).

> *Can `disjoint` be a `partition`?*
>
> **genlPrinciple:** strongest form
>
> A special case of **strongest form**. For every `(disjoint A B)`, look for a C whose members are exactly A ∪ B (plus any other pairwise-disjoint siblings). If the parts cover C, state `(partition C A B …)` and drop the disjoints it implies.

### P25: measure a removed separation

Source: [`docs/oe-principles.md` § measure a removed separation](../oe-principles.md#measure-a-removed-separation).

> *Measure a removed separation before shipping it*
>
> Removing or narrowing a `disjoint`, `partition` or `separating` changes what the KB rules out, often far below the pair it names: dropping `(disjoint organism artifact)` turned 320 pairs unknown, `dog × building` among them. Run `disjointness-audit` before and after, list the pairs that turn unknown, and restate at the tightest true level the ones that still hold (see **strongest form** and **classify before you constrain**). `disjointness-coverage-ratchet` fails a drop; lowering its floor names the pairs given up.
>
> **Audit:** the PR states the disjoint and unknown pair counts before and after, and names the lost pairs it does not restate.

### P30: what ends a member

Source: [`docs/oe-principles.md` § what ends a member](../oe-principles.md#what-ends-a-member).

> *Can one thing be both? Ask what ends a member of each*
>
> Before stating an `orthogonal` between two kinds, or removing a `disjoint` between them, ask what ends a member of each. An organism ends at death; an artifact survives breakage as a defective one (a sunk ship is still a ship). Kinds whose members persist under incompatible conditions share no instance. A case that seems to be both is one kind plus a relation: an engineered bacterium is an organism with an `engineeredBy`, and a bamboo fence is a plant in a role. Being made on purpose doesn't change what a thing is. (Symons, "The Individuality of Artifacts and Organisms", 2010; OntoClean's incompatible identity criteria.)
>
> **Audit:** every `orthogonal` between kinds names a witness and says what ends it under each kind.

### D01: defence: Mass and location are two axes, not one

Source: [`docs/oe-defenses.md` § Mass and location are two axes, not one](../oe-defenses.md#mass-and-location-are-two-axes-not-one).

> **Alternative:** `intangible` means "has no mass", and everything without mass is one kind.
>
> **Instead:** `thing` is partitioned three ways, each on its own axis: `(partition thing tangible intangible)` by mass, `(partition thing spatial aspatial)` by location in space, and `(partition thing temporal atemporal)` by location in time. `nowhere_never` names what is aspatial and atemporal.
>
> **Why:** mass and location come apart. A region of space has a location and no mass. A line such as y=x is placed in a space and has no mass. A number has neither. With one axis, "massless" sweeps a region together with a number, and every rule about located things has to exclude the massless ones by hand. With three axes, each rule names the axis it is about, and the disjointness audit reads the pairs between axes as overlapping.

### D03: defence: `orthogonal` for axes that cut across each other

Source: [`docs/oe-defenses.md` § `orthogonal` for axes that cut across each other](../oe-defenses.md#orthogonal-for-axes-that-cut-across-each-other).

> **Alternative:** relate cross-cutting types with `disjoint` or `separating`, or leave their relationship unstated.
>
> **Instead:** `(orthogonal A B)` states that A and B overlap and neither subsumes the other, for example `made` and `biological`.
>
> **Why:** the types on different axes are neither disjoint nor nested. A bred animal is made and biological. Left unstated, every such pair reads `:unknown` in the disjointness audit, which hides the pairs that are open questions among hundreds that are settled. Stating them disjoint would be false. `orthogonal` records the settled overlap, so the audit's unknowns are the real open questions. An `orthogonal` is not inherited along `genl` ([taxonomy.md](../taxonomy.md#disjointness)), so `abstract.txt` states each overlapping pair below `(orthogonal biological made)` as its own sentence, such as `(orthogonal organism made)` for a cloned sheep and `(orthogonal body_part natural)` for a heart.

### D07: defence: Food and body part overlap

Source: [`docs/oe-defenses.md` § Food and body part overlap](../oe-defenses.md#food-and-body-part-overlap).

> **Alternative:** `(disjoint food body_part)`: something eaten is not a part an organism grew.
>
> **Instead:** `abstract.txt` states `(orthogonal food body_part)`.
>
> **Why:** a leg of lamb and a chicken wing are each a body part and food at once. A `disjoint` over the pair places a clash for every such membership. A KB that needs the two kept apart for its own purpose states a separation over narrower kinds of its own.

### D11: defence: `empty` and `nonempty` partition `unary_predicate`

Source: [`docs/oe-defenses.md` § `empty` and `nonempty` partition `unary_predicate`](../oe-defenses.md#empty-and-nonempty-partition-unary_predicate).

> **Alternative:** leave it implicit that a type below two disjoint types has no members.
>
> **Instead:** `(partition unary_predicate empty nonempty)`, carried down and up `genl`. A type below two disjoint types is concluded `empty`, and the disjointness audit does not treat a shared subtype as evidence of overlap unless the subtype is known to be `nonempty`.
>
> **Why:** `(disjoint c c)` holds exactly when c is empty, so an empty type is disjoint from everything, itself included. Left implicit, an empty shared subtype would be counted as an overlap witness and the audit would report two disjoint types as overlapping. Naming emptiness makes that case explicit, so the audit can ask for a witness that something is actually there.

### Y5: taxonomy.md: Disjointness (sibling_disjoint, orthogonal, exceptions, the audit)

Source: [`docs/taxonomy.md` § Disjointness](../taxonomy.md#disjointness).

> `(orthogonal X Y)` — states three things together: `X` and `Y` are not disjoint, `X` is
>   not a `genl` of `Y`, and `Y` is not a `genl` of `X`. It does not say that anything is an
>   instance of both, and it exempts the pair from no separation. Symmetric, so
>   `(orthogonal Y X)` is the same sentex. It derives nothing — no
>   shared instance is minted for it — and fills no taxonomy cache. It is not inherited
>   along `genl`: two overlapping types can have subtypes that share no instance, so
>   `(orthogonal X Y)` says nothing of a subtype of `X` or `Y`, and a KB states each
>   overlapping pair it means.

> The `:unknown` pairs are the candidates
> for a missing `disjoint` or `orthogonal` declaration. No subsumption relates them, no
> declaration separates them, and neither a declaration, a shared instance nor a shared
> subtype shows they can overlap. The modeller decides which they are.

### Y6: taxonomy.md: Covering: a whole and the parts named against it; the three partitions of `thing`

Source: [`docs/taxonomy.md` § Covering: a whole and the parts named against it](../taxonomy.md#covering-a-whole-and-the-parts-named-against-it).

> Nothing fires on absence. `(W X)` with no part known stays unknown — the cover invents no
> membership, picks no part, and reports no violation. A ruled-out part must be **known
> not**: a believed `(not (Part X))`, never a `(Part X)` that merely cannot be proved.

## Questions for the diff

1. For each new `disjoint`, walk both types up their `genl` chains. A missing true `genl` that would make the disjoint derive is the finding: add the `genl` and drop the disjoint.
2. For each `(disjoint A B)`, look for a whole C whose members are exactly A ∪ B, plus any other pairwise-disjoint siblings. If the parts cover C, the form is a `partition`.
3. For each removed or narrowed `disjoint`, `partition` or `separating`, check that the PR states the disjoint and unknown pair counts before and after (`disjointness-audit`), and names each lost pair it does not restate.
4. For each disjointness audit in the change description, check that it lists the top 5 unknown pairs with a proposed decision for each.
5. For each new `orthogonal`, and each removed `disjoint` between kinds, check for a named witness and a statement of what ends a member under each kind.
6. An `orthogonal` is not inherited along `genl`. For each overlapping subtype pair the diff relies on, check that the pair is stated.
7. For each `covering`, `separating` or `partition`, check that the whole and the parts are types, that a ruled-out part is a believed `(not (Part X))`, and that the part edges are not also written by hand.
8. For each `siblingDisjointException`, check that it exempts the pair from a mark and not from a stated `disjoint`.

## A finding contains

Every finding carries the README's fields: lens, principle row, term, sentence with file and line, evidence, fix and kind.
In this lens, the evidence is the pair in question and one of: the `genl` that derives the disjoint; a shared instance that refutes a separation; the lost pairs the PR does not count; the missing witness.

## Regression cases

The lens flags each Flag form and passes each Pass form.

### SP1: a removed separation with no measurement

Flag: a diff that deletes

```clojure
(disjoint organism artifact)
```

with no pair counts in the change description. The removal turned 320 pairs unknown, `dog × building` among them.

Pass: the same deletion, with the disjoint and unknown pair counts before and after, and the pairs that still hold restated at the tightest true level.

### SP2: an orthogonal with no witness

Flag:

```clojure
(orthogonal food body_part)
```

with no comment.

Pass: the same sentence, with a comment naming a chicken wing as a member of both kinds and stating what ends a member of each.
