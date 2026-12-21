# Belief projection: what an agent holds true

- **Covers:** `(believes Agent P)` — answered by proving `P` inside `Agent`'s own
  context rather than in the asker's, so agents may disagree without the KB
  contradicting itself. `modal_predicate` / `register-modal-predicate` open the same
  machinery to `knows` (not `desires` or `intends`; see below). The **opacity** of `P`: which party's
  equality merges may rewrite a term inside a belief.
- **Not here:** a modal *logic* — no K/T/4/5 schema, and a nested `(believes A (believes B P))`
  projects only where the marker is visible (see below); hypothetical worlds →
  [abduction.md](abduction.md).
  The de re reading of a belief, and any operator for a *group* of agents. Nor the *other*
  belief this engine has a word for: whether the KB itself holds a stored sentex true is
  the JTMS label, and it is [nmtms.md](nmtms.md). Nothing here moves it — an agent's
  beliefs are ordinary facts in the agent's context, believed on the ordinary terms.
- **Assumes:** context, `genlCx` visibility, the prover registry → [contexts.md](contexts.md),
  [glossary.md](glossary.md); the equality partition → [equality.md](equality.md).

Two agents can believe contradictory things without the KB being inconsistent — that is
what a context lattice is *for*, and the engine already has the lattice. What belief
projection adds is one convention and one prover over it: no new belief primitive, no
change to the JTMS, the taxonomy or the index.

```clojure
;; Alice's beliefs are ordinary facts in Alice's own context.
(v/assert kb '(flies Tweety) 'CxAgentAlice)

(v/ask? kb '(believes Alice (flies Tweety)) 'CxWell)   ; => true
(v/ask? kb '(believes Bob   (flies Tweety)) 'CxWell)   ; => false — not Bob's context
(v/ask? kb '(flies Tweety) 'CxWell)                    ; => false — base believes nothing
```

`(believes Alice (flies Tweety))` is `(flies Tweety)` asked in `CxAgentAlice`. The agent
symbol names the context by a fixed convention — `Alice` ↦ `CxAgentAlice`
(`vaelii.impl.modal`) — and a generated name passes exactly the checks a hand-written
context name does (`naming/context?`), so nothing downstream can tell a minted agent
context from any other. A variable in the proposition binds through the projection:
`(believes Alice (flies ?x))` answers `{?x Tweety}`.

## The prover

`BeliefProjectionProver` (in `vaelii.impl.provers`, in `default-provers`) recognizes a
modal goal and sub-queries the inner sentence in the agent's context. Four decisions:

- **Applicable** to a registered modal predicate, of arity 2, whose **agent argument is
  ground** and yields a legal context name, over a sentence-shaped proposition. An
  unbound agent — `(believes ?who P)` — is *not* claimed: that would mean "search every
  agent's context", a different and far costlier operation, so it is excluded and left to
  whatever else answers it.
- **Cost** `:compute` — a projection is a sub-query through the registry, not a lookup.
- **Completeness** 50 — it *augments*. `(believes A P)` may also be a plain stored fact,
  and `believes` is a real relation you may want to assert; the fact prover stays in play,
  and a stored belief and a projected one fold to one answer rather than double-counting.
- **Solve** proves `P` in the agent's context — the agent's, never the asker's, which is
  what keeps one agent's beliefs out of another's answers.

## The headline property: contradictory agents coexist

```clojure
(v/assert kb '(flies Tweety)       'CxAgentAlice)
(v/assert kb '(not (flies Tweety)) 'CxAgentBob)

(v/ask? kb '(believes Alice (flies Tweety))       'CxWell)  ; => true
(v/ask? kb '(believes Bob   (not (flies Tweety))) 'CxWell)  ; => true
(v/conflicts kb)       ; => []  — the two share no context, so no settle ever sees a clash
(v/contradictions kb)  ; => []
```

Alice's `CxAgentAlice` and Bob's `CxAgentBob` share no `genlCx` ancestor but CxUniverse,
so no context sees both the claim and its negation and no contradiction is raised. This is the property
no Datalog / SPARQL / DL rival can field, and it falls out of the lattice by construction
rather than being engineered here.

## Independence, and inheriting base

An agent context has **no `genlCx` edge** by default. It sees CxUniverse, as every
context does ([contexts.md](contexts.md#cxuniverse-is-the-implicit-root)), so the agent
reads the definitional layer: the types, the relation declarations and the upper rules.
Contingent facts belong in CxWell or below, which an agent context does not see, so an
agent who believes a falsehood does not contradict them. To let an agent see the
contingent facts too, add the edge yourself:

```clojure
(v/assert kb '(green Grass) 'CxWell)                     ; a contingent fact
(v/ask? kb '(believes Alice (green Grass)) 'CxWell)      ; => false — Alice has no edge
(v/assert kb '(genlCx CxAgentBob CxWell) 'CxUniverse)    ; Bob opts in
(v/ask? kb '(believes Bob (green Grass)) 'CxWell)        ; => true
```

A fact stated in CxUniverse reaches every agent context, and so can contradict what an
agent believes.

## Opacity: the proposition is a mention

An attitude is **opaque**. From *Oedipus believes he married Jocasta* and *Jocasta is his
mother* it does not follow that *Oedipus believes he married his mother* — that is the
whole of the tragedy, and it is what makes a belief different from an ordinary two-place
fact. So `P` in `(believes Agent P)` is a **mention**: a sentence named as syntax, not a
sentence the reader may normalize.

```clojure
(v/assert kb '(marriedTo Oedipus Jocasta) 'CxAgentOedipus)   ; what he believes
(v/assert kb '(sameAs Jocasta MotherOfOedipus) 'CxWell)      ; what the ASKER knows

(v/ask? kb '(believes Oedipus (marriedTo Oedipus Jocasta))         'CxWell) ; => true
(v/ask? kb '(believes Oedipus (marriedTo Oedipus MotherOfOedipus)) 'CxWell) ; => false
```

The merge is real and the asker holds it: asked *outside* the quotation, either spelling
normalizes to the class representative and the two are one question, exactly as
[equality.md](equality.md) describes. Inside it, nothing moves — the merges the asker
believes are not the ones the agent does.

**The agent's own merges do license the substitution**, and license it for that agent
alone. The projection runs the proposition in the agent's context, so it is normalized
there — the ordinary rule that the reader is what elects, applied to the reader a
projection actually has:

```clojure
(v/assert kb '(marriedTo Oedipus Jocasta)      'CxAgentOedipus)
(v/assert kb '(sameAs Jocasta MotherOfOedipus) 'CxAgentOedipus)   ; HE holds the identity
(v/assert kb '(marriedTo Creon Jocasta)        'CxAgentCreon)     ; Creon does not

(v/ask? kb '(believes Oedipus (marriedTo Oedipus MotherOfOedipus)) 'CxWell) ; => true
(v/ask? kb '(believes Oedipus (marriedTo Oedipus Jocasta))         'CxWell) ; => true
(v/ask? kb '(believes Creon   (marriedTo Creon  MotherOfOedipus))  'CxWell) ; => false
```

That is the *de dicto* reading: the substitution goes through exactly when the agent holds
the identity. The *de re* reading — "of his mother, Oedipus believes he married her",
true whoever holds the identity — is a different question and the projector does not
answer it.

### Where the barrier sits, and what it covers

Congruence opacity lives in the one walk both migration and query go through
(`res/representative-term`), not at the read entry point. That is what keeps the two in step: a
merge migrates a stored `(believes A P)` no more than it rewrites the question, so the
belief stays retrievable under the spelling it was asserted in rather than under one only
the merge produces. `res/without-retired` reads the same walk, so a quoted spelling is not
retired for a reader who never renamed it.

Three positions stay **transparent**, and each for a reason:

| Position | Rewritten by the asker's merges | Why |
|---|---|---|
| the agent — `(believes Oedipus …)` | **yes** | the asker refers with it; merge `Oedipus` and `KingOfThebes` and it is one agent under two names |
| a non-sentence argument — `(believes A Foo)` | **yes** | it names a term, not a proposition; the projector declines that shape too |
| an ungranted predicate — `(mutters A (…))` | **yes** | opacity is what the `modal_predicate` marker buys; without it this is an ordinary relation |

**The other sentence-holding forms are transparent, and none of them is a quotation.**
`(ist Ctx S)` routes an assertion into `Ctx` — `S` is asserted, so it is used rather than
named ([contexts.md](contexts.md)). An `exceptWhen` conjunct and an `unknown` are queries
the engine runs on the reader's behalf, and they are normalized at the context that runs
them ([exceptions.md](exceptions.md), [naf.md](naf.md)). In each the engine is the one
doing the believing, so the reader's merges are the right ones and congruence applies.
An attitude is the case where somebody else is.

A **`rewriteOf` spelling rename does** reach into the quotation, exactly as it reaches into
a quoting function's (`Quote`, `Quasiquote`) arguments: it retires a *name*, and both the belief and the question
follow it. A `sameAs` / `equals` identity merge does not. That is the same split
[equality.md](equality.md) opens with — three relations, one closure, and only one of them
is about spelling.

The marker is read **globally** here, where the projection reads it scoped. The two
questions differ: whether a belief *projects* is a policy of the context that granted the
marker, while whether an argument is a quotation is a fact about the sentence — and a
reader-scoped answer to the second would migrate a stored belief for one context while
holding it for another, after which neither could retrieve what the other had renamed.

Opacity here is **congruence** opacity. The oriented equational rewriting that runs after
it (the schematic `equals` of [equational.md](equational.md)) walks argument terms without
reading the marker, so a schematic equation normalizes inside a quoted position as it does
outside one.

NAT reification holds the proposition opaque as well, and reads the marker globally for
the same reason. A ground reifiable NAT inside the proposition stays as written through
the write path and the read entry points, so a stored `(believes A P)` keeps the
application, and a merge the asker sees folds neither the stored belief nor the question.
The projection reifies the proposition in the agent's context, under the merges that
context sees ([nat.md](nat.md#a-nat-resolves-under-the-readers-merges)). With
`(sameAs Apple Pomme)` in `CxWell` and `(likes Tom (FruitFn Apple))` in `CxAgentAnn`,
`(believes Ann (likes Tom (FruitFn Pomme)))` is false, and with the merge in `CxAgentAnn`
it is true.

## More than one modal predicate

Which predicates project is a KB property, not a hard-coded set. `believes` ships granted
in `CxUniverse`; `knows` is the same projection under a different predicate, and one
assertion away:

```clojure
(v/register-modal-predicate kb 'knows)   ; grants (modal_predicate knows) in CxUniverse
;; or scope the grant to one theory:
(v/register-modal-predicate kb 'knows 'CxPsychology)
```

`(modal_predicate P)` is read **scoped from the asking context**, exactly as
`abducible_predicate` is — so it is a *policy of the context that grants it*: one theory
may read `knows` modally while another, seeing the same predicate, does not. An
unregistered predicate is never projected, which is why the table is open but closed by
default.

`desires` and `intends` are not candidates. The projection proves `P` in the agent's own
context, and that context holds what the agent believes; a marked `desires` or `intends`
would answer every belief as a desire or an intention, and `core.txt` states
`(not (modal_predicate desires))`. `desires` is a relation between the agent and a
proposition, read in the context the query is asked in. Argument 1 is an `agent`, which takes a
tangible desirer such as a person and an intangible one such as an organization.

This scoping is also what governs **nested** belief. `(believes A (believes B P))` proves
`(believes B P)` in `A`'s context, and the inner `believes` projects only if the grant is
visible *there*. `CxAgentA` sees the shipped `believes` grant in CxUniverse, so a nested
`believes` projects through by default. A grant stated in a theory, `CxPsychology` above,
is invisible from `CxAgentA`, so the inner literal is read plainly and the nested query is
false. Give `A` a `genlCx` edge that reaches the grant and the nesting projects through. That is the whole of the nesting story: a consequence of where the marker
is visible, not a modal-logic schema.

## What is out of scope

It is **query-only**: the caller asserts an agent's beliefs into the agent
context directly, and the projector reads them back — consistent with how `unknown` /
`thereExists` are query-only operators. A belief that happens to match a base forward rule
fires it like any other fact, and a rule in CxUniverse places its conclusion in the agent
context.

Out of scope: assertion routing (asserting `(believes Alice P)` to store `P` in Alice's
context — a write that lands a *different* sentence elsewhere, for which no
retraction-symmetric form exists), agent-context lifecycle (garbage-collecting or merging
agent contexts), and modal logic proper. This is a projector, not a modal calculus.
