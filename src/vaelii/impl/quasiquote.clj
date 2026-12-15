;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.quasiquote
  "Quasiquotation — the metalinguistic constructor (mention-opacity: docs/argtypes.md).

  `(Quasiquote T)` builds the syntactic term `T` with each `(Unquote v)` hole replaced by
  `v`, and names the result *as syntax*: a mention.  A ground template reduces to
  `(Quote E)` and reifies to a mention constant; an open template stays structural until a
  firing grounds its holes.  The reducer turns on by the `(unreifiable_function
  Quasiquote)` mark (`ensure-quasiquote-functions`).  docs/inference.md, \"Quoted forms in
  unification\"."
  (:require [vaelii.impl.kb :as kb]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.wiring :as wiring]))

(def quasiquote-function
  "The reserved template-constructor functor, keyed on by name like `SkolemFn` — one of the
  engine's quoting functions (`sx/quoting-functors`)."
  sx/quasiquote-functor)

(def unquote-marker
  "The reserved hole marker: `(Unquote v)` inside a template splices `v` into the
  constructed expression.  Meaningful only inside a `Quasiquote` body."
  'Unquote)

(def quote-function
  "The reifiable quoting function a reduced template mentions its result through — one of
  the engine's quoting functions (`sx/quoting-functors`)."
  sx/quote-functor)

(defn any-quasiquote?
  "Presence check: is quasiquotation enabled — `(unreifiable_function Quasiquote)` declared?
  False ⇒ the reducer short-circuits.  The mark is read unscoped: the check asks whether the
  KB stores it."
  [kb]
  (tax/has-prop? (reasoning/taxonomy kb) :unreifiable quasiquote-function))

(defn ensure-quasiquote-functions
  "Enable quasiquotation as a unit — declare the two marks it needs, each only if absent:
  `Quote` reifiable and `Quasiquote` unreifiable.  The second is the mark `any-quasiquote?`
  reads, so this call is what turns the reducer on.  Idempotent, asserted without chaining
  or settling since it is pure metadata, as `skolem/ensure-skolem-function` is.  The marks
  are read unscoped: the question is whether the KB stores each one."
  [kb]
  (let [tax (reasoning/taxonomy kb)]
    (doseq [s (cond-> []
                (not (nat-read/reifiable-function? kb quote-function))
                (conj (list 'reifiable_function quote-function))
                (not (tax/has-prop? tax :unreifiable quasiquote-function))
                (conj (list 'unreifiable_function quasiquote-function)))]
      (wiring/assert-sentence kb s nat-read/universal-context {:strength :monotonic :chain? false}))))

(defn- unquote-form? [x]
  (and (seq? x) (= unquote-marker (first x)) (= 2 (count x))))

(defn quasiquote-form? [x]
  (and (seq? x) (= quasiquote-function (first x)) (= 2 (count x))))

(defn- strip-unquotes
  "The template body `t` with each `(Unquote v)` replaced by `v` — the constructed
  expression.  A `Quasiquote` nested inside is its own mention level and is left **whole**,
  its `Unquote`s untouched, and `reduce-term` holds it opaque there too: the two must agree,
  or a construction stored one way is queried another."
  [t]
  (cond
    (unquote-form? t)    (second t)
    (quasiquote-form? t) t
    (vector? t)          (mapv strip-unquotes t)
    (seq? t)             (apply list (map strip-unquotes t))
    :else                t))

(defn- reduce-term
  "Every **ground** `(Quasiquote T)` subterm of `term` replaced by `(reify-fn (Quote E))`,
  `E` its constructed expression.  An open template is left untouched: in a rule consequent
  it reduces at firing, once substitution grounds it."
  [kb term reify-fn]
  (cond
    (and (quasiquote-form? term) (sx/ground-term? term))
    (reify-fn (list quote-function (strip-unquotes (second term))))
    ;; a mention is opaque: a nested `Quasiquote` is literal syntax, not reduced here.  The
    ;; `(natFormula K E)` re-assert `mint-nat!` makes would otherwise re-run over `E` and
    ;; reduce a nested construction the write already fixed.
    (and (seq? term)
         (or (contains? res/nat-quoting-predicates (first term))
             (sx/quoting-functor? (first term))))
    term
    (vector? term) (mapv #(reduce-term kb % reify-fn) term)
    (seq? term)    (apply list (map #(reduce-term kb % reify-fn) term))
    :else          term))

(defn maybe-reduce
  "Strip ground `Quasiquote`s to their `(Quote E)` mention form on the write, derivation and
  read paths; the reify pass beside it reifies `(Quote E)`, so the spellings of one
  construction meet at one constant.  Structural: mints nothing itself, and a no-op unless
  quasiquotation is declared."
  [kb sentence]
  (if (any-quasiquote? kb)
    (reduce-term kb sentence identity)
    sentence))

(defn prepare-goal-for-read
  "Bring a `prove` / `query` / `ask` goal (a formula, or a vector of them = a conjunction)
  into the form the stored content is in, so a lookup can meet it: **reify** ground NATs to
  their existing constants, then **rewrite** terms to their equality-class representatives
  and schematic normal forms (`kb/rewrite-goal`).  A never-minted NAT reads as
  `nat/no-match`, except in a positive equation (`res/equation?`), which keeps it as written
  so the equality closure compares it by identity and congruence.

  The **top** goal is normalized, as `sentexes-matching`/`ask` normalize theirs; stored
  facts are already in normal form, so subgoals a rule expansion generates need no further
  rewriting.  `rewrite-goal` exempts `different` and a positive equation, and the congruence
  walk under it exempts a **mention** (docs/belief.md, Opacity).  Both exemptions hold on
  the stored side too, so the goal and the sentex still meet at one form.  Rewritten by the
  merges `context` sees.  Both `vaelii.core`'s read entry points and
  `vaelii.impl.predall`'s audit prepare a goal the same way through this one function."
  [kb goal context]
  (letfn [(read-nats [g] (if (res/equation? g)
                           (binding [nat-read/*withheld*  (nat-read/withheld-at kb context)
                                     nat-read/*sorted-by* (nat-read/sorted-by-at kb context)]
                             (nat-read/reify-existing kb g context))
                           (nat-read/maybe-reify-for-read kb g context)))
          (prep [g] (kb/rewrite-goal kb (read-nats (maybe-reduce kb g)) context))]
    (if (vector? goal) (mapv prep goal) (prep goal))))

(defn goal-alternatives
  "`goal` as the conjunctions a backward reader answers and merges (a sentence is a
  conjunction of one), each read through the correspondences `context` sees
  (`res/goal-alternatives`, docs/nat.md, The corresponding predicate).  A query context
  (`nm/query-context?`) passes nil, the variable context's reading."
  [kb goal context]
  (res/goal-alternatives kb (if (vector? goal) goal [goal]) nat-read/no-match
                         (when-not (nm/query-context? context) context)))

(defn prepare-conjunction-for-read
  "`goal` as the one conjunction a reader that merges no answers takes
  (`goal-alternatives`), each goal prepared as `prepare-goal-for-read` prepares it.
  Throws a `:shape` refusal when the goal reads through several declaration shapes."
  [kb goal context]
  (let [alts (goal-alternatives kb goal context)]
    (when (< 1 (count alts))
      (throw (ex-info (str "the goal's function applications read through " (count alts)
                           " correspondence declaration shapes, and this entry point merges no"
                           " answers; prove or query it: " (pr-str goal))
                      {:type :shape :goal goal :alternatives alts})))
    (prepare-goal-for-read kb (first alts) context)))

(defn ask-prepared
  "Answer `goal` through the prover registry in the one context `ctx`, the goal prepared
  as every read prepares it (`prepare-goal-for-read`).  This is `vaelii.core/ask`'s
  per-context step, and the whole of the read the `fluent` and `predall` audits run: they
  pass a concrete context, expand no rule, and the `genlCx` ancestor scoping is applied in
  the matching layer below."
  [kb goal ctx]
  (provers/ask kb (prepare-goal-for-read kb goal ctx) ctx))
