# Public API (`vaelii.core`)

- **Covers:** every function on `vaelii.core`, what it takes and returns, and which query
  function to reach for.
- **Not here:** the CLI and daemon that call this API from outside the process →
  [operations.md](operations.md); the naming invariants `assert` enforces →
  [naming.md](naming.md).
- **Assumes:** sentex, handle, context, strength → [glossary.md](glossary.md).

`vaelii.core` is the engine's whole API. Five thin entry points are public beside it —
`vaelii.client`, `vaelii.starter`, `vaelii.web`, `vaelii.serve`, `vaelii.cli` — and
those six namespaces are the compatibility boundary. Everything else is private and free
to change: the engine internals and the ontology content under `vaelii.impl.*`, the
servers, CLI and loaders under `vaelii.host.*`, and the two applications over
this API, `vaelii.koinii.*` and the browser (`vaelii.browser.*`). Koinii's surface is
frozen apart from this API, in a golden of its own ([koinii.md](koinii.md)). Tests
reach into `impl` freely, which is what unit tests are for; nothing outside this repo
should. The file map is [namespaces.md](namespaces.md). Entry points are `lein run` (→
`vaelii.core`) and `lein run -m vaelii.web`.

```clojure
(def kb (open-kb {}))                         ; or {:space 15}
                                              ; :backend names a <records>-<index> pair —
                                              ; :memory :memory-dense :memory-columnar
                                              ; :disk-memory :disk-dense :disk-columnar
                                              ; :disk-snapshot :disk-log :sqlite :pg-memory
                                              ; :pg-disk-log :pg-snapshot — or
                                              ; :records / :index override a half of one
                                              ; (docs/storage.md)
                                              ; :sqlite and :pg records come from Apache-2.0
                                              ; siblings, resolved lazily, so the engine loads
                                              ; no JDBC driver unless one is named; :pg is a
                                              ; next.jdbc db-spec or a JDBC URL string and is
                                              ; required, since nothing derives a server
                                              ; :dir is the directory for :disk / :sqlite, and
                                              ; for :pg-disk-log, whose durable index is files on
                                              ; this host describing records on a server
                                              ; :naming is this KB's entry-point naming
                                              ; policy (docs/naming.md)
                                              ; :recover? is :trust / :auto (or true) /
                                              ; :background / :warn / false — :trust is the
                                              ; default and keeps a stored image an earlier
                                              ; build wrote, :auto declines it and recovers,
                                              ; :background installs a stored image and
                                              ; rebuilds belief behind it (docs/storage.md);
                                              ; anything else is refused (:unknown-option),
                                              ; since a value read as :warn hands back an
                                              ; empty TMS over a store that is not empty
                                              ; (docs/storage.md)
(fork kb opts?)                                ; a private writable KB over this one's stores,
                                               ; frozen: reads fall through, writes stay in the
                                               ; fork, the base is never written (docs/overlay.md)
(assert kb sentence context opts)              ; premise: check + store + index + chain + settle -> handle,
                                               ; or the VECTOR of them when the rule
                                               ; polycanonicalized (docs/canonicalization.md)
                                               ; opts: {:strength :monotonic|:default :chain? bool :max-depth n}
                                               ; `assert-opt-keys` is the key set; a key off it is refused
                                               ; :max-ms / :stop? / :max-derivations reached refuse it
                                               ; (:interrupted), rolled back (inference.md, "Stopping a run")
(try-assert kb sentence context opts)          ; `assert`, refusing a write that would open a
                                               ; definitional clash (`:definitional-clash`);
                                               ; depends on arrival order ("Refusing a clash")
(assert-rule kb antecedents consequent context opts)  ; opts as `assert` (:direction included)
                                               ; (:forward | :backward | :inert | :both, default :backward;
                                               ; a generator defaults :forward) — the programmatic
                                               ; spelling of a set/*Rule wrapper
(assert-inert kb sentence context)              ; stored, indexed and durable, but NOT a premise:
                                                ; never believed, never chained, never scanned for
                                                ; contradictions — a recorded truth value
                                                ; (docs/solving.md).  Drop it with `retract!`.
                                                ; A rule is refused (`:not-indexable`): nothing
                                                ; would index it, so nothing could fire it.
                                                ; The other inertness is `set/inertRule` — a
                                                ; believed, indexed rule that fires neither way
(with-deferred-settle kb & body)                ; run a batch, settle belief ONCE at the end
(assert-many kb sentences context opts)         ; the collection form -> vector of handles;
                                                ; :interrupted keeps the sentences before it (:stored)
(bulk-assert-facts! kb facts context opts?)     ; a trusted corpus's ground facts on the fast path:
                                                ; no per-fact checks, no dedup, no provenance, no
                                                ; chaining, one settle.  The caller owns the two
                                                ; preconditions — well-formed, pairwise-distinct.
                                                ; `:on-progress` reports the load's facts/sec
(record-arg-types kb)                           ; after a bulk or dump load: record the
                                                ; argument-type derivations it skipped, once
(record-arg-types! kb opts?)                    ; the same pass, stoppable and resumable: a
                                                ; budget per fact (:budget-ms, 2000), :stop?,
                                                ; :on-progress, :resume?, :retry-deferred?
                                                ; -> {:done :total :deferred :stopped :complete? …}
(arg-types-owed kb)                             ; what that pass still owes -> nil | {:facts :total
                                                ;  :swept? :deferred} (docs/argtypes.md, "The
                                                ; pass over a stored KB")
(request-stop! kb)                              ; stop a running record-arg-types! at its next
                                                ; fact boundary, from any thread -> bool
(owed-releases kb)                              ; the withheld-mint releases a bulk load or an
                                                ; open left undrawn -> n
(release-withheld! kb)                          ; draw them, chain, settle -> {:terms :released :ms}
                                                ; (docs/argtypes.md, "Nothing records a withheld mint")
(edit! kb {:add [[sentence context opts?] ...] :remove [handle ...]} opts?) ; add-then-remove, one settle;
                                                ; opts :max-ms / :stop? bound the adds and the
                                                ; removals' release, settled first (`edit-opt-keys`)
(replace-facts! kb context facts opts?)         ; context's ground literal premises become `facts`, in one
                                                ; edit! -> {:added n :removed n :edit <edit!'s result>}
(rename-terms! kb {old new …} opts?)            ; restate every premise using `old` under `new`, retract
                                                ; the original, in one edit! -> {:restated n :retracted n
                                                ; :handles {old-handle new-handle} :edit e}
(merge-terms! kb {from into …} opts?)           ; the same onto a stored term
(copy-terms kb {from to …} opts?)               ; the restatement alone, retracting nothing
(remove-terms! kb [term …] opts?)               ; retract every premise using a term
(rename-term! kb old new opts?)                 ; one term; likewise merge-term!, copy-term, remove-term!
(check-term-edit kb op mapping)                 ; what a term operation refuses -> [] or [{:type :term :message}]
(term-edit-plan kb op mapping)                  ; the edit! batch it runs -> {:batch {:add [...] :remove [...]} :restates [...]}
(check kb sentence context opts)                ; would assert succeed? -> [] or [{:type :message …}]
(check-edit kb {:add […] :remove […]})          ; the same over an edit batch, each problem naming its entry
(preview kb {:add […] :remove […]} opts)        ; what the batch would BELIEVE -> the diff, then rolled back
(edit-with-consequences! kb batch opts?)        ; `edit!`, plus what it turned out to mean — the same diff, after
(watch kb f)                                    ; call `f` with that same diff whenever belief moves -> token
(watch kb goal context f)                       ; ...only for what `goal` answers, entries + :bindings
(unwatch kb token) / (watchers kb)              ; drop one -> bool / what is registered, without the fns
(forward-chain kb opts)                         ; {:derived n :truncated? bool}, + :term-cut n;
                                                ; :max-ms/:stop?/:max-derivations reached throw
                                                ; :interrupted with :bound and roll back;
                                                ; {:on-stop :keep} keeps what was placed and
                                                ; returns :bound; a :max-depth cut returns
                                                ; :truncated? true with no :bound
default-chain-opts                              ; the bounds a chain run takes when opts omit them —
                                                ; max-term-depth 8 (term-building recursion) alone;
                                                ; max-derivations and max-depth have none
(conflicts kb [opts])                           ; irreducible clashes among known-true content —
                                               ; same entry shape as contradictions; both sides stay believed;
                                               ; :grounds names the declarations a clash is convicted through;
                                               ; {:grounds? false} leaves it off, a taxonomy walk an entry saved;
                                               ; {:defeats? true} adds each decided nogood as a defeat report
                                               ; (:verdict :defeat, :loser, :winners, :placed-in; nmtms.md)
(contradictions kb)                            ; coexisting pairs at :default — represented dilemmas:
                                               ; a rebuttal (P/not-P), a definitional clash
                                               ; (:kind :disjoint|:functional|:asymmetric
                                               ;  |:anti-transitive|:negates), or a stored claim against a
                                               ; known-true claim reached by argument preservation
                                               ; (:kind :inherited, which adds an :inherited map —
                                               ;  {:sentence :context :claim handle :via [handle …]} —
                                               ;  naming the claim nobody stored, docs/inherit.md)
                                               ; both lists are ordered by CONTENT, entries and sides
                                               ; alike, so (first (contradictions kb)) is stable
(contradictions kb context [opts])             ; the pairs standing for ONE reader: it sees a
                                               ; placed (contradicts …), believes every member,
                                               ; and reads their classes as a tie; a pair its
                                               ; placements decided differently
                                               ; (:vantages {context handle}) is a dilemma only
                                               ; for a reader seeing two of those placements
                                               ; (docs/nmtms.md, "Vantages that disagree");
                                               ; a nil context is the KB-wide reading, and
                                               ; {:grounds? false} leaves :grounds off as for conflicts
(settle-stats kb) / (reset-settle-stats! kb)     ; the exceptWhen fixpoint's iteration instrumentation
(chain-stats kb)                               ; {:runs n :last {:derived n :truncated? bool}} — a capped run is visible
(chain-report kb)                              ; the per-rule breakdown behind chain-stats: per forward rule
                                               ; {:rule :sentence :believed? :placed :void :refused
                                               ; :refusals :status} — :fires / :blocked (with the
                                               ; reason) / :silent.  O(rules), off the ledger
(violations kb) / (clear-violations! kb)         ; accumulating ledger of dropped derived conclusions (tagged with the run, capped),
                                                ; then the :forced-conclusion entries read off the stored void firings
                                                ; and the :inert-argument / :inert-rule entries read off the held sentexes,
                                                ; and the :not-stratified drops read off the refusal record
(filed-violations kb)                           ; the ledger alone, a deref: none of the entries read off stored state
(kb-quality kb opts)                            ; the seven readings about the *knowledge* —
                                                ; {:rules :extents :chains :taxonomy :declarations
                                                ;  :subsumption :clashes}, opts :limit /
                                                ; :on-progress (which may throw to cancel).
                                                ; :subsumption names the rules another rule already
                                                ; covers, :clashes the rule pairs that would
                                                ; contradict each other if both fired. :taxonomy,
                                                ; :declarations and :clashes count kb-integrity's
                                                ; :taxonomy-island, :stranded-declaration and
                                                ; rule-clash findings over the whole KB
(quality-report quality)                        ; that map as Markdown; takes the map, not the KB
(caches kb)                                     ; what the *process* holds beside the stores: one row per
                                                ; cache — :entries :limit :unit :hits :misses :hit-rate,
                                                ; :scope for what the entries count and :counters for what
                                                ; the rates do (they differ), :note for what retires one,
                                                ; :error where a row's own read threw. O(1) per row, so it
                                                ; can be polled
(clear-caches kb)                               ; drop the derived ones and say what went. Bare, not `!`:
                                                ; every entry is derived and no belief moves, which is what
                                                ; makes it a measuring instrument. Scoped to `kb`: no other
                                                ; KB loses an entry or a belief. {:counters? true} is the one
                                                ; thing that reaches wider — it zeroes the :process hit/miss
                                                ; rates every KB in the JVM reports, and names what it
                                                ; touched under :counters-reset
(install-memory-guard! {:kbs thunk})            ; attach the GC listener that shrinks the caches over
                                                ; the old-generation high mark and grows them back
                                                ; under the low one; :kbs answers the live KBs whose
                                                ; per-KB caches it trims.  Idempotent
(exposed-clashes kb)                            ; the standing cross-context disjointness clashes, asked
                                                ; of the whole KB — settle files what a change newly
                                                ; exposes, this answers what the KB holds now
(specified-violations kb pred indep ctx)        ; audit one binary predAllSpecified declaration, always
                                                ; carrying a :status — {:status :audited :violations #{…}},
                                                ; the instances of `indep` with no DETERMINATE filler
                                                ; satisfying pred's own slot contract, or {:status :gap …}
                                                ; when pred has no visible slot typing. Discriminate on
                                                ; :status, not key presence: (:violations gap) is nil,
                                                ; which empty? and seq report as a clean audit. Pass
                                                ; :first as a fifth argument for the predSpecifiedAll twin.
                                                ; Reads only, nothing filed; a skolem filler is
                                                ; indeterminate and an author-written Exists placeholder is
                                                ; not (docs/predall.md)
(all-specified-violations kb ctx)               ; every such declaration visible in ctx, audited at once —
                                                ; {[functor pred indep] result…}, the ones that hold
                                                ; omitted and the gaps never, so an empty map is a clean
                                                ; sweep. A legacy-ternary gap keys by its whole stale
                                                ; tuple [functor pred a b], displacing nothing. Each
                                                ; Exists declaration is audited too, keyed by its tuple
(exists-violations kb declaration ctx)          ; audit one Exists declaration, e.g.
                                                ; '(predAllExists owns person dog): {:status :audited
                                                ; :violations #{…}}, the members of the universal
                                                ; collection (or the fixed term) with no believed tuple
                                                ; to a member of the filler collection or to the cell's
                                                ; placeholder. An indeterminate member is a filler.
                                                ; Reads only, nothing filed (docs/predall.md)
(kb-integrity kb candidate-terms ctx)
(kb-integrity kb candidate-terms ctx opts)       ; the bounded checkpoint sweep: the complete specified
                                                ; audit above, every visible (typeAllSpecified
                                                ; classifier indep) requirement, each instance of indep
                                                ; with no believed membership in a member of classifier,
                                                ; every functionCorrespondingPredicate pair whose function
                                                ; and predicate are believed of different rigidity kinds,
                                                ; query-only definition clashes over an
                                                ; explicit finite set of ground terms, every visible
                                                ; predicate genl edge whose spec declares an arg type its
                                                ; genl's constraint does not subsume, every candidate
                                                ; term declared unary_predicate with no genl path to
                                                ; thing, a suggested (genl X P) for every candidate
                                                ; type a visible cover forces under P that the closure
                                                ; misses, and every visible orthogonal declaration
                                                ; (orthogonal a b), or a siblingDisjointException,
                                                ; over a pair a stated separation divides, the suggested
                                                ; declaration for every stored rule that a declaration the
                                                ; engine implements states, every genl node with no
                                                ; declared arity, every genl edge whose spec admits a
                                                ; length its genl does not, every argument declaration naming a
                                                ; position its predicate lacks, and every live rule pair
                                                ; whose conclusions would contradict if both fired, plus three
                                                ; review-only smells: sibling types sharing one direct
                                                ; genl set, stated genl/disjoint edges that derive
                                                ; without themselves, and disjoint pairs a known cover
                                                ; exhausts (a candidate partition), and for review every
                                                ; declared argument position no arg-type declaration
                                                ; types, every sibling pair nothing decides, every
                                                ; binary predicate no relation property decides,
                                                ; every edged type off the taxonomy's root, and
                                                ; every rule clash an inert rule or an exception
                                                ; accounts for. Returns
                                                ; {:status :audited :candidate-count n}
                                                ; when clean, or :status :gap plus any of the sparse
                                                ; categories :all-specified-violations,
                                                ; :type-specified-violations,
                                                ; :rigidity-correspondence,
                                                ; :definition-inconsistencies, :genl-arg-widening,
                                                ; :not-under-thing, :implicit-genl,
                                                ; :implicit-arity-class, :undeclared-term,
                                                ; :orthogonal-over-separation, :rule-macro,
                                                ; :undeclared-arity, :genl-arity-mismatch,
                                                ; :uncorresponded-function, :stranded-declaration,
                                                ; :rule-clash, :twin-genls, :derivable-stated-edge,
                                                ; :disjoint-could-be-partition, :missing-arg,
                                                ; :open-sibling-pair,
                                                ; :undecided-relation-property,
                                                ; :taxonomy-island, :rule-clash-review and
                                                ; :rule-macro-review. opts may bound :max-work,
                                                ; :max-ms and :max-results, and :categories names the
                                                ; passes to run. The nine review-only passes run only
                                                ; when :categories names them; exhaustion is :truncated,
                                                ; never :audited. Work/time check between opaque callbacks
                                                ; and result pulls (one callback/chunk may overrun);
                                                ; :max-results absolutely caps returned findings.
                                                ; The opts map is optional. Reads only
                                                ; (docs/integrity.md)
(last-program kb)                              ; the last edge Program solved — the tie, before belief erased it
(set-solver kb :asp)                           ; the real answer-set backend, by name (:stub is the default)
(set-solver kb solver)                         ; or any vaelii.impl.types.solve/Solver value
;; The context argument on the seven reads below — sentexes-matching, query, prove, ask
;; and the ? variants of the last three — takes a real Cx… context, a ?var, or one
;; of the three QUERY CONTEXTS — names for a way of reading rather than a place
;; (docs/contexts.md).  Nothing is asserted into one and no genlCx edge may name one.
;;   CxEverything  every stored sentex, belief IGNORED — a syntactic read of the store
;;   CxInference   only what one reader's genlCx ancestor set sees over the WHOLE derivation,
;;                 that reader bound to ?ctx in the answer.  A variable context reads
;;                 the same way, so neither joins two facts no one context sees
;;   CxNothing     no fact at all: whatever the provers alone can compute
;; A VARIABLE context (?ctx, the default of every short arity, or any name) is the same
;; joint reading as CxInference — the witness is unified into that variable instead of
;; arriving as :context.  So the default read requires one reader to see the whole
;; derivation; the union is CxEverything.
;; Exception: a goal whose every literal is computed (different / evaluate / unknown)
;; names no context, so it is read whole-KB with no witness — a fanned (unknown X) would
;; be satisfied by the most ignorant reader in the KB.  A mixed goal needs no exception.
;; An entry point that does not resolve one refuses it (:unsupported-context) rather than
;; answering empty.
(sentexes-matching kb sentence context)        ; believed literal match (context defaults to ?ctx)
(query kb goal context opts)                   ; THE PUBLIC ENTRY POINT -> solutions.  No :max-depth and it
(query? kb goal context opts)                  ; expands no rule; a :max-depth and it is the node
                                               ; engine, bounded at that many rule rewrites.  There
                                               ; is no default depth — name the smallest that works
                                               ; goal = a sentence, or a VECTOR of them, at any depth
                                               ; opts: {:max-depth n :max-ms n :proof? true} + the node
                                               ; engine's :strategy :portfolio? :auto? :racers — the whole
                                               ; key set is `query-opt-keys`; a key off it is refused.
                                               ; Reaching :max-ms is `:budget-exhausted`
                                               ; query? stops the search at the first answer
(query-status kb goal context opts)            ; query's answers PLUS a report -> {:answers :count :status
                                               ; :truncated? :unenumerated :unenumerated-in-guards :depth
                                               ; :time-to-first-answer-ms
                                               ; :total-time-ms :stats}.  :truncated? tells a too-shallow
                                               ; :max-depth (the bound cut a rewrite) from a genuinely empty
                                               ; answer; it is conservative (a cyclic set is truncated at
                                               ; every depth).  :unenumerated names each transitive P a
                                               ; (P ?x ?y) goal answered by its extent, not its closure;
                                               ; :status is :complete, :truncated, :incomplete, or
                                               ; :timeout when :max-ms passed first.
                                               ; One concrete context — a fanned context is refused
(prove kb goal context opts)                   ; recur DFS backward chaining -> [solutions].  With no
                                               ; opts the UNBOUNDED one: terminates on the data,
                                               ; facts+rules
                                               ; goal = a sentence, or a VECTOR of them = a
                                               ; conjunctive query (shared vars join; cost-ordered)
                                               ; opts: `prove-opt-keys` — {:max-ms n :max-depth n
                                               ; :refuse-depth-cut? bool}.  :max-depth PRUNES (the
                                               ; answer is complete for that depth); :max-ms
                                               ; SUSPENDS, and a deadline reached is
                                               ; `:budget-exhausted`, never a short answer, as is a
                                               ; depth cut under :refuse-depth-cut?
(provable? kb goal context opts)               ; boolean (same single-or-vector goal, same opts).
                                               ; Stops at the first solution; an exhausted :max-ms
                                               ; is `:budget-exhausted`, never `false`
(ask kb goal context opts)                     ; the prover registry -> solutions / boolean.  Expands
(ask? kb goal context opts)                    ; NO rule, so it opens no proof search
                                               ; opts: `ask-opt-keys` — {:max-ms n} and nothing else,
                                               ; there being no rule expansion to bound.  Naming one
                                               ; realizes the stream under it and refuses on the
                                               ; deadline; `ask-within` hands the prefix back instead
(ask-within kb goal context budget)             ; anytime ask: bound {:max-ms :max-results :max-cost}
(prove-within kb goal context budget)           ; anytime prove: bound {:max-ms :max-results :max-depth
                                                ;   :max-term-growth} — the last a termination guard, so
                                                ;   leaving it out keeps the shipped ceiling
                                               ; both -> {:results :status :count :elapsed-ms :resume
                                               ; :unenumerated :unenumerated-in-guards}; :status is
                                               ; :complete, :incomplete, :timeout or :capped
(resume partial budget)                        ; continue a :timeout/:capped partial result
(abduce kb goal context opts)                   ; what would have to be true for the goal to follow:
                                               ; hypotheses minted as :default premises in a scratch
                                               ; context -> {:solutions :hypotheses :refused
                                               ; :context :status}.  Torn down before it returns
                                               ; unless {:keep? true}; only (abducible_predicate P)
                                               ; makes a predicate assumable (docs/abduction.md)
(abduce-discard! kb result)                     ; discard a kept abduction's context and everything in it
(query-plan kb goal context)                    ; a sentence -> applicable provers: est-bindings + cost
                                               ; tier + completeness.  A VECTOR -> the join plan: the
                                               ; conjuncts in the order they run, each with :est-matches
                                               ; (the sound bound) :est-rows :est-prefix :block and why
                                               ; it sits there (docs/inference.md)
(search-tree kb goal context {:max-depth n})    ; the run that plan predicts: the search TREE as data
                                               ; -> {:goals :context :strategy :status :bounded? :answers
                                               ; :nodes :stats :unenumerated :unenumerated-in-guards}, every node
                                               ; the frontier reached with its itemized estimate and the
                                               ; rewrite that produced it.  Needs a depth; bounded by a
                                               ; node budget + :max-ms (docs/inference.md, docs/web.md)
                                               ; opts: `search-tree-opt-keys` — :max-depth :strategy
                                               ; :node-budget :max-ms, and nothing else
(compare-tacticians kb goal context {:max-depth n}) ; the same goal under each tactician -> one row per
                                               ; ordering: its tree-stats, wall-clock :ms, :status,
                                               ; :unenumerated and :answers SET.  Every complete tactician returns the same set —
                                               ; the rows let you verify it, not trust it
                                               ; opts: `compare-tacticians-opt-keys` — the same three
                                               ; bounds + :tacticians, and NOT :strategy (set per row);
                                               ; :max-ms is one deadline for every row
(add-prover kb prover)                         ; register a custom prover
(prover {:applicable? f :solve f})             ; a prover built from fns of [kb goal context], for
                                               ; add-prover.  :solve-with-support in place of :solve,
                                               ; with :support-functors and :support-sources, names the
                                               ; handles each answer was read from, so a forward
                                               ; firing on it goes when they do.  :est-bindings :cost
                                               ; :completeness, a constant or a fn (docs/inference.md)
(add-evaluatable kb pred f opts)               ; wrap a plain fn as a computed predicate -> kb.
                                               ; A check (all args ground, truthy holds) or, with
                                               ; {:result :first|:last|n}, a value bound into that
                                               ; slot.  A fn value, never eval of data
                                               ; (docs/inference.md)
(register-modal-predicate kb pred [context])    ; grant `pred` belief-style projection:
                                               ; `(pred agent sentence)` is answered by proving
                                               ; `sentence` in the agent's context, as `believes`
                                               ; is.  A convenience over asserting
                                               ; `(modal_predicate pred)`, so the grant follows
                                               ; retraction and is scoped by the context holding
                                               ; it — `CxUniverse` by default (docs/belief.md) -> kb
(add-reasoner kb :allen :rcc8)                 ; register shipped ones by name, recorded in the
                                               ;   store an open is held to (docs/storage.md) -> kb
(reasoners)                                    ; the list: the six algebras + :duration :metric-time
                                               ;   :sign :calendar :includes-instant
                                               ;   :tightest-start-bound, and
                                               ;   :brave-cautious, the ASP dilemma reader
                                               ;   (docs/labeling.md)
(reasoner :allen)                              ; one as a value, for a registry of your own
(lookup kb level goal context [opts])          ; the lookup-to-query stack, levels 0-7; opts
                                               ; `lookup-opt-keys`: {:max-ms n}, a vector answer or
                                               ; `:budget-exhausted` at the clock
(escalate kb goal context [floor] [opts])      ; cheapest level that answers (floor defaults to 2);
                                               ; opts `escalate-opt-keys`: {:max-ms n}, and a climb it
                                               ; stops early is {:level nil :status :timeout}
(explain-levels kb goal context)               ; what every level yields -> per-level counts, and
                                               ; :unenumerated on a row whose count lacks closure pairs
(levels)                                       ; the level table as data
;; qualitative constraint reasoning (docs/qcn.md).  Reads: a network is a property of
;; the stored facts, so these answer whether or not the calculus's prover is registered.
;; A variable context is not a reader at these four: it reads every context's facts into
;; ONE network, where two incomparable contexts compose for nobody — a diagnostic reading of
;; everything stored, off which no goal is answered.  A goal fans over the readers.
(calculi)                                      ; the shipped calculi: base relations + vocabulary, Allen's endpoint orders
(qualitative-network kb calculus context)      ; the tightened network + :consistent? (+ :unsatisfiable, :unsatisfiable-sources)
(possible-relations kb calculus context a b)   ; the base relations still possible between two terms
(qualitative-scenario kb calculus context)     ; one consistent arrangement, {[a b] -> relation}, or nil
(qualitative-scenarios kb calculus context n)  ; up to n of them (the count is exponential, so n is required)
(sign-reading kb context)                      ; each quantity's possible signs and trends + :consistent?
                                               ;   (docs/sign.md); a read, registered or not
;; answer set programming (docs/solving.md).  A read: it grounds and solves and stores nothing
(answer-sets kb context [opts])                ; the program context sees, solved as clingo reads it
                                               ;   -> {:status :costs :answer-sets [#{sentence}]
                                               ;   :answer-set-costs}; {:reading :brave|:cautious}
                                               ;   -> :consequences; :among :limit :project and the
                                               ;   search options (docs/solving.md)
(recover kb)                                   ; rebuild taxonomy + JTMS from the durable stores
(reindex kb)                                   ; rebuild the index (trie/roots/rule/term) from the records, then recover
(clear! kb)                                    ; empty both durable stores — `recover`'s counterpart,
                                               ; and irreversible, which is what the `!` says
(seal kb)                                      ; a KB opened with :oplog?: write both images, start
                                               ; the log's next generation, so a restore replays
                                               ; only what follows -> {:sealed true :generation g
                                               ; :watermark w :ms t}, or {:sealed false :reason r}
                                               ; (docs/storage.md, "The operation log")
(close! kb)                                    ; release a durable KB's directory: flush + close the
                                               ; stores, drop the file lock.  A durable fork releases
                                               ; its own writable directory, never the base's — that
                                               ; is mounted read-only and shared.  A no-op on a KB
                                               ; with no :dir (every in-memory backend, an ephemeral
                                               ; fork), so it is safe in a `finally`; the KB must not
                                               ; be used after — open-kb the directory to read again
(write-hazards kb)                             ; what makes a write wrong: {:no-belief true},
                                               ; {:no-index true}, both, or {}.  The write entry
                                               ; points refuse on a non-empty answer
(rebuild-progress kb)                          ; while belief is rebuilt behind an installed image
                                               ; ({:stale-belief true}): the step running, of how
                                               ; many, elapsed ms, the image's and this build's
                                               ; source digests, and :fraction against the recover
                                               ; the image records; nil when no rebuild runs
(store-state kb [ks])                          ; {:readable? :network? :believes? :recoverable?} —
                                               ; records read back as sentexes (else :thawed-keys),
                                               ; a belief network exists, something is IN, and
                                               ; recover has premises or justifications to read;
                                               ; ks limits it to the keys asked for
(export-text! kb dir opts?)                    ; write its PREMISES out as a text KB — one
                                               ; <Context>.txt per context, the format the shipped
                                               ; ontology is authored in; opts {:context C} or
                                               ; {:ancestor-set C} to narrow.  Content-ordered and free of
                                               ; anything about the run, so the same knowledge
                                               ; always writes the same bytes.  {:delta? true} on
                                               ; a fork writes the fork's own writes only
(load-text! kb path opts?)                     ; read one back — a directory of Cx*.txt, or one
                                               ; such file.  The file name is the context, and
                                               ; every form goes through `assert`, so this is
                                               ; export-text!'s inverse and NOT import!'s;
                                               ; {:merge? true} reports a refused form in
                                               ; :refused instead of throwing
(export! kb dir opts?)                         ; write it out as a portable dump — field-map frames,
                                               ; no class names; opts {:variant :records|:records+index
                                               ; :compression :gzip|:xz|:none :chunk-size n
                                               ; :provenance? bool :belief? bool :on-progress f} —
                                               ; 10000 records a frame, provenance and the belief
                                               ; image written by default
(import! kb dir opts?)                         ; read a dump back into the (empty) kb — export!'s
                                               ; inverse.  opts {:belief? true|:stored|false
                                               ; :report-every n :on-progress f
                                               ; :drop-principal? bool :rebase? bool
                                               ; :on-replayed f}; :rebase? true on a fork
                                               ; replaces its base and asserts the fork's own
                                               ; writes again, calling :on-replayed with each
                                               ; one's old record and new handle
                                               ; (docs/overlay.md);
                                               ; provenance lands as
                                               ; written, and :drop-principal? true drops each
                                               ; map's :principal (koinii's pull! passes it).  :belief?
                                               ; true (the default) installs the dump's belief
                                               ; image when it still describes the records it
                                               ; landed, and recovers belief otherwise; :stored
                                               ; stores every justification and premise mark and
                                               ; leaves the recover for later; false reads no
                                               ; justification stream at all — browsable, not
                                               ; belief-queryable, the path past what an in-RAM
                                               ; JTMS scales to.  The summary counts two
                                               ; disagreements with the dump and stops for
                                               ; neither: :naming, stored but not re-assertable,
                                               ; and :refused, not constructible at all and so
                                               ; skipped with whatever rested on it.  A
                                               ; remapped load also reports what its own
                                               ; deletions cost, apart because they are
                                               ; different facts: :orphaned-ids, dump ids the
                                               ; load left naming nothing, and
                                               ; :dropped-justifications-orphaned, the
                                               ; deductions that went with them — as against
                                               ; the deductions a dump simply hangs off
                                               ; sentexes it never carried
(read-manifest file)                           ; a dump's or store's meta.edn / format.edn, read
                                               ; under a byte bound: :manifest-too-large past it,
                                               ; :malformed-manifest for content EDN cannot parse
(store-backend dir)                            ; the :backend the store in dir was written by —
                                               ; :disk-snapshot, :disk-log, :disk-columnar,
                                               ; :sqlite, or :pg-disk-log (which needs :pg) —
                                               ; or nil when dir holds no store; an open under
                                               ; the wrong one returns an empty KB
(load-foreign! kb kind path opts)              ; load a directory through the foreign reader
                                               ; plugin for kind (:cyc-corpus); no plugin, or one
                                               ; that loads no directory, is :no-foreign-reader
(isa? kb individual type [context])            ; transitive type membership (context-scoped)
(types-of kb x [context])                      ; the believed types asserted of an individual
                                               ; — believed at context, or with none at
                                               ; each membership's own context
(disjoint? kb type-a type-b [context])         ; provable disjointness (scoped with a context)
(disjoint-metatypes kb) / (metatype-members kb m) ; the declared `disjoint_metatype` cliques and one
                                               ; clique's members — consulted, never materialized,
                                               ; so no `(disjoint a b)` pair is stored to read back
(separating-covers kb)                         ; the supported `separating` / `partition` covers as
                                               ; `[whole parts kind]`, consulted the same way
(covers-of kb whole)                           ; the believed `covering` / `separating` / `partition`
                                               ; sentexes over `whole` as `[kind parts]`, read from
                                               ; `whole`'s own argument roots, each believed at
                                               ; the context it is stored in
(subsumption-status kb type-a type-b [context]); the pair's genl relationship as a keyword —
                                               ; :genl :spec :coextensional :disjoint :orthogonal
                                               ; :unknown, or :inconsistent when two of those hold
                                               ; at once; genl/disjoint read the global closures,
                                               ; a stated `(orthogonal a b)` or
                                               ; `(siblingDisjointException a b)` reads :orthogonal,
                                               ; `context` is the vantage the declaration and the
                                               ; shared instance are read from (default CxUniverse)
                                               ; a shared subtype not provably empty, read
                                               ; from the global closures, also reads :orthogonal
(disjointness-audit kb [context])              ; subsumption-status over every unordered pair of
                                               ; the genl nodes visible from context (default
                                               ; CxWell), less
                                               ; each `relation?` there — {:types :pairs :by-status
                                               ; :pairs-data}; a type an opt-in theory alone
                                               ; declares is outside the sweep at the default
                                               ; vantage; the :unknown pairs flag a candidate
                                               ; missing `disjoint` or `orthogonal`; an :orthogonal
                                               ; entry carries :witness (:declared :shared-instance
                                               ; :shared-spec :unwitnessed-spec) and :via, the
                                               ; instance or subtype found
;; the taxonomy, read (thin delegations to vaelii.impl.taxonomy — reads only, since
;; edges and metadata are maintained by assert / retract! from the sentexes stating them)
;; with no context, genls / specs / direct-* / min-genls / max-specs / common-* / genl? /
;; isa? / disjoint? / has-prop? / inverse-of read each edge and declaration at the context
;; it is stated in, as believed? reads a handle; a reader's answer takes its context
(genls kb t [context]) / (specs kb t [context])         ; genl up/down closure (scoped with a context)
(direct-genls kb t [context]) / (direct-specs kb t [context]) ; one genl step up/down, not reflexive;
                                                        ; a cover declaration's installed edges count
(min-genls kb t [context]) / (max-specs kb t [context]) ; the direct parents / children no other one
                                                        ; stands between: a redundant stated edge is left out
(common-genls kb types [context]) / (common-specs kb types [context])
                                                        ; the supertypes / subtypes every member of
                                                        ; `types` has, reflexive like genls / specs
(min-common-genls kb types [context]) / (max-common-specs kb types [context])
                                                        ; the minimal / maximal ones strictly beyond
                                                        ; every member; one type gives min-genls /
                                                        ; max-specs of it
(genl? kb sub super [context])                          ; subtype test, scoped the same way
(types kb) / (contexts kb)                              ; the nodes of each hierarchy, over supported
                                                        ; edges, a defeated one included
(relation? kb term [context])                           ; a stored arity of 2+ or variable_arity,
                                                        ; else an inherited length of 2+:
                                                        ; a `types` node that is a relation, not a type
(relation-arity kb term)                                ; the exact arity, own or inherited through
                                                        ; genl, or nil; the same at every context
(context-up kb c) / (context-down kb c) / (sees? kb k y); genlCx closures + visibility test
(min-context-parents kb c) / (max-context-children kb c) ; the one-step genlCx parents / children no
                                                        ; other one stands between, read as
                                                        ; context-up / context-down read an except
(context-of-agent agent) / (agent-of-context ctx)       ; the Alice <-> CxAgentAlice agent
                                                        ; context bijection (docs/belief.md)
(has-prop? kb kind pred [context]) / (props kb kind)              ; :transitive :symmetric :asymmetric :reflexive
                                                        ; :functional :irreflexive :anti-symmetric
                                                        ; :anti-transitive :decontextualized
                                                        ; :forced-decontextualized
                                                        ; :forced-monotonic :abducible
                                                        ; :closed-extent :modal :target-following
                                                        ; :reifiable :unreifiable,
                                                        ; and the six :declares-*
                                                        ; that name a predicate as the SUBJECT of an
                                                        ; argument constraint (:declares-arg-isa
                                                        ; :declares-arg-genl :declares-quoted-arg
                                                        ; :declares-inter-arg-isa
                                                        ; :declares-arg-and-rest-isa
                                                        ; :declares-arg-and-rest-genl);
                                                        ; `vaelii.impl.predicates/prop-kinds` is
                                                        ; the key set read off the declarations
(inverse-of kb pred [context])                                    ; the declared inverse, or nil
;; what the engine does with its own grammar — declared *and enforced* against declared
;; and ignored, which no naming or wff check can tell apart
(interpreted term)                             ; {:enforced "where"} | {:inert "why"} | nil
(vocabulary-audit kb)                          ; the whole picture, incl. :unclassified
(term-role term)                               ; the naming role a spelling declares: :variable :number
                                               ; :lexeme :context :individual :predicate :sense
                                               ; :type, or nil (a nat/ constant) — most-specific first
(describe kb term [context] [opts])            ; EVERYTHING the KB holds about one term, in one map,
                                               ; keyed by the term's role — "what can I ask about X?"
                                               ; every shape: :term :role :context :comment, the
                                               ; three closure lines :genls :specs :disjoint, and
                                               ; the three DECLARED readings beside them —
                                               ; :genls-direct / :specs-direct (one genl edge, not
                                               ; reflexive) and :disjoint-maximal (the types the
                                               ; separation was declared between).  On the OpenCyc
                                               ; import (docs/kbs.md, about 114k types) a closure
                                               ; line can name most of them where the declared
                                               ; reading names a handful
                                               ; :predicate adds :arity (inherited through genl
                                               ;   included) :arity-via :arity-length (the
                                               ;   exact or least length) :arg-declarations :props
                                               ;   :inverse :extent-count and the four grants
                                               ;   :closed-extent? :abducible? :modal?
                                               ;   :decontextualized?
                                               ; :type adds :predicates-for-type :instance-count
                                               ; :individual adds :types :predicates (with counts)
                                               ; :context adds :up :down :sentex-count, and
                                               ;   :computed-spec-of for a reified one
                                               ; :type and :predicate add :definitional-block:
                                               ;   the definitional block's parts as {:part :value}
                                               ;   rows in predicateDisplayOrder's order,
                                               ;   :missing where the KB holds none; a sentence
                                               ;   is in it when its predicate is a
                                               ;   definitional_predicate; :kind apart from
                                               ;   :arity-class; :links for seeAlso and
                                               ;   termsRelated; a type's
                                               ;   :siblings rows each name the :separation
                                               ;   that decides them (:overlaps with a
                                               ;   :witness and :via where one is shown)
                                               ; Every declaration, grant and comment is read from
                                               ; `context`'s genlCx ANCESTOR SET, so two vantages give two
                                               ; correct answers; `?ctx` (the default) reads every
                                               ; context.  Every list is truncated, with its size beside
                                               ; it — {:terms|:rows … :total :exact? :sorted?} —
                                               ; capped at :limit (`default-describe-limit`, 50);
                                               ; `describe-opt-keys` is the key set
(kb-diff a b)                                  ; what two KBs disagree about, as CONTENT ->
                                               ; {:added :removed :moved :belief-changed}.  Each side
                                               ; is a KB or a STRING naming a text KB (read with
                                               ; load-text! into an in-RAM KB of its own).  Keyed on
                                               ; the canonical sentence + context + strength, never on
                                               ; a handle, so a KB reloaded from its own export diffs
                                               ; empty; premises and derived alike, told apart by
                                               ; :premise? on every row.  Justifications, provenance
                                               ; and handles are not compared
(readable-sentence sx)                         ; a sentex's sentence with the author's variable names
                                               ; put back — a rule is stored numbered (?var0, ?var1)
(sentence-of sx)                               ; a sentex's canonical sentence — a literal's :sentence,
                                               ; or a rule's (implies …) form, built from its
                                               ; :antecedent / :consequent (a rule map has no :sentence)
(representative kb term [context]) / (same-class? kb a b [context])  ; the equality
(equiv-class kb term [context]) / (deprecated? kb term)  ; partition, read — scoped by
                                                         ; context like genls / specs
(find-sentexes kb term) / (find-sentexes-all kb terms)  ; inverted term index
(defining-contexts kb term)                            ; maximal ordinary defining contexts;
                                                       ; literal Quote and nested sentences do not contribute;
                                                       ; ordinary function arguments do contribute;
                                                       ; lift/NAT-only support does not contribute;
                                                       ; unclassified live support throws
                                                       ; :incomplete-defining-contexts
(indexable-terms sentex)                                ; the terms that make a sentex findable —
                                                        ; exactly the keys it is posted under
;; the content order — the engine's own, so an application ranking its answers breaks the
;; tie the way the engine does.  Key on content, never on a handle: handles are allocated
;; in assertion order, so a keyfn returning one makes the ranking a fact about how the KB
;; was loaded.  The key is built once per element, and the default comparator walks a key
;; instead of printing it (9 before 10, and no *print-* var can elide two keys to one).
(sort-by-content keyfn [cmp] coll)              ; coll ordered by (keyfn element)
(negative? sentex)                              ; is it a negative literal, (not S)?  false for a rule
(rests-on justification)                        ; the handles it needs believed: antecedents, plus
                                                ; the informant when that is a rule handle
query-contexts                                  ; the set of reading modes spelled as a context
                                                ; (CxEverything, CxInference, CxNothing); a write given one is refused
assertable-strengths                            ; #{:monotonic :default}, the set `assert` checks
                                                ; {:strength s} against
;; reified non-atomic terms (docs/nat.md).  The constant is term *identity*, not a name
;; anybody wrote, so a display shows the expression: `reified-term?` is a pure test on
;; the symbol and decides whether the read runs, `term-expression` is one hop (an argument that is
;; itself reified comes back as its constant, so a caller rendering each term keeps
;; every level addressable)
(reified-term? term)                            ; is this an opaque nat/ constant?
(term-expression kb term)                       ; the (F a…) it was minted from, or nil
;; the vocabulary — the terms themselves, read off the index's term-name set, so the cost
;; is the number of distinct terms and never the number of sentexes.
(terms kb)                                      ; every indexed term, sorted by name
(term-count kb)                                 ; how many — one O(1) set-size read
(sentex-count kb)                               ; how many sentexes in total — the trie's
                                                ; own root count, O(1).  NOT the sum of
                                                ; count-in-context over contexts: that misses
                                                ; a context no genlCx edge names.
(find-terms kb q [opts])                        ; the terms matching q, sorted
                                                ; opts: {:match :prefix|:substring|:regex
                                                ;        :case-sensitive? bool :limit n}
;; extents and counts.  The count-* trio is an O(1) set-size read of what is **stored** — a
;; defeated sentex included — so it can disagree with belief-filtering `sentexes-matching`.  The
;; extent fns take {:believed? true} to filter, which is O(n); there is no O(1)
;; believed count and none is pretended.
(sentexes-in-context kb ctx [opts]) / (count-in-context kb ctx)              ; context root
(sentexes-with-functor kb pred [opts]) / (count-with-functor kb pred)    ; predicate extent
(sentexes-with-arg kb pos term [opts]) / (count-with-arg kb pos term)    ; argument-position root
(stored-first-args kb pred)                     ; the terms stored at argument 1 under pred, as a set:
                                                ; a type's members in one index read, nothing fetched,
                                                ; belief unread
(stored-lengths kb preds)                       ; each of preds -> the argument counts its positive
                                                ; facts are stored at: one index read each, belief unread
                                                ; each extent is a LAZY seq over live state:
                                                ; records fetched as it is walked, so (take n …)
                                                ; costs n; a seq held across a write yields what
                                                ; is stored when walked — `vec` it for a snapshot
(ist kb Ctx sentence)                           ; ist: find or create sentence in Ctx -> handle
                                                ; `(ist Ctx S)` is also a READ goal — every read
                                                ; taking a sentence and a context takes one, Ctx
                                                ; winning over the argument (query family, above)
(handle-of kb sentence context)                 ; find WITHOUT creating -> handle or nil (ist's counterpart)
                                                ; nil is "not stored": a sentence that is not a
                                                ; list, or a context that is nil, a number or a
                                                ; variable, is refused (:shape) rather than nil
(contexts-of kb sentence)                       ; contexts a sentence is stored AND believed in —
                                                ; a defeated sentex's context is not listed
(handles kb)                                     ; every live sentex handle — the whole-KB
                                                ; enumeration a content/audit pass folds over
(canonical-sentex kb sentence context)          ; the canonical sentex for a sentence WITHOUT
                                                ; storing it — same map shape as `sentex`, no
                                                ; `:id`; a stable content key / address
(digest kb handle) / (digest kb s context)      ; the content digest "sha256:<64 hex>" of a
                                                ; sentex, equal in every KB that holds it; a
                                                ; checksum (docs/storage.md, "Content digests")
(digests kb handles opts?)                      ; the same over many handles, one digest per record;
                                                ; {:provenance? true} digests :creator and :created too
(digest? x)                                     ; is x a digest string?
;; the meta-sentex handle term: `(sentexHandle H)` names a stored sentex so a meta can
;; predicate about it — `except` / `exceptWhen` and a `target_following_predicate` reply
(sentex-handle n)                               ; the (sentexHandle n) term naming handle n
(sentex-handle? form) / (handle-id form)        ; is it one? / the id it names, or nil
(sentexes-naming kb handle [opts])              ; every stored sentex nesting (sentexHandle handle):
                                                ; the metas naming it; {:believed? true} filters
(provenance kb handle)                          ; the per-handle bookkeeping map, or nil
(add-provenance kb handle m)                     ; merge application fields into it
(retract! kb handle opts?)                      ; teardown -> {:removed-sentexes n :removed-justifications n}
                                                ; opts: retract-opt-keys, bounding the re-chain
                                                ; the removal releases (inference.md, "Stopping a run")
(unsupported kb)                                ; the records the open found no premise, no
                                                ; justification and no :inert mark for -> {:n :handles}
(remove-unsupported! kb {:handles hs})          ; delete those among hs, which the caller attests
                                                ; failed -> {:unsupported-removed n :handles}
(mark-inert! kb {:handles hs})                  ; mark an earlier build's assert-inert records :inert
                                                ; (or {:contexts cs}) -> {:marked n :handles}
                                                ; (docs/storage.md, "A record no premise and no
                                                ; justification supports")
(edit-records! kb {:remove hs :direction {h d}}) ; on a KB opened {:recover? false}: delete the
                                                ; removed records and what rests on them, write
                                                ; each rule's direction; no check, sweep or settle
                                                ; -> {:added :present :removed :unpremised :absent
                                                ;     :redirected :justifications-removed :seeds}
(edit-records! kb {:add [[s ctx] …]})           ; store ground genl / sense / comment premises
                                                ; with their index postings, a stored derived
                                                ; one marked premise
(settle-record-edits! kb {:seeds ss})           ; one recover (or reindex), then sweep the seeds
                                                ; and the unrooted, chain, re-chain the unrooted
                                                ; firings' antecedents, bring the stored premise
                                                ; seeds in as assert does, record-arg-types;
                                                ; {:arg-types? false} leaves the pass owed,
                                                ; :max-ms / :stop? / :max-derivations bound
                                                ; the chain and re-chain, :on-progress reports
                                                ; each phase (docs/storage.md, "Editing the
                                                ; records of a KB without belief")
(believed? kb handle)                           ; believed at the context it is stored in
(believed? kb handle context)                   ; believed at context: IN, stored in a context it
                                                ; sees through genlCx, and not hidden there by an
                                                ; except, a placed defeat in force, or resting only
                                                ; on a handle one hides
(belief-status kb handle context)               ; deterministic diagnostic map:
                                                ; {:handle :view-context :stored? :in?
                                                ;  :assertion-context :exceptions :excepted?
                                                ;  :withdrawn?
                                                ;  :inherited-path :believed?}
                                                ; :exceptions is context/content ordered; every node
                                                ; is {:handle :in? :in-force? :excepted-by}
(believed kb handles)                           ; (believed? kb h) in batch -> the believed set
(why kb handle)                                 ; the justification graph down to premises:
                                                ; {:root h :nodes {h {… :support [{:rule :verdict
                                                ;  :because [h1 h2 …]}]} h1 {…} …}}, one node per
                                                ; reachable handle, rules originalized.  Linear in
                                                ; the graph, so no depth bound and no truncation
(why kb handle {:content? true})                ; the same graph with every sentex named (ist Cx S)
                                                ; and no handle, so two seats compare it with =
                                                ; (overlay.md, "Two seats' explanations").
                                                ; why-not's sentence arity and argue take it too
(why-not kb handle)                             ; stored but not believed: :defeated (+ what contradicts it)
                                                ; / :withdrawn (+ the defeats it rests on)
                                                ; / :superseded (+ the restatement that displaced it)
                                                ; / :inert (a tuple breaking its arity binding, or a
                                                ;   fact its argument types convict)
                                                ; / :forced-conclusion (+ the rule, and the antecedent
                                                ;   and matched predicates not forced-monotonic)
                                                ; / :excepted (+ the exceptWhen whose :default
                                                ;   blocker its guard defeat rests on), checked first
                                                ; / :unsupported (+ the missing antecedents) / :not-stored
(why-not kb sentence context)                   ; the same reasons, plus :closed-extent (a
                                                ; closed_extent_predicate grant says the extent is
                                                ; complete and this is not in it) and :excepted for
                                                ; a conclusion a :monotonic blocker leaves unstored —
                                                ; there is no handle to pass for either.  A stored
                                                ; sentence delegates to the handle arity
(why-not kb sentence context opts)              ; {:nearest n} runs a BOUNDED backward search and
                                                ; adds :nearest — the n rules that came closest, each
                                                ; {:rule :rule-sentence :satisfied :missing :bindings}
                                                ; — plus :nearest-search, saying which bound bit.
                                                ; OFF by default (it costs a search); bounds are
                                                ; :max-depth (`default-nearest-depth`, 3) and :max-ms
                                                ; (`default-nearest-ms`, 2000).  Attached to
                                                ; :not-stored alone; `why-not-opt-keys` is the key set
(argue kb asent context opts)                   ; four-valued epistemic status of one ground sentence:
                                                ; :true / :false / :unknown / :contradiction, with the
                                                ; results and justifications of BOTH sides.  No opts
                                                ; and it is `ask` (no rule expands); {:max-depth n} and
                                                ; it is `query`.  There is no default depth here either
                                                ; A ground side's search stops at its first answer
                                                ; opts: `argue-opt-keys`, checked at THIS entry point — a
                                                ; misspelt depth checked downstream is never checked at
                                                ; all, and answers :unknown for a derivable sentence
                                                ; :for-why / :against-why are `why`'s graph, for a
                                                ; side the store holds; :for-derivation /
                                                ; :against-derivation are `query`'s {:proof? true} tree,
                                                ; for a ground side the store does not hold, or below a
                                                ; positive depth the one leaf a prover answered.  A side
                                                ; carries at most one.  A leaf a SupportingProver answered
                                                ; names its records under :supports, one vector of
                                                ; {:handle :sentence :context} per reading.  A stored sentence
                                                ; a placed nogood defeats at context is :false, with its
                                                ; defeat reports under :defeated-by
;; introspection: sentex, justification, supporting-justifications, dependent-justifications, premise?, mint-rule-kind, defeat-class
;;   both justification listings are ordered by CONTENT — the informant's own sentence,
;;   then the antecedent sentences — and so is the antecedent vector inside each
;;   justification, which is what `why`'s :because and `why-not`'s :missing print.  So
;;   the same knowledge reports identically whatever order it was loaded in (nmtms.md)
(justification-verdicts kb handle context)      ; {jid reason}: the verdict `context` reads on
                                                ; each justification of `handle` — :supports,
                                                ; :antecedent-out, :blocked, :inert, :void,
                                                ; :guard or :exempt (nmtms.md).  `why` carries it on each
                                                ; :support entry at the node's own context
(blocked-justifications kb)                     ; the ids a rule exception currently blocks —
                                                ; every antecedent IN and supporting nothing.
                                                ; The one justification property belief does
                                                ; not report, so a proof tree reads it beside
                                                ; belief rather than instead of it
                                                ; (exceptions.md).  The whole set: the caller
                                                ; is rendering a tree and wants one read
                                                ; rather than one per justification

;; the log dial — process-wide, since one JVM has one `taoensso.trove/*log-fn*`, and
;; turnable on a process that is already running (docs/operations.md)
(set-log-level :debug)                          ; :error :warn :info :debug :trace, quietest
                                                ; first -> the level.  Anything else is refused
                                                ; (:unknown-option) rather than read as the
                                                ; nearest legal one
(log-level)                                     ; what it reads now — nil when the engine has
                                                ; installed no backend, which is what
                                                ; VAELII_LOG_LEVEL unset leaves: a KB you opened
                                                ; must not replace the logging of the
                                                ; application that opened it
(switch-value "VAELII_DEV")                     ; a VAELII_* / vaelii.* switch read against its
                                                ; domain, as open-kb's check reads it; an unknown
                                                ; name or an out-of-domain value is :unknown-option

;; the six public dynamic vars — process- or thread-scoped settings, `binding`-shaped
;; because they are about a whole batch rather than one call
*bulk-load?*                                    ; false: `assert` in bulk-load mode — the per-fact
                                                ; validation and dedup off for a caller-guaranteed
                                                ; well-formed, pairwise-distinct premise load
*write-unrecovered?*                            ; false: accept a write into a KB whose belief (or
                                                ; index) was never built over the store it opened,
                                                ; which the write entry points otherwise refuse by name
                                                ; (:unrecovered-kb).  Its docstring lists what
                                                ; binding it gives up (docs/storage.md)
*creator*                                       ; nil: the creator recorded into provenance when opts
                                                ; names none.  Bind per session / import / user
*clock*                                         ; a 0-arg fn giving the `:created` time (epoch ms).
                                                ; Belief never reads provenance, so a wall clock here
                                                ; cannot touch order independence
*query-engine*                                  ; :dfs (default) | :inference | :hybrid — which backward
                                                ; executor `prove` / `prove-within` run
*query-options*                                 ; how the node engine searches: {:strategy …}
                                                ; {:portfolio? true} {:auto? true}.  Ignored by the DFS,
                                                ; which has one order and no choice to make
```

`defining-contexts` returns a set of the most general contexts containing ordinary,
believed assertions about a term. The read includes ordinary derived assertions.
The read excludes literal `Quote` contents and nested sentences, but enters ordinary
function terms. NAT bookkeeping is recognized by the owning reified constant, including
a projection mentioning another term as an argument. A lift-only copy and a consequence
with only skeletal content support do not create an ordinary home. The engine's
generated arity-class copy is skeletal too. An arity, `arityMin` or arity-class premise
(a `forced_decontextualized_predicate`, stored in CxUniverse whichever context states it)
gives a home only when no other leaf does, so a type a middle theory defines keeps that
theory as its home. An independent ordinary content support preserves the home. A fact an equality merge respells keeps the
home of the fact as stated, since the stated spelling the merge supersedes classifies as
a premise.

The read uses the term index and current support records. The read charges the active
work meter. A believed assertion with unclassified support throws
`:incomplete-defining-contexts` instead of returning a partial set. Native-only truths
without a stored assertion have no assertion context in this result. An empty set does
not certify that every possible proof of the term's membership is skeletal. The
Specified audit uses the same evidence analysis. Only proved skeletal-only evidence
exempts an instance; native or absent stored evidence retains an actual-reader audit.
An incomplete helper exception becomes an explicit audit gap with the term and handles.
The audit first checks for an actual admissible filler. A proved filler discharges the
obligation without claiming that absent or unknown defining evidence is an exemption.

A grounded ordinary rule can introduce a constant that does not occur in the rule's
antecedent facts. The read follows the reachable usable-support graph, including the
rule handle, rather than requiring every proof statement to occur in the term's index
posting. An unfired rule's nested consequent does not define the constant. An ordinary
rule does not turn a purely skeletal trigger into ordinary content. A mixed ordinary
and skeletal introduction with no established term-bearing content source remains an
incomplete classification. Ordinary argument-type prerequisites do not change the
existing first-source classification of their generated membership.

## Choosing a query function

Six entry points answer a goal, and the axis that separates them is **how much rule
expansion each will do**.  Pick by what you are asking, not by habit:

| Reach for | When you want | Machinery | Returns |
|-----------|---------------|-----------|---------|
| **`query` / `query?`** | **the default** — one entry point, one dial: how deep to expand rules | no `:max-depth` and the registry answers alone; a `:max-depth` and the node engine expands rules that deep.  Either way a **conjunctive** join (vector goal) | binding maps `{?x v}` |
| `query-status` | to tell a **too-shallow `:max-depth`** from an unprovable goal — the answers plus whether the bound cut the search, and the run's timings | the same search `query` runs, driven with truncation tracking on (`inference/search-report`); one concrete context | a report map — `:answers` `:truncated?` `:unenumerated` `:status` `:time-to-first-answer-ms` `:total-time-ms` `:stats` |
| `ask` / `ask?` | an answer from what the KB stores or has cached, at a cost that does not depend on the rule graph | the prover registry (facts, transitivity, disjointness, inverse/symmetric metadata, evaluable arithmetic, NAF, arg) — **no rule expansion** | binding maps `{?x v}` |
| `sentexes-matching` | *stored, believed* literals matching a pattern — retrieval, not reasoning | belief-filtered index read; no inference, no subtype expansion | **sentex maps** |
| `prove` / `provable?` | backward chaining with **no depth to pick**: it terminates on the data | the recursive chainer, with the registry answering each literal it does not rewrite, so it finds at least what `ask` finds; a **conjunctive** join (vector goal) | a vector of binding maps, **one per derivation** — equal maps repeat, so `distinct` for an answer set |
| `lookup` / `escalate` / `explain-levels` | *diagnostics* — which level of machinery reaches this, and how dear | one explicit level of the 8-level stack | level maps |

**Result shapes differ by family.** `sentexes-matching` and the extent/term readers
(`find-sentexes`, `sentexes-in-context`, …) return **sentex maps**; `query` / `ask` /
`prove` return **binding maps**; `lookup` returns **level-result maps**
(`{:level :handle :sentence :context :bindings}`).

**Every read above takes an `(ist Ctx S)` goal**, asking `S` in `Ctx` with the named
context winning over the `context` argument — the resolution `assert` makes, so the form
means one thing on both sides of the KB.  So do `handle-of` and `why-not`'s sentence
arity.  Retrieval answers the sentexes stored in `Ctx`; the reasoning entry points answer from
everything `Ctx` inherits.  A wrong arity is refused `:shape`, and an `(ist …)` standing as
a **conjunct** of a vector goal is refused `:not-well-formed` — a join's conjuncts share
their bindings, so there is no per-literal context to honor; ask the whole conjunction in
`Ctx`.  A rule is refused an `ist` in any position (docs/contexts.md).

A **sentex map** has the stable keys `:id` (the handle) and `:context`; a literal adds
`:sentence`, and a rule `:antecedent` / `:consequent` / `:engines` / `:defeasible` /
`:effect` in its place ([storage.md](storage.md#the-sentex-records--literalsentex-and-rulesentex)).
A rule map carries no `:sentence` — `sentence-of` builds its `implies` form, and
`readable-sentence` the same form in the author's variable names. A negative literal's
`:sentence` is `(not S)`; no separate key carries the sign.
Key into it.
The concrete record class behind it (`vaelii.impl.types.sentex/LiteralSentex` / `RuleSentex`) is an
`impl` detail and not part of the contract — never `instance?`-test it.

**The sentex-map readers are lazy, over live state.**  `sentexes-matching` and the three
extent readers fetch records as their seq is walked, which is what lets a consumer bound
an open read — the browser shows fifty of an imported ontology's hundred thousand
`comment`s a page by taking fifty, not by fetching them all — and it means a seq held
across a write yields what is stored when it is walked, not when it was asked for.
`vec` one to fix the answer.  Over the daemon wire every answer is realized before it is
sent (`wire-safe`), so a remote caller always holds a fixed answer.  Beside a writer
thread in the same process the answer is still not one state's: a read takes the index
postings and then belief per candidate. `query` reads the same way, and the engine makes
neither read one state's ([storage.md](storage.md#the-single-writer-contract)).

## Batched assertion

A plain `assert` settles belief before returning, so a bulk load pays that
reconciliation once per fact.  `with-deferred-settle` runs a whole batch and settles
**once** at the end (chaining still runs per assert; only the settle is deferred) —
same belief for one reconciliation instead of N, since belief is order-independent.
`assert-many` is the collection form.  Only the assert path is deferred; a `retract!`
inside a batch settles eagerly, and nesting composes (only the outermost settles).

A read taken **inside** the batch reads it unsettled, and that is the contract rather
than a gap: deferring the settle defers the belief computation, so there is nothing yet
to read the batch's belief off.  `ask?`, `isa?` and `disjoint?` mid-batch can answer
through a fact, a `genl` edge or a conclusion the closing settle then defeats, blocks or
sweeps — the exception sweep is the visible half of it (`deferred_settle_test`).  Ask
once the batch has closed.

The taxonomy's depth potential is deferred with it, so a batch that adds `genl` /
`genlCx` edges does not pay the per-edge repair either (`docs/taxonomy.md`).

**Neither is a transaction, and that is on purpose.**  `with-deferred-settle` runs an
arbitrary body and `assert-many` a bare collection of sentences; a throw part-way through
either leaves what was already stored in place with belief unsettled.  That is the
documented state — the KB is consistent, only the settle did not run, so re-running or
settling by hand recovers it — and it is what an order-insensitive loader is built on:
`seed/load-sentences` asserts what it can, retries what a later sentence would have
admitted, and needs the sentences that *did* land to stay landed.  Rolling a bulk load
back would also cost an audit entry per premise mark, on the one path whose whole reason
for existing is that it is the fast one.  The depth potential is repaired on the way out
even so, since nothing else would ever repair it and every later reachability read would
pay for that.  **Where a batch must be all-or-nothing, use `edit!`** — the all-or-nothing entry point,
and the one with a `:remove` half.

**Interrupting a thread that writes a KB.**  The engine reads no interrupt flag, so
`future-cancel` on a running `assert-many`, or `Thread.interrupt` on any writer, does not
stop a write between two steps:

- **A memory KB** runs the write to completion.  `future-cancel` returns true and the
  batch goes on storing, chaining and settling to its end.
- **A KB with a store on disk** (`:disk-log`, the other `:disk-*` backends, and the index
  of `:pg-disk-log`) loses a file channel.  A `FileChannel` closes when the thread
  blocked in it is interrupted, so the write that was in the channel fails, and the
  store stops: that write and every later
  call on the store, from any thread, throw `:store-unusable` with `:reason
  :interrupted`, until the directory is opened again.  `close!` releases the stopped
  store without throwing, and the next open recovers what reached the log.  A batch
  interrupted this way leaves what it stored before the interrupt, as a throw part-way
  through leaves it above.
  [storage.md](storage.md#a-store-that-stops).

Stop a batch by giving it less to do, and interrupt only a thread that does not write.

**`bulk-assert-facts!`** is `assert-many` with the machinery a *trusted* corpus does not
need turned off as well: the per-fact definitional checks (the `arg` store query
above all), the dedup trie-walk, provenance, and forward chaining. What is left is the
write path itself, and the entry point reports what it costs — `:on-progress` is handed
`{:phase :loading :done n :elapsed-ms ms :facts-per-sec r}` every 100,000 facts and
`{:phase :done :total n …}` once the closing settle has run, so the last event is a rate
for the whole load and is comparable between runs and between corpus sizes. Where that
time goes, phase by phase: [storage.md](storage.md), "What a bulk load costs".
The argument-type derivations ride on the skipped checks, so a bulk load stores none of
them; `record-arg-types`, run once after the load on the recovered KB, records them
([argtypes.md](argtypes.md#where-it-does-not-mint)). No stored rule fires over the loaded
facts either, so `forward-chain` follows `record-arg-types`. Both read the whole KB, so a
snapshot loaded over a larger KB takes a chained write
([storage.md](storage.md#loading-a-changing-snapshot-over-a-fixed-base)). `:max-ms` and
`:stop?` bound the load as they bound `assert-many` ([inference.md](inference.md#stopping-a-run)).

`edit!` batches assertions **and** retractions into one settle — `{:add [[sentence
context opts?] …] :remove [handle …]}` — and into two under a `:max-ms` or `:stop?` bound,
whose first settles the removals' release ([inference.md](inference.md#stopping-a-run)).  The adds land **before** the removes, so a
conclusion the removed premises solely-supported but an added one re-derives keeps a
witness through the dependency-directed sweep: it is not swept and rebuilt, and never
flickers OUT and back.  The final belief equals running the asserts and retracts
singly — `edit!` skips the intermediate tear-down and the N per-op settles.  Use it to
*replace* knowledge (a rule by a refined rule, a fact by a corrected one) without the
conclusions resting on it going dark in between.

`replace-facts!` takes a context and its new facts, and writes the difference as one
`edit!`. It reads the ground literal premises stored in that context alone, as stored: no
`genlCx` ancestor, no rule, no derived sentex and no other context's premise. A premise
naming a sentex (an `exceptWhen`, an `except`, any sentence holding a `(sentexHandle N)`)
is not read, so a snapshot never retracts one. Each fact names the row `handle-of` finds, so either order of
a symmetric literal names one row. A fact the context does not hold as a premise is added,
and each premise there no fact names is retracted. The `edit-opt-keys` in its opts bound
the edit, and the other keys are each added fact's `assert` opts. A held fact is
re-asserted when its opts or a `set/monotonic` wrapper request a stronger strength than the
stored one, as a re-assert raises it, and otherwise keeps the stored strength. `:added`
counts the rows the adds name, so both spellings of a symmetric literal add one. Equal sets
write nothing and return `:edit nil`. A rule, a fact holding a variable (inside a `Quote`,
or a schematic `equals`), which the read of ground premises never retracts, a fact
`assert` stores in another context (a `forced_decontextualized_predicate` fact, an `(ist Ctx S)`
naming another context) and a fact naming a sentex are refused (`:shape`)
([storage.md](storage.md#writing-the-difference-between-two-snapshots)).

**A batch is all-or-nothing.**  `check-edit` refuses a malformed entry or an unknown
removal handle before anything is applied, but it judges each `:add` against the KB **as
it stands** — so an entry admissible alone and refused once an earlier entry in the same
batch has landed (a `disjoint` clash, an `arg` violation, a `functional` slot, a naming
policy, a stratification refusal) is raised by the engine two entries in.  `edit!` then
takes the batch back **at the handles it wrote**: every add retracted, which collects
what it derived through the ordinary dependency-directed sweep; every premise mark undone
and every strength it raised restored; the violations ledger, the program and the refusal
record put back.  Belief and the handle set are then exactly what they were before the
call.  The **handle counter** is the one thing that moves, since handles are minted in
assertion order and never reissued — the same thing a `preview` leaves behind, and
nothing reads a handle as a fact about the KB ([defenses.md](defenses.md)).

The refusal is rethrown carrying its own `ex-data` plus `:rolled-back true` and
`:in` / `:index` / `:entry` naming the line that raised it — `check-edit`'s vocabulary —
with the original hung off it as the cause.  A throw that is not an `ex-info` is rethrown
exactly as raised; the rollback ran the same.  A rolled-back batch emits **no** change-feed
event ([feed.md](feed.md)), and `edit-with-consequences!` is `edit!` and inherits all of
it.  The rollback is the one `preview` uses ([preview.md](preview.md)); a removal is the
half no rollback can put back, so every `:remove` is asked for its refusal after the adds
and before the first teardown, and past that point the batch is committed.

## Three formats, and which question each answers

A KB moves in three shapes, and they are separate entry points because they answer different
questions:

| | what it holds | written by | read by |
|---|---|---|---|
| **the store** | the live KB | the engine | the engine |
| an **export dump** | every record and justification, at its own handle | `export!` | `import!` |
| a **text KB** | premises only, in the author's own spelling, at no handles | `export-text!` | `load-text!` |

A dump is a KB's **state**; a text KB is its **content**. Only the second survives a
re-derivation, a rename, or an engine that concludes something new — which is what an
author who edits an ontology wants, and what a dump deliberately is not. The shipped
ontology (`resources/kb/`) *is* a text KB, so `export-text!` is the writer for a format
the engine already reads.

`import!` reads a dump into an **empty** KB and refuses a KB that holds a sentex, except a
fork under `:rebase? true`, where the dump replaces the fork's base and the fork's own writes
are asserted again over it ([overlay.md](overlay.md#replacing-the-base)). A dump
refused for its own content leaves the KB empty, so the retry needs no `clear!`. Three
such refusals are met in the middle of the stream: a handle named twice, a frame naming
a class, and a frame no reader decodes. The import empties the store before it throws.
A callback that throws, a torn stream or a store failure leaves the KB holding what had
already landed.

`export-text!` writes one `<Context>.txt` per context: **the file name is the context**,
and a sentence for another one says so with `(ist Cx S)` as it would anywhere else. Each
premise keeps its `:strength` — `:monotonic` as a `(set/monotonic S)` wrapper, `:default`
as nothing, since that is the entry point's own fallback — and each rule its `set/*Rule` /
`set/defaultRule` wrappers and its `exceptWhen`, so a reload yields the same canonical
sentexes at the same strengths and the same beliefs. An `exceptWhen` is **two** premises
at two strengths, and the wrapper's position says which: outside, it is the assertion's
own option and reaches both halves; on the query, `(exceptWhen (set/monotonic Q) R)`, it
is the exception's alone ([exceptions.md](exceptions.md)). `{:context C}` narrows to one file
and `{:ancestor-set C}` to `C` plus every context it sees.

**Premises and inert sentexes, and no handles.** A derived sentex is what the engine
concluded, so writing it would store as a premise what the KB believes as a conclusion;
chaining puts it back at load. An inert sentex is written `(set/inert S)`, which
`load-text!` stores through `assert-inert` ([kbs.md](kbs.md#text-you-exported-yourself)).
Over a KB whose belief is not built, an inert sentex and a derived one read alike, so the
export refuses `:unrecovered-kb` when the store holds a sentex that is neither a premise
nor a TMS node. A premise that names a sentex *by handle* at a reference position — an
`(except H)`, a `target_following_predicate` meta — is written with `(ist Cx S)` in place of
each `(sentexHandle H)`, the named record's context and sentence, and `load-text!` resolves
it as `assert` does
([canonicalization.md](canonicalization.md#a-reference-to-a-stored-sentex)). `:skipped`
counts a record naming a handle at any other position, or one no stored record holds. For
handle identity itself, the entry point is `export!`.

**A fork's delta.** `{:delta? true}` on a fork writes what the fork wrote over its base,
and `(load-text! kb dir {:merge? true})` reads it into another KB, reporting each form it
refuses under `:refused`, a digest mismatch as `:canonical-mismatch`
([overlay.md](overlay.md#a-delta)).

**Deterministic.** Forms are ordered by content and the text carries nothing about the run
that wrote it, so two KBs holding the same knowledge write byte-identical files whatever
order they were built in ([defenses.md](defenses.md)).

`load-text!` reads a directory (or one file) in **one order-insensitive pass**: a form
refused because content further down has not arrived yet is retried, and the context
topology goes in first whatever order it arrived in — a firing with no placement context
is *dropped* rather than refused, so a `genlCx` edge arriving after the fact it would have
placed is the one thing retrying cannot fix. Every form goes through the ordinary write
path, so the KB it lands in need not be empty. `lein cli load` is this entry point
([operations.md](operations.md)).

## Reading a dump back

`import!` reads a dump written by `export!`, a round trip whose halves are both public.
With `:belief? true` the dump lands in the state a restart produces: records,
justifications and premise marks stored, index rebuilt, belief recovered. With `:belief?
false` every sentex is stored and indexed but no justification stream is read and nothing
is recovered, so the KB is browsable, findable and countable but not belief-queryable; that
is the path for a corpus past what an in-RAM JTMS scales to. `:belief? :stored` stores
everything `true` stores (justifications, premise marks, provenance, the index) and leaves
`recover` for a later job over the finished store. For a dump in a **foreign** dialect it is
the only mode that keeps them at all: the records-only path carries no strength onto a
foreign record and marks no premise, so a later `recover` over that store believes nothing.

A dump refused for its own content leaves `kb` as empty as it found it, so the retry needs
no `clear!`: a handle named twice, a frame naming a class, and a frame no reader decodes
are refused mid-stream, and the import empties the store before it throws. A callback that
throws, a torn stream or a store failure leaves `kb` holding what had already landed.

Provenance lands as the dump wrote it. `:drop-principal? true` drops each map's
`:principal`, the key a daemon records from its token table
([operations.md](operations.md#the-token-table)); `koinii.deref/pull!` passes it. A dump
records the reasoner set of the KB that wrote it, and `:reasoners :stored` registers that
set once the import lands, when the destination registers no name outside it
([storage.md](storage.md), "The reasoner set"). `:rebase? true` on a fork opened from
`:base` opts installs the dump as the fork's base and asserts the fork's own premises,
inert sentexes and retractions of base premises again over it; the summary adds `:rebase`,
what that assert could not land. A fork `fork` took over a live KB is refused
(`:frozen-base`), and on a KB that is no fork the option changes nothing
([overlay.md](overlay.md), "Replacing the base").

Two counts in the summary are disagreements between the dump and this build, and neither
stops the load. `:naming` is what got stored under a name `assert` would refuse. `:refused`
is what was skipped: a frame that could not be **built** (a rule whose structure a
since-widened check now rejects), or that `assert` refuses and whose record would answer
wrongly (an open literal; a rule whose antecedent functor is a variable, a `do/` imperative
or an `or` no expansion removes, or that is not range-restricted; a special predicate's
declaration its well-formedness check refuses, the checks that read stored content
excepted; a non-finite measure; an `exceptWhen` over a fact; a sentex in a query context).
A skipped frame goes with whatever rests on it, and is reported; `:sentexes` and `:frames`
differ by those, by `:collapsed`, and by the further forms `:expanded` counts. An `(ist Ctx
S)` frame is stored as S in Ctx, which is what `assert` stores.

`true` and `:stored` land two frames with one canonical form on one handle at the stronger
strength, and count the second in `:collapsed`; `false` stores one record per frame, so
such a pair lands as two records. A rule frame `assert` expands (an `or` antecedent, an
`and` consequent) is stored as the rules `assert` stores, one per form, on every path, and
counted in `:expanded` as `{:frames n :records n}`. A dump `export!` wrote holds no such
pair; one reaches the import from a hand-edited dump, another dialect's or another build's,
or as an `(ist Ctx S)` frame beside S in Ctx ([naming.md](naming.md)).

## Validating without writing

`assert` answers "would this store?" by *doing* it: the first failing check throws and
nothing lands.  Some of what `assert` writes comes before a check that can still refuse
it — the constant a ground reifiable NAT is minted to, with its `natFormula` and result
types; the `SkolemFn` declaration a head existential makes; the sentence itself, stored
and chained before an `exceptWhen` query evaluated as a rule fires raises
`:pattern-too-costly`.  A throw out of `assert` therefore takes back what the call wrote,
at the handles it wrote, with the undo `edit!` runs for a batch that refused: every premise
the call created is retracted with what it derived, every mark it raised is put back, and
the diagnostic ledgers `edit!` restores are restored.  The throw is the one `assert` raised,
unchanged.  **The handle counter is the one thing that moves**, as it does for `edit!`.  A
change-feed listener hears nothing of the refused call, since `assert` holds the feed for
its duration.  Under `*bulk-load?*` the same undo runs.

A caller that wants the answer rather than the effect — an editor
validating a line, a critic grading a proposed batch, an importer triaging a corpus —
asks **`check`** instead.

`(check kb sentence context opts)` runs `assert`'s own checks, in `assert`'s order, for
their answer: naming, groundness, structural well-formedness, edge stratification, then
the three definitional constraints; for a rule, the imperative ban, range-restriction,
naming and rule-set stratification, per rule the polycanonicalization stores — one per
conjunct of a conjunctive consequent times one per alternative of a disjunctive
antecedent.  It
follows `assert`'s dispatch into `(ist Ctx S)`, a `set/*Rule` wrapper, and an
`exceptWhen`.  **Nothing is stored** — no sentex, no index entry, no taxonomy edge, no
chaining, no settle.

The naming stage checks **every literal** the sentence contains, not its outermost
functor alone, so a rule's antecedents and consequent are reported by frame and
spelling — `functor lives_in in rule consequent (lives_in ?x cold_place) is snake_case
… write it camelCase as livesIn` (docs/naming.md).

It returns a **vector of problems**, empty when the sentence is admissible.  Each is a
map with the `:type` keyword `assert` would have thrown — `:naming`, `:not-ground`,
`:not-well-formed`, `:unknown-handle` (an `except` naming no stored sentex), `:not-range-restricted`, `:not-indexable`, `:disjunction-too-wide`, `:not-stratified`,
`:not-assertible`, `:exception-not-closed`, `:exact-present` (an exact, dated or upper-bounded start of the real
world's present, [time.md](time.md#the-real-worlds-present)), `:arg-type`, `:arg-genl`, `:inter-arg-type`,
`:disjoint`, `:functional`, `:asymmetric`,
`:anti-transitive` — a readable
`:message`, and whatever else that check knows (`:arg` / `:expected` / `:position` for an
arg breach, plus `:trigger` and `:trigger-position` for the `interArg` form, which
names the argument whose type made the constraint fire; `:cycle` for a stratification
one).  Three further types are about the *request* rather than the
knowledge: `:shape` (the context is not a symbol, the sentence is not an
s-expression, or it is a **vector** — below), `:unknown-option` (a non-map `opts`, an `opts` key `assert` does not read, a
`:strength` that is not an assertable class, or a `:direction` that is unknown, on a
non-rule, or contradicting the wrapper the sentence already carries — below; `:mismatch`
says which of those it was, and is on every `:unknown-option` the tree raises) and
`:not-checkable` (a top-level
`do/` imperative, which `check` will not run to find out what it does).  One more is
about neither the request nor the knowledge but the **KB**: `:unrecovered-kb`, which
every write entry point refuses before it reads the sentence at all, so `check` reports it
alone and first — and not at all under `*write-unrecovered?*`, where `assert` lands the
write.  The stages stop
at the first that finds anything, since each later one reads the KB assuming the earlier
ones held.

**An option key nothing reads is refused, because the default it falls back to is silent.**
`{:strenth :monotonic}` stores known-true content as a default that the first contradicting
default defeats, and `{:strength 0.7}` names a class the KB lacks, which `strength/rank-of`
scores below `:default`; so `:strength` accepts the two assertable classes only (undercutting
is `exceptWhen`'s job). `{:max-result 5}` leaves a cap off and `:bounded?` false, `{:believed
true}` returns the stored extent where the believed one was asked for, and a misspelt
`:max-derivation` runs a chain unbounded. The five kinds of entry point (bound, extent,
assert, chain, search) share one check, `core/check-opts!`, which appends the matching
clause to the refusal and then checks the value domains (`opts/bound-domains`): a string
`:max-depth`, or a non-fn `:on-progress`, is refused as `:unknown-option` instead of
throwing a bare cast error later.

`check-edit` is the same over an `edit!` batch, and each problem additionally carries
`:in` (`:add` / `:remove`), `:index` and `:entry`, so a caller can point at the line
rather than at the batch.  An `:add` is judged against the KB **as it stands**, and a
`:remove` for naming an actually stored handle (`:unknown-handle`) and for the teardown
`edit!` refuses over a KB whose belief was never built (`:unrecovered-kb`).

Three things `assert` does that `check` deliberately does not.  It does not mint a
constant for a ground reifiable NAT, which is a write: an application that already has a
term is checked as that term, and one that has none is read as the constant `assert` would
mint, holding its function's result types ([nat.md](nat.md#typing-an-application-that-is-never-minted)).
The checks do not read what a rule would conclude of the new constant.  It does not evaluate an
imperative.  And it does not chain, so a refusal raised while the sentence's rules fire —
`:pattern-too-costly` from an `exceptWhen` query — is reported by `assert` alone, which
then takes back what the call wrote (above).

## Refusing a clash

`try-assert` takes `assert`'s arguments and returns its handle, and refuses a sentence
that would open a definitional clash with believed content visible from the context.
`assert` stores such a sentence and the settle places the nogood
([nmtms.md](nmtms.md#1-order-independence)).

```clojure
(v/assert kb '(disjoint dog cat) 'CxUniverse {:strength :monotonic})
(v/assert kb '(dog Rex) 'CxUniverse)
(v/try-assert kb '(cat Rex) 'CxUniverse)
;; throws {:type :definitional-clash :violation :disjoint :sentence (cat Rex)
;;         :entailed-from nil
;;         :clashes-with [{:handle 812 :sentence (dog Rex) :context CxUniverse}]
;;         :detail {:types [cat dog]}}
```

The refusal reads fourteen things, and the call stores nothing when one of them clashes.
A check of a declaration counts a stored record that the context it reads the record
from, or a context below that one, believes. Below that context an `except` can take the
record's `defeat` out of force ([nmtms.md](nmtms.md#a-defeat-is-scoped-to-its-vantage)).

- the sentence against believed content: a `:disjoint`, `:functional`, `:asymmetric`,
  `:anti-transitive` or `:cover` clash, from the checks `assert` runs;
- a positive tuple against its functor's length (`arity/relation-length`): a tuple whose
  argument count breaks the length is `:violation :arity`, `:clashes-with` names the
  bindings stating the length, and `:detail` holds `:length` (or `:min`), `:via` (the
  predicate the length is bound on), `:route` (the `genl` edges up to it) and
  `:arguments`. `assert` stores the tuple and holds it inert
  ([taxonomy.md](taxonomy.md#arity));
- a ground binary tuple against the `irreflexive` and `anti_symmetric` marks its context
  sees on its functor or a predicate above it: a self tuple `(P a a)` is `:violation
  :irreflexive` and names the mark, and a tuple whose believed converse holds two distinct
  arguments is `:violation :anti-symmetric` and names the converse, unless both arguments
  are symbols and the write and the converse are both `:monotonic`, which merges the two.
  `:detail :pred` is the marked predicate. `assert` stores both, and the settle places
  each ([nmtms.md](nmtms.md#the-nogood-families));
- a length binding (`arity`, `arityMin`, an exact-arity class, `variable_arity`), a `genl`
  edge, or a `:monotonic` membership or `genl` edge of a metatype route
  ([taxonomy.md](taxonomy.md#arity)) against the believed positive tuples of each functor
  whose length the write moves: a stored length that the length with the write breaks,
  and the length without it does not, is `:violation :arity` when a tuple at it is
  believed. `:detail :shapes` lists `{:relation :arguments :count}` per such length, the
  count of its believed tuples, `:detail :count` the tuples and
  `:detail :relations` the relations. An `except` of a stored binding is `:violation
  :arity` too, naming the binding in `:clashes-with` and `:detail :excepted`. `assert`
  stores each write: the tuples are held inert, and the length stays bound under the
  except;
- an argument declaration (`arg`, `genlArg`, `interArg`, `interArgEqual`, `argArg`,
  `arg1` through `arg5`) naming a position past its predicate's bound length, and a
  length binding, `genl` edge or `:monotonic` metatype route whose length would strand a
  stored, believed one so: `:violation :arg-position`. For the declaration,
  `:clashes-with` names the bindings stating the length and `:detail` holds `:predicate`,
  `:position`, `:arity` and `:via`; for the write moving the length, `:clashes-with`
  names up to ten stranded declarations and `:detail :count` their number. A `genlArg` on
  an `instance_relation_predicate`, and a membership or `genl` edge making a predicate
  one over a stored, believed `genlArg` on it, are `:violation :arg-constraint-kind`,
  naming the memberships or the declarations. `assert` stores each write, and a stranded
  declaration constrains nothing
  ([taxonomy.md](taxonomy.md#the-declarations-are-checked-against-each-other));
- an `irreflexive` mark against the believed self tuples of its predicate and of the
  predicates below it that its context sees, stated in a context its context sees or
  one below it: `:violation :irreflexive`, with `:detail :count` the number of tuples and
  `:clashes-with` up to ten of them, in content order. `assert` stores the mark, and the
  settle places each tuple;
- each argument against the argument declarations its context sees, under either
  reading ([argtypes.md](argtypes.md)): a symbol holding a type the taxonomy separates
  from the declared one, a value whose kind misses it, or an application whose declared
  result is separated from it, as `:violation :arg-type`, `:arg-genl` or
  `:inter-arg-type`, and a kind outside a `quotedArg` type as `:quoted-arg-type`.
  `assert` stores each of these and holds it inert
  ([argtypes.md](argtypes.md#an-argument-that-fails-its-declared-type-is-held-inert)). `:detail :disjoint-with` names the separated type, and
  `:clashes-with` the believed membership. A declaration stated in a context below the
  sentence's is read too, and `:detail :placed-in` names that context;
- an `arg`, `genlArg`, `interArg` or `quotedArg` declaration against the believed tuples of
  its predicate and of the predicates below it through `genl`: the distinct arguments the
  tuples hold at the declared position are read, and a tuple whose argument holds a
  separated type breaks the declaration. `:detail :count` is the number of breaking
  tuples and `:clashes-with` names up to ten of them, in content order;
- a rule against the argument declarations its context sees, and an `arg`, `genlArg` or
  `quotedArg` declaration against the stored, believed rules on its predicate and the
  predicates below it: a rule variable two of the demands hold to separated types is
  `:violation :arg-variable`, with the variable and the two types under `:detail` and,
  for a declaration, the first convicted rule in content order in `:clashes-with`.
  `assert` stores the rule and holds it inert
  ([argtypes.md](argtypes.md#a-rule-whose-variable-no-term-can-fill-is-held-inert));
- each membership the sentence's argument declarations mint
  ([argtypes.md](argtypes.md)), against believed content, with the written sentence in
  `:entailed-from`;
- for a `(forced_decontextualized_predicate P)` declaration, each `(P …)` premise the
  declaration moves into CxUniverse
  ([contexts.md](contexts.md#forced_decontextualized_predicate-a-canonical-home-in-cxuniverse)),
  against believed content there. A refused move leaves the premise where it was stored;
- the sentence and those mints against each other. A member that is part of the write
  appears in `:clashes-with` without a `:handle`;
- the sentence against its complement, `(not S)` for a positive `S` and `S` for a denial,
  as a read from the context answers it: a believed `:monotonic` match whose path to the
  complement crosses only `genl` and `genlInverse` edges held at `:monotonic` is
  `:violation :complement`, and `:clashes-with` names each such match. With
  `(genl dog animal)` at `:monotonic`, a stored `(not (animal Rex))` refuses `(dog Rex)`
  and a stored `(dog Rex)` refuses `(not (animal Rex))`; a `:default` edge on the path
  refuses nothing ([inference.md](inference.md#predicate-subsumption-in-matching)). A
  forced-monotonic literal reads `:monotonic` at either written strength
  ([nmtms.md](nmtms.md#the-forced-monotonic-set)), so a denial of a believed one is
  refused. A forced-monotonic positive is never refused here, since it wins against its
  denial. A complement at `:default` refuses nothing: the pair is stored and
  `contradictions` lists it. A rebuttal whose loss the complement's strength alone decides
  is refused here, and a rebuttal the settle weighs lands. `assert` stores both;
- after the write settles, the temporal, qualitative and sign networks it moves: a region
  `(contradicts …)` the settle placed naming a sentex the write premised or concluded is
  `:violation :unsatisfiable-network`, `:clashes-with` names the region's other members
  and `:detail` holds the network entry's detail with `:context`, `:sentence` and, for a
  calculus, `:calculus`. `{:refuse-unsatisfiable? false}` skips this arm. `assert` stores
  the write and the contradiction and files the network's entry
  ([qcn.md](qcn.md#support-what-an-entailed-relation-rests-on)).

`:violation` names the clash kind and `:detail` holds that kind's own keys. Every other
refusal is `assert`'s, under its own `:type`. The complement arm reads the complement's
strength, and the `anti_symmetric` arm reads the write's and the converse's for the
merge. A `:monotonic` write that would defeat a `:default` member of any other clash is
refused too.

The check reads the written sentence, the mints placed in its own context and the
argument declarations stated below it, so four clashes still land and are placed by the
settle: a clash a rule concludes when it fires; a declaration other than those above, or
a `genl` edge other than by the length it moves, that turns stored content into a clash,
such as a `disjoint` over two types with a shared instance; a rebuttal `(not S)` of an `S` believed at `:default`; and a clash with
content that is stored and not believed. A compound argument at a declared position is
not read by the declaration check. `check` reports what `assert` refuses, and does not report the
clashes `try-assert` adds, a fact's own argument conviction among them.

**What this entry point stores depends on arrival order.** With `(dog Rex)`
stored, `(cat Rex)` is refused, and with `(cat Rex)` stored, `(dog Rex)` is refused, so the
KB holds whichever membership arrived first.

## Previewing the consequences

`check` answers whether a batch would be *admitted*.  **`preview`** answers what it
would *mean*: `(preview kb {:add […] :remove […]} opts)` returns the belief the batch
would add and the belief it would take away, and then puts the KB back exactly as it
found it.

**`edit-with-consequences!`** is the same question after the fact — `edit!`'s
`{:added :removed}` with `:believed-added` / `:believed-removed` **and `:bounded?`**
merged in, in `preview`'s entry shapes, so a caller renders a promise and its outcome
with one renderer — and knows when a cap bit, since a capped diff read as complete is
a consequence silently unreported.  `edit!`
alone reports the handles it stored, which is what the caller already said; this reports
what followed, and `:premise?` on each entry is what separates the two.  Its removed half
omits what the sweep *deleted* (there is no record left to describe) — for that, ask
`preview`, which suspends rather than retracts.  See [preview.md](preview.md).

## Being told, instead of asking again

**`watch`** turns that same diff into a feed.  `(watch kb f)` calls `f` with
`{:believed-added :believed-removed}` — `preview`'s entry shapes — after every settle that
moved belief; `(watch kb goal context f)` is a **standing query**, calling `f` only for the
entries `goal` answers and carrying the `:bindings` that answered.  Both return a token for
`unwatch`; `watchers` lists what is registered.

A batch settles once, so a batch is one call, and its halves are what
`edit-with-consequences!` reports for the same batch.  A single `assert` is one call too,
including one that mints a constant and so settles twice, and a refused one is none.  A `preview` and a `recover` are
silent, a mutation that moved no belief is silent, and a goal whose truth is not a function
of the moved region — a conjunction, an aggregate, `unknown`, `thereExists`, an evaluable,
an `ist` — is **refused** (`:not-watchable`) rather than watched for nothing, and so is
an `or`: no stored sentence unifies with a disjunction, so a watch on one would fire
never.  The read entry points refuse the same goal at the shape guard (`:shape`), a read
normalizing to one conjunction rather than a union
([canonicalization.md](canonicalization.md)).  A listener
runs after the settle, so it may write; one that throws loses its own event and nothing
else.  See [feed.md](feed.md).

## Three reads for a reader rather than a program

Everything above answers a question somebody already knows how to ask.  These three are
for the reader who does not yet: what is here, why is it not, and what changed.

**`describe` — what can I ask about `X`?**  A term's arity, the types that bind its
arguments, its relation properties, its inverse, its place in the hierarchy, its extent
count and the KB's own comment on it are nine separate reads, and the risk in taking
them one at a time is not that one is wrong but that the assembly is.  `(describe kb term
context)` is that assembly, keyed by the term's own role — predicate, type, individual or
context — so what comes back is shaped like what the term *is*.  The browser's term page
renders exactly this and computes none of it a second time ([web.md](web.md)).

Two properties matter on their own.  **It is scoped**, and that is not a
detail: an `arg` declaration, an `abducible_predicate` grant and a `comment` are each a
policy of the context that states them, so `describe` reads them from the asking context's
`genlCx` ancestor set and two vantages give two different, both-correct answers.  A read that
answered from the whole KB would report a declaration to a reader for whom it does not
bind, and nothing in the answer would say so.  And **every list is truncated, with its size
beside it** — `{:terms :total :exact? :sorted?}` for terms, `{:rows …}` for maps — because
on an imported ontology one type has nearly all of its ~114k types as subtypes
([kbs.md](kbs.md#opencyc-40-which-you-supply)), and a reader who is handed a truncated
list without its total has been told something false.

Stored content overrides `term-role`'s spelling read. A term `relation?` answers for at the
asking context (an arity of two or more, or `variable_arity`) is described as a
**predicate**, and any other node of the `genl` hierarchy as a **type**: a type *is* a unary
predicate, and no spelling separates the two ([naming.md](naming.md)). A term with neither
keeps the spelling's role, which is a display read only.

**`why-not` `{:nearest n}` — why doesn't my rule fire?**  `:not-stored` is the emptiest
answer the entry point has, and it is the one that arrives when a rule was supposed to conclude
the goal: nothing is stored, so there is no handle, no support and no defeat to report.
`{:nearest n}` runs a bounded backward search and reports the rules that came closest, each
with the antecedents the KB *can* satisfy, the ones it cannot, and the bindings the goal
forced on the rule.  `:missing` is the line to read — it is the fact nobody has asserted.
The satisfied antecedents are satisfied **together**: each is joined onto the ones before it
in the rule's canonical order, so two antecedents that hold only under different values of a
variable the goal leaves open put one of them under `:missing`.

It is **off by default** and that is deliberate: `why-not` is inexpensive enough to call in a
loop over a conflict list, and a backward search per call is not.  The bounds are
`:max-depth` (3) and `:max-ms` (2000), both overridable, and `:nearest-search` reports
which of them bit — `:complete`, `:bounded`, `:timeout`, or `:refused` where the search
would not start.  The frontier is the **node engine's** whatever `*query-engine*` is bound
to: the DFS holds its unfinished proofs on the JVM stack and unwinds them as it fails, so
there is nothing left to read, while the node engine's state is a value that outlives the
search ([inference.md](inference.md)).  A rule needing more rewrites than `:max-depth`
allows is therefore not reported, and the bound in the answer is what says so.

**`kb-diff` — what changed?**  Two KBs holding identical knowledge share not one handle:
handles are allocated in assertion order, so a reload renumbers everything and a diff keyed
on one reports a KB loaded from its own export as wholly changed.  `(kb-diff a b)` keys on
**content** — the canonical sentence, its context, its strength — and sorts every bucket
the same way, so a KB and its own text export diff empty and two runs of one comparison
print the same thing.

The four buckets are the four ways two KBs differ about one sentence: `:added`, `:removed`,
`:moved` (the same sentence at the same strength in a different context) and
`:belief-changed` (stored in both, believed in one) — the last being the difference a
comparison of stored records alone cannot see, and the one a defeated default makes.
Premises and derived sentexes are compared alike, told apart by `:premise?` on every row: a
conclusion that stopped following is a difference between two KBs even though nobody wrote
it either time.  Either side may be a **string** naming a text KB, read with `load-text!`
into an in-RAM KB of its own, which is what `lein cli diff <a> <b>` is; `kb-diff` closes
that KB before it returns.  Over the wire a string side names a KB the server serves, and
a path is refused ([operations.md](operations.md)).

What it does not compare, stated so nobody reads more into an empty answer: **justifications**
(which rule concluded a derived sentex, and from what), **provenance** (creator, timestamps,
application fields) and **handles**.  Two KBs can diff empty and differ in every one of
them; `why` is the read for the first and `provenance` for the second.

## Argument-shape contracts

**A sentence is a list; a vector is a query's conjunction.**  Both entry points are
`sequential?`, and only one of them means "one sentence": a vector goal is what `query`
and `prove` spell a **join** with (above), so the two entry points read the same brackets two
different ways.  So the write entry point refuses a top-level vector (`:shape`), which is the
one shape it could otherwise take and answer differently for — `[likes Tom Ann]` stored
the sentence `(likes Tom Ann)` and handed back to `prove` asked for a three-goal join of
`likes`, `Tom` and `Ann`, which is no solutions and no error.  `assert`, `check`,
`check-edit` and `assert-inert` share the guard; nested vectors are untouched, since the
reading that collides is the top-level one.  Write the list.

**The read entry points refuse it too**, and for the mirror reason: an entry point that answers a
*single goal* has the same two readings of one bracket, so `[likes Tom Ann]` handed to
`ask` asked about a three-goal join written where one sentence was meant, and answered
nothing rather than saying so.  `ask`, `ask?`, `ask-within`, `sentexes-matching`,
`handle-of`, `prove`, `provable?`, `prove-within`, `query`, `query?`, `query-plan`,
`search-tree`, `compare-tacticians` and
`abduce` refuse a top-level vector by name (`:shape`), carrying `:goal` — or `:conjunct`
where the vector sits *inside* a conjunction, naming which element of the join it was.
The entry points that take a conjunction on purpose still take one; what is refused is a vector
where a sentence goes.

**`assert-opt-keys`** is the set of every key `assert` / `assert-rule` reads, and a
key off it is **refused** (`:unknown-option`) rather than ignored — as is a `:strength`
outside `{:default :monotonic}`, and a non-map `opts` altogether.  The failures are
otherwise silent in the same way: the sentence lands, at a defeat class the caller did
not ask for, and a stored sentex carries no record of the class it was meant to have.
`{:strenth :monotonic}` makes known-true content defeasible; `{:strength 0.7}` names a
class the KB does not have; `(assert kb s ctx :monotonic)` names nothing at all.
`check` reports all of them (the non-map `opts` under `:unknown-option`), so a batch
critic catches them before anything is written.

**`edit-batch-keys`** is the same answer for the other batch entry point: every key an `edit`
batch may carry, which is `#{:add :remove}` and is read by `edit`, `check-edit`,
`preview` and `edit-with-consequences` alike — so the four cannot disagree about what a
batch is.  Public for the reason `assert-opt-keys` is: a caller that can ask "is this a
real key?" does not have to find out from a wrong answer.

**Every entry point holds a key set, not just these two.**  An option map is a request, and a key
an entry point does not read is a request it cannot honour — so it is refused rather than
dropped, at `forward-chain`, the extent readers (`sentexes-in-context` /
`-with-functor` / `-with-arg`), `query`, `search-tree`, `compare-tacticians`, `argue`,
`preview`, `edit-with-consequences!`, `export!`,
`import!`, `find-terms`, `abduce`, the anytime budget maps, and `open-kb`.  The failure a
key set exists to stop is not a crash but a *different answer*: `{:max-derivation n}` at
`forward-chain` ran unbounded, `{:believed true}` at an extent reader answered the stored
extent with defeated defaults in it, and an `open-kb` mount or durability key naming no
axis opened a KB other than the one asked for.  Each of those is a plausible answer to a
question nobody asked, which is the structure of failure hardest to notice from the outside.

`query`'s key set is **`query-opt-keys`**: its own dials plus the node engine's keys, which
is where everything but `:max-depth`, `:max-ms` and `:proof?` goes — and the engine reads what it
knows and ignores the rest, so an open key set there would let `{:max-deph 3}` answer
facts-only with nothing to say it had.

**A key set is what its entry point reads, never a superset.**  The two debugger reads run
`query`'s search in a fixed mode, so each holds its own: **`search-tree-opt-keys`**
(`:max-depth :strategy :node-budget :max-ms`) drops the keys that entry point overwrites or never
looks at, and **`compare-tacticians-opt-keys`** trades `:strategy` for `:tacticians`,
because that entry point sets the ordering per row.  A key set wider than its entry point is a key
accepted and then discarded — the same silent default a key set exists to refuse, one
level in.

The four backward-search entry points read the same rule the other way.  **`prove-opt-keys`**
(`:max-ms :max-depth`) is what `prove` and `provable?` take; **`ask-opt-keys`**
(`:max-ms`) is what `ask` and `ask?` take, and the missing `:max-depth` is the entry point
saying what it is — nothing in the prover registry expands a rule, so there is no
transformation depth to bound there and a `:max-depth` would be accepted and never
consulted.  Their anytime counterparts split the same way: `ask-within` reads `:max-ms` /
`:max-results` / `:max-cost` and `prove-within` the two clocks plus `:max-depth` /
`:max-term-growth`, with `resume` holding the union since it continues either.

**Beyond the key set, a bound refuses a value outside its domain.**  A key an entry point
reads still holds a value it can mean: `:max-ms` a non-negative number, `:max-depth` and the
count bounds (`:max-results`, `:max-derivations`, `:max-hypotheses`, `:node-budget`,
`:max-term-growth`, `:progress-every-ms`) a non-negative integer, `:on-progress` a function,
`:counters?` / `:believed?` a boolean.  One shared table (`vaelii.impl.opts/bound-domains`)
says what each is, so `{:max-ms "x"}`, `{:on-progress 5}` and `{:believed? "yes"}` are
`:unknown-option` with `:mismatch :bad-value` rather than a bare `ClassCastException` the
daemon answers `:internal-error`.  A bound of `0` is a request rather than a bad value — no
time, no rule expansion, realize nothing and resume, report at every opportunity — so it is
admitted wherever the entry point's own contract admits it.

### What an exhausted bound answers

The two bounds on those entry points are not the same kind of thing, and the answers differ
because of it.

`:max-depth` **prunes**: the space under the depth is genuinely exhausted, so what comes
back is the whole of what that depth admits. `(prove kb g ctx {:max-depth 2})` is a
complete answer to a smaller question, and `(provable? kb g ctx {:max-depth 2})` answering
`false` means *no derivation within two rewrites*, which is a real thing to be told.

`:max-ms` **suspends**: the search stops where it is, and what it has is a *prefix* of the
answer set. So these entry points refuse rather than return it — `:type :budget-exhausted`,
carrying `:entry-point`, the `:bound` it was given, the `:status` (`:timeout`) and `:elapsed-ms`.
A prefix handed back as an answer set is indistinguishable from the whole of a KB that
knows less, and on `ask?` / `provable?` it would be a `false` that means *we stopped
looking* rather than *the KB does not say so*. A caller who wants the prefix asks through
[`ask-within` / `prove-within`](anytime.md), which return it with a `:status` saying
exactly what it is, and `resume` continues from there.

Everywhere a key off the key set is
`:unknown-option`, and `check` reports what the writing entry point would throw.  The CLI keeps a key set of its own —
its `--` flags, refused the same way and for the same reason — since a command line is
not an option map.

**Every handle-taking fn holds one contract.**  `nil` is a question with an answer —
`handle-of` answers nil for a sentence the KB does not hold, so `(believed? kb (handle-of
kb s ctx))` is an ordinary composition — and each fn answers it gracefully: `believed?`
and `premise?` false, `sentex` / `justification` / `defeat-class` / `provenance` nil,
`supporting-justifications` / `dependent-justifications` empty, `why` a root node
`{:stored? false}`, `why-not` `:not-stored`, `add-provenance` a no-op, `retract!` a no-op.
Anything else that is not an integer handle is **refused** (`:bad-handle`), a vector
of handles included — `assert` returns a vector for a rule that polycanonicalized (a
conjunctive consequent, a disjunctive antecedent, or both), so
`(retract! kb (assert kb rule ctx))` would otherwise be a silent no-op that reads as
"there was nothing to do".  The contract covers `retract!`,
`premise?`, `believed?`, `belief-status`, `why`, `why-not`, `provenance`,
`add-provenance`, `sentex`,
`justification`, `defeat-class`, `supporting-justifications`,
`dependent-justifications`, and `edit!`'s `:remove` entries; `check-edit` reports the
same refusal as a problem (`:bad-handle`) rather than throwing it.

`vaelii.impl.spec` carries opt-in `clojure.spec` `fdef`s for the whole shape-carrying
surface (every entry point taking a handle, context, level, strength/direction, or an
option/budget map) — the shapes *inside* an option the key set admits, plus a string
where a millisecond count belongs.  Nothing runs until a caller
`(clojure.spec.test.alpha/instrument vaelii.impl.spec/public-syms)`.  They double as
machine-checked documentation.

**A trailing `!` marks an operation that is not easily reversible** — one the KB cannot
take back. Usually that means destroying or removing stored knowledge, and on
`vaelii.core` the whole list is:

| | |
|---|---|
| `retract!` | tears down premise support and everything solely resting on it |
| `edit!` | its `:remove` half runs the same teardown `retract!` does, so a batch that adds and removes is as irreversible as its removals |
| `edit-with-consequences!` | the same write, reporting what it turned out to mean |
| `replace-facts!` | an `edit!` whose `:remove` half retracts each premise of the context the new facts do not name |
| `rename-terms!`, `merge-terms!`, `remove-terms!` | an `edit!` that retracts every premise using the term; `copy-terms` retracts nothing |
| `clear!` | wipes every record and index entry |
| `clear-violations!` | empties the dropped-conclusion ledger (the drops are final either way); the `:forced-conclusion` entries `violations` reads off the stored firings stay |
| `abduce-discard!` | drops an abduction's scratch context and everything it licensed |
| `reset-settle-stats!` | clears the settle instrumentation and its histogram |
| `bulk-assert-facts!` | only adds — but on a fast path whose two preconditions the *caller* owns, so a violated one is a store the checks would have refused |
| `export!` | writes a directory tree outside the process |
| `export-text!` | the same — a directory of text files outside the process |
| `load-text!` | asserts a whole text KB; the undo is `retract!` per handle, as for any assert |
| `release-withheld!` | only adds, but empties the owed-release queue, which no call fills again for the departures it held |
| `import!` | fills the store wholesale, at the dump's own handles and bypassing the assert path; the only undo is `clear!` |
| `close!` | destroys nothing — but the KB value in hand, and every KB sharing the directory, is dead afterwards; reopening yields a new KB, not the one you held |
| `edit-records!` | adds and removes premises and changes rule directions in the records of a KB without belief, with no settle and no check that reads belief; `settle-record-edits!` is the one way to belief afterwards |
| `settle-record-edits!` | rebuilds belief over the edited records and deletes the stored justifications resting on a record the store no longer holds |
| `remove-unsupported!` | deletes the unsupported records it names, each through `retract!` |
| `mark-inert!` | writes `:inert true` into the provenance of the unsupported records it names |
| `load-foreign!` | loads a whole directory through a foreign reader plugin; the undo is `retract!` per handle, as for `load-text!` |
| `record-arg-types!` | a resumable pass that writes argument-type records into the store; what it owes is kept there until the next call resumes it |
| `request-stop!` | asks a running `record-arg-types!` pass to stop; the pass's partial progress stays in the store |
| `install-memory-guard!` | attaches a listener to the JVM's garbage collectors for the life of the process; nothing detaches it |

Inside `vaelii.impl.*` the same convention runs — `delete-sentex!`, `unindex-sentex!`,
`del-genl!`, `unmark-prop!`, `clear-records!`, `clear-index!`.

Everything that *adds* or *recomputes* is bare even though it mutates: `assert`,
`assert-rule`, `add-premise`, `register-modal-predicate`, `index-sentex`, `mark-prop`,
`forward-chain`, `settle`,
`recover`, `seal`. So the `!` is a warning about not being able to undo, not a note that a
function has effects — which is why `vaelii.core` excludes `clojure.core/assert` and
callers write `v/assert`. A `set-` that installs a value is bare for the same reason:
`set-solver` and `set-log-level` both name a setting the next call replaces, and
`log-level` reads the one in force, so turning either back is one call.

Assert known-true facts with `{:strength :monotonic}`; the default is `:default`
(most of a common-sense KB), and a default is defeasible at the edges.

`opts` on assert: `{:chain? false}` skips forward chaining, and computes none of the
seeds it would chain from, `{:max-depth n}` bounds it. A `with-deferred-settle` batch's
closing settle seeds chaining from the `genlCx` moves it settles only when a write of
the batch chained. `vaelii.host.core-context/load-into` asserts the upper layer into CxUniverse: every
file under `resources/kb/upper/`, with `core.txt` the vocabulary — every special
predicate the engine interprets (types/contexts, arg/genlArg/interArg,
disjoint/disjoint_metatype,
implies + the `set/*Rule` wrappers, the transitive/symmetric/reflexive/functional/
inverse/decontextualized_predicate metadata, `not`, `contradicts`, `ist`, and the
predicate meta-ontology (`predicate` ⊃ unary/binary/ternary + the algebraic
subtypes)), each documented by a `(comment <term> "...")` sentex so the KB
documents itself in its own representation (`core-context/comment-of` reads them back),
plus the metadata⇒predicate-type rules, and one file per domain beside it.
`vaelii.starter/load-into` (the shim over `vaelii.host.starter/load-into`) builds a
**schema-only** common-sense KB on top — types, relation definitions, and theory
rules, but **no individuals or facts**. Its declarative content lives as plain text
under `resources/kb/`, read by `vaelii.host.seed`
(`read-sentences` / `load-context`, via `clojure.edn`, so a KB file is data and can
never run code). Every sentence about a term is grouped **term-centrically** (blocks in
natural sort order), and every context file is **discovered on the classpath and loaded
on kb start** (`shipped/layer-files`), so adding a KB is dropping a file — no code
change. What stays in `starter.clj` is the *order the layers* load in. A type's file
declares it a `unary_predicate` beside its definition, in the context whose `genl` edges
make it a subtype of `thing`. `(load-into kb
{:layers [path …]})` then loads each text KB path through `load-text!`, and over a durable
store nothing wrote to since the last call skips the sources before the first whose files
changed ([operations.md](operations.md#restarting-over-a-built-store)). The context
topology is three levels, most general (top) to most specific (bottom).

**CxUniverse** is the root, seen by every context the topology wires in. It holds the
upper layer: `core.txt`, the vocabulary and the top of the ontology;
`interface-rules.txt`, the `args`→`argAndRest` twin rule; `abstract.txt`, the kinds below
the skeleton `core.txt` holds, body parts and substances,
`tangiblePartOf`/`locatedIn`/`madeOf`, and the two **type-level** relations
`typeLargerThan`/`partType`; `organism.txt`, the biological taxonomy and its disjointness;
`life.txt`, the organism relations and states; `society.txt`, the social relations;
`measure.txt`, the theory of measurement; `reflection.txt`, the expression lattice and
the use/mention vocabulary; `space.txt`, the four spatial calculi of
[space.md](space.md); `time.txt`, Allen's interval relations, the point algebra, the
calendar constructors and the event/fluent vocabulary. It is also where lifted universal
facts are stored. `vaelii.host.sync/sync!` locks CxUniverse's premises about the engine's
vocabulary to the shipped files, every `genlCx` edge excepted ([contexts.md](contexts.md#the-context-topology)).

The **middle contexts** are `kb/middle/`, each seeing CxUniverse (`CxKinship`,
`CxMereology`, `CxBiology`, `CxChange`, `CxSocial` — the rules; `CxAnatomy` and `CxSize`
— claims about kinds), and **CxWell** sees the seven, so it transitively sees the whole
ontology but two opt-in theories.
`CxNormalPhysicalConditions`, the states of matter at room temperature, and `CxTra`,
vocabulary that is generally useful but specific to one domain (the relations over
software tools, hosts, access and file paths, media resources and DNS names with the
kinds they are typed over, the perception relations, and relationship and
plural-identity vocabulary narrower than `CxSocial`'s), also sit in `kb/middle/`, and
CxWell does not see either of them: a context opts in by placing itself under one.
`CxTra` sees `CxSocial` as well as CxUniverse, so it carries `CxSocial`'s own relations
to a context placed under it.

The upper layer says what things **are**, always true, like `genl`; the middle contexts
say how they **interrelate**, where several overlapping accounts can coexist. Each middle
file wires itself in with its own `genlCx` edges, so the topology is data. A vocabulary
KB holds the upper layer alone, and a user adds a context of their own below
CxUniverse, which every context sees.
The middle theories are the defeasible defaults that state their own exception with
`exceptWhen` (birds fly except penguins; animals breathe air except fish; organisms
are alive until they are dead and awake until they are asleep; a `metal_stuff` is solid
at room temperature except mercury — five rules of one shape, differing in whether the exception
names a species, a whole class, a kind of stuff, or a state that changes) and the rules with **connected conjunctive antecedents** (antecedents sharing
a variable so they join — grandparentOf, part-location, owns-parts).

**A binary predicate says which level it relates at, unless its two ends disagree.**
`relation_kind` is a `disjoint_metatype` over `instance_relation_predicate` and
`type_relation_predicate`: `parentOf`, `northOf` and `madeOf` relate individuals; `genl`,
`disjoint`, `orthogonal`, `typeLargerThan`, `partType` and `abilityType` relate kinds. *At most* one, not
exactly one — the unmarked are those whose two ends sit at different levels, or at no
level at all (`implies` is a connective; `rewriteOf` takes either role so long as its two
sides agree; `result` and `genlResult` relate a function to a type;
`functionCorrespondingPredicate` relates a function to a predicate; `able`
relates one causal thing to an event kind). The mark is not decoration: an
`instance_relation_predicate` relates individuals, which are never subtypes, so
`try-assert` refuses `genlArg` on one (`:arg-constraint-kind`). A `type_relation_predicate` takes `genlArg` and
`arg` both: the kinds it relates are subtypes of what `genlArg` names and instances of
what `arg` names. The distinction is
what `typeToInstancePred` is stated over, and it is the difference between `(typeLargerThan
dog cat)` — dogs are bigger than cats — and a claim about two particular animals.

**Contingent data lives in the tests.** The starter ships no cast: individuals, facts,
and the worked fables hang **below CxWell** in the test-world. `test/vaelii/world.clj`
loads a cast (type memberships + natural-world facts in `CxNaturalWorld`, social
facts in a sibling `CxSocialWorld`); `test/vaelii/world_fables.clj` adds four Aesop
fables as contexts under `CxStories` (`CxLionMouse`, `CxTortoiseHare`,
`CxAntGrasshopper`, `CxCriedWolf`), each *deriving* its moral by joined
inference; `test/vaelii/world_narrative.clj` layers a **story-understanding ontology**
(types agent/event/action/goal/mental_state and relations
wants/does/brings/achieves/causes/beforeEvent/afterEvent with metadata — `causes`,
`beforeEvent` transitive; `beforeEvent`/`afterEvent` inverse — and arg, plus a forward
goal-achievement rule `wants + brings + achieves ⇒ achievesGoal`) on a new fable
`CxFoxCrow` and retrofitted onto `CxTortoiseHare`. Because `sentexes-matching` is
exact-context and a middle theory is seen by every CxWell descendant, a rule firing
over cast facts in `CxNaturalWorld` places its conclusion back there. `afterEvent`
inverts a transitively-derived `beforeEvent` as well as a direct one: `InverseProver`
hands the swapped goal back to the engine (minus itself and backchaining) rather than
matching raw facts, so an inverse composes with its partner's transitivity.

## The `violations` ledger

`violations` lists the definitional constraints a *derived* conclusion would have broken during the
last forward-chaining run, and what a bounded pass did not reach.  Each entry is
`{:violation <kind> :sentence S :context C :rule handle :run n :detail {…}}`.

**`:sentence` and `:context` are not on every entry.** An entry about a *term*, a
*pair*, a *budget*, a whole *network* or one *antecedent literal* names no one dropped
sentence: all the bounded-work notices below carry neither key, and the three network
reports and `:post-join-ambiguous` carry a `:context` with `:sentence` nil.  So a
consumer reads both with `when-let` rather
than unconditionally. `:message` is under `:detail` on every kind but `:non-confluent`
and `:aggregate`, which carry it at the top level.

### The kinds

The three tables below are the full list of kinds, and `violation_kinds_test` holds them to
the code: it scans the sources for every kind the engine can file, and fails on a kind
with no row here, on a row here naming a kind nothing files, and on a `:detail` column
that is not the keys the entry builds.  A detail cell naming no key belongs to a kind
whose entry is a *check's* problem map rather than the filing site's own, so its keys
are the check's and vary with what it found.

#### Dropped — the conclusion is not stored

A rule fired, or the engine minted content on its own behalf, and what came out could
not be admitted: no sentex, no justification, and `why-not` reduced to `:not-stored`.

| entry | means | detail |
|---|---|---|
| `:arg-type` / `:arg-genl` | an argument fails a declared constraint — `arg`'s type, or `genlArg`'s subtype floor.  A rule's conclusion convicted at its own argument is stored and held instead, as `:inert-argument`; one convicted at a function application's input is dropped here | `:arg` `:expected` `:position` `:message` |
| `:inter-arg-type` | an `interArg` conditional constraint, or an `interArgs` / `interArgAndRest` homogeneity constraint, whose trigger argument holds and whose target argument does not | `:arg` `:expected` `:position` `:trigger` `:trigger-type` `:trigger-position` `:message` |
| `:disjoint` | an application whose result type is disjoint from a type its argument position demands, before its constant is minted, so no second sentex stands for the pair | the check's problem map |
| `:not-stratified` | a derived `genl` edge or closed-extent grant would put a cycle through negation in the rule set, or a minted generator would close a generator cycle.  An edge's or a grant's entry is read off the refusal record while the cycle holds | `:cycle` `:message` |
| `:not-well-formed` | a minted sentence a special predicate's own structure check refuses | `:problems` `:message` |
| `:naming` | a minted sentence breaking a naming invariant — the spellings in docs/naming.md | `:message` |
| `:no-placement` | the join completed and no context sees the rule, every antecedent fact, and the `genl` edges the match climbed | `:rule-context` `:fact-contexts` `:subsumed` `:would-place` `:message` |
| `:mint-refused` | a conclusion naming a reifiable application with no constant yet, whose mint the assert path refused — a sentence the mint writes about the new constant that `assert` refuses | `:refusal` `:message` |
| `:post-join-ambiguous` | a post-join antecedent — an aggregate, or a computed literal reading one — answered **two ways**, so a firing taking either would conclude a different fact per arrival order.  Filed once per distinct disagreement, since the literal is re-solved on every firing attempt | `:literal` `:solutions` `:message` |
| `:not-range-restricted` / `:not-indexable` / `:disjunction-too-wide` / `:not-assertible` / `:exception-not-closed` / `:naf-not-closed` / `:quantifier-not-local` | a rule a **generator** minted that the rule checks refuse — the list both storage entry points read, so a mint owes what an author's rule owes.  `:disjunction-too-wide` is the one a *written* rule rarely reaches: an `or` the assert entry point admits is expanded away, so what is left for a mint to file is a generated rule over the alternative cap (docs/canonicalization.md) | the refusal's own keys, and `:message` |

An **arbitrable** clash is not dropped: a rule's conclusion, an argument-type mint, a
decontextualization lift's copy and an equality merge's twin are stored, and the
settle places the clash, which is what gives the loser a `why-not`.

#### Reported — nothing was dropped

| entry | means | detail |
|---|---|---|
| `:non-confluent` | two schematic equations disagree about a shared term; the normal form stays deterministic, so nothing is dropped | `:with` `:message` |
| `:inert-argument` | a stored fact, asserted or concluded by a rule, whose argument fails a declared argument type as `assert` reads it — a value under `arg`, a symbol under the constraint-only reading, a `quotedArg` kind — held in the `:out` forced set, so it is never believed (docs/argtypes.md).  Read off the held facts at each call, not filed: the entry stands while the fact is stored and convicted, and carries no `:run` | the check's problem map |
| `:inert-rule` | a stored rule, asserted or minted, that is a premise or has a justification other than a generator's firing, one of whose variables two argument constraints hold to separated types, so no term fills it: `:detail` is the `:arg-variable` conviction.  The rule is held in the `:out` forced set, so it is never believed and fires nothing (docs/argtypes.md).  Read off the held rules at each call, as `:inert-argument` is | `:variable` `:expected` `:message` |
| `:forced-conclusion` | a stored firing concluding a forced-monotonic literal, or its denial, from a rule whose antecedents are not all forced-monotonic or that has an `unknown`, `exceptWhen` or `set/defaultRule`, or through a matched stored literal that is not forced-monotonic.  The firing is held void at some reader, so it supports nothing there.  `:not-forced-monotonic` names the rule's antecedent predicates and the matched literals' predicates that are not forced-monotonic (docs/nmtms.md).  A void firing has no entry when its rule concludes the same sentex through a firing that is not void and whose handles are all IN.  Read off the stored firings at each call, not filed: the entry stands while the firing is stored and convicted, `:sentence` is the conclusion's stored spelling, and the entry carries no `:run` | `:not-forced-monotonic` `:message` |
| `:aggregate` | an aggregate prover cannot reduce an extent — values that are not numbers of one dimension, or bounds only partially ordered.  Filed once per distinct error, since a count is recomputed rather than cached | `:message` `:values` |
| `:qualitative-inconsistency` | the qualitative network visible from a context is unsatisfiable, so no goal naming a node of an unsatisfiable component is answered there | `:calculus` `:message` `:nodes` `:pairs` `:sources` |
| `:metric-temporal-mixed-dimensions` | the `temporalDistance` facts visible from a context span more than one dimension, so it gets no metric network at all | `:message` `:dimensions` `:units` |
| `:metric-temporal-inconsistency` | the metric temporal constraints visible from a context cannot all be satisfied | `:message` `:unit` `:nodes` `:pairs` `:cycle` |
| `:sign-inconsistency` | the sign facts visible from a context leave some quantity with no possible sign at all, so no sign goal is answered there | `:message` `:quantities` |

A disjointness clash between two memberships each admissible where it was written is
not filed here.  The settle places it at the contexts that see the pair whole, and
`contradictions` or `conflicts` answers it; `exposed-clashes` names every
jointly-visible pair on demand.

#### Bounded — the pass did not cover everything

So a cap never reads as full coverage. Two kinds, separate because a reader acts on
them differently, and each one entry per edge rather than one per trigger.

| entry | means | detail |
|---|---|---|
| `:context-edge-exposure-truncated` | a `genlCx` edge's own **merge**-deriving sweep, over `functional` / `functionalInArg` / `anti_symmetric`, was cut short, so pairs beyond the budget go **unmerged for this edge** | `:context` `:mark` `:budget` `:message` |
| `:genl-edge-revival-truncated` | a revived `genl` edge's **merge**-deriving sweep over its spec subtree, under a `functional` / `functionalInArg` / `anti_symmetric` mark, was cut short, so facts past the budget that arrived while the edge was OUT go **unmerged** | `:edge` `:context` `:budget` `:message` |

`:context-edge-exposure-truncated` is the one entry here filed from an assert rather
than a settle — eagerly, from the `genlCx`-edge assert that triggers
`special/equate-under-context-edge` — and its residual is narrower than every other
row's for it.  A merge this row's sweep does not reach is not derived by anything else
afterward, since nothing re-triggers on a `genlCx` edge that has already landed.
`:genl-edge-revival-truncated` is filed from a settle, by the sweep it runs for a
revived `genl` edge (`special/revived-declaration-sweeps`), and no later settle
re-examines a merge past its cut.

Why a truncation is one entry per edge rather than per trigger, and what the instance
budget bounds: docs/taxonomy.md and docs/exceptions.md.

The ledger **accumulates** — each entry carries the `:run` id of the chaining run
that filed it, so a bulk load's drops are still here at the end — and is capped at
the newest 1000.  Every drop is also logged at `:warn` as it happens.  Retracting
the ingredient of an entry does not withdraw it.  `clear-violations!` empties it.
The `:forced-conclusion` entries follow the ledger's, in content order, and are read
off the stored firings (`checks/forced-conclusion-entries`): neither the cap nor
`clear-violations!` removes one.  The `:inert-argument` and `:inert-rule` entries follow
those, in content order, read off the held facts and rules
(`checks/held-argument-entries`), and neither the cap nor `clear-violations!` removes
one either. The `:not-stratified` entries of a grant or `genl` edge dropped for a cycle
through negation come last, in content order, read off the refusal record
(`chain/stratification-entries`). Each stays while its cycle holds and leaves when the
grant or edge is stored ([naf.md](naf.md#stratification-from-both-arrival-orders)).

## Contract notes

The docstring of each var below holds its contract; the rest of what it said is here.

### Contract notes: `why-not`

  {:handle h :sentence S :context C :believed? false :reason <keyword> …}

| `:reason` | means | carries |
|---|---|---|
| `:not-stored` | no sentex has this handle | — |
| `:superseded` | an equality merge restated it under its class representative; it lost no argument and retracting the equality gives it straight back | `:superseded-by` `:rewrites` |
| `:defeated` | the target of a placed `defeat` in force at its own context, whose handles `:defeats` names and whose nogoods convict through the declarations `:grounds` names, as a clash report's do | `:contradicted-by` `:defeats` `:grounds` |
| `:withdrawn` | IN in the network, and not believed at its own context because every justification rests on a handle a placed `defeat` in force there hides; each `:withdrawn-by` entry names that handle, its context, the `:defeat` and the defeat's context under `:vantage` (docs/nmtms.md) | `:withdrawn-by` |
| `:inert` | a tuple whose length breaks its functor's, or a fact whose argument fails its declared argument type, stored and held OUT (docs/nmtms.md); or not a premise, with a mint held void while `arity/mintable-type?` refuses its type (docs/argtypes.md, "Where it does not mint"). `:conviction` is the argument check's problem map, the one `try-assert` throws as `:definitional-clash` (docs/argtypes.md). `:binding` names the length the tuple breaks, `{:length n}` or `{:min m}`, the predicate `:via` binds it and the binding handles under `:grounds` (docs/taxonomy.md, "Arity"). For a held mint, `:support` lists the justifications as `:unsupported` does, each held mint's `:verdict` `:inert` | `:binding` for a tuple, `:conviction` for an argument, `:support` for a mint |
| `:forced-conclusion` | not a premise, and a supporting justification is a firing held void, at its own context, for concluding a forced-monotonic literal from antecedents or matched literals that are not forced-monotonic (docs/nmtms.md). Each `:convicted` entry names the `:rule` and, under `:not-forced-monotonic`, the antecedent and matched-literal predicates a `forced_monotonic_predicate` declaration would make forced-monotonic; `:support` lists the other justifications as `:unsupported` does | `:convicted` `:support` |
| `:unsupported` | not a premise, and no supporting justification reads `:supports` at its own context: each entry's `:verdict` is `justification-verdicts`' reason, and `:missing` lists the handles it rests on that are OUT in the network | `:support` with `:verdict` and `:missing` |
| `:excepted` | a rule applied and its `exceptWhen` query held: under forward chaining its conclusion is stored with a guard defeat, through `:monotonic` and `:default` blockers alike (docs/exceptions.md). Or the handle is IN in the network and an `except` in force at its own context hides it or a handle every justification of it rests on; `:exceptions` names the excepts of the handle itself | `:rule` `:exception` `:via` for a rule; `:exceptions` for an `except` |
| `:closed-extent` | *(sentence arity only)* nothing stored or derived says so, **and** `(closed_extent_predicate P)` is visible here, or a `(closedExtentForArg P n v)` whose position `n` the sentence fills with `v` — so the KB is not silent about it, it says the extent is complete and this is not in it | — |

A believed handle yields `{:believed? true}` and no `:reason`.  An empty `:support`
under `:unsupported` means it never had a justification at all.  A nil handle is
`:not-stored` — the answer for a sentence the KB does not hold — while a non-handle
(a vector of handles included) is refused (`:bad-handle`), as `why` refuses it.

**`:contradicted-by` is read off the placed nogoods.**  It names the other members of
every placed `contradicts` holding a `nogood` justification on the same antecedents as
a defeat of the handle (`exc/defeat-member-sets`), including a nogood that does not
convict at that context.

A stored-but-disbelieved handle is checked for an exception first: excepted is the
more specific answer than the rest.

**The sentence arity** `(why-not kb sentence context)` exists because `exceptWhen`
produces an answer no handle can carry: a conclusion blocked through `:monotonic` facts
is never stored, so there is nothing to pass to the handle arity.  A stored sentence
delegates to that arity.  A sentence `context` stores
nothing for is looked for in the contexts `context` inherits from, most specific first
(`inherited-sentex-handle`), since `ask?` and `believed?` answer from those too.  Neither
stored, inherited nor excepted is `:not-stored`.  It takes an `(ist Ctx S)` sentence, asking after S in Ctx and
reporting it under that context (`ist-goal`).

**`{:nearest n}` answers the emptiest case.**  `:not-stored` says nothing is there, which
is exactly the answer a reader whose rule was supposed to conclude the goal cannot use.
The fourth arity `(why-not kb sentence context {:nearest n})` runs a **bounded backward
search** and reports, under `:nearest`, the n rules that came closest — each as
`{:rule :rule-sentence :satisfied :missing :bindings}`, ranked by how many antecedents
are satisfied and tied on content.  `:satisfied` holds under one binding of the variables
the goal leaves open, so `:missing` is empty only when the whole body joins.  `:missing` is the list to read: it is the antecedent
the KB has not been told.

It costs a search, which is why it is **off by default**: `why-not` is called in a loop
over a conflict list, and a backward search per call would change what the entry point costs.
The bounds are `:max-depth` (`default-nearest-depth`) and `:max-ms`
(`default-nearest-ms`), both overridable, and `:nearest-search` reports which of them
bit — `:status` is `search-tree`'s `:complete` / `:bounded` / `:timeout`, or `:refused`
where the search would not start.  `why-not-opt-keys` is the key set.

**The frontier is the node engine's, whatever `*query-engine*` is bound to.**  The DFS
prover holds its unfinished proofs on the JVM stack and unwinds them as it goes, so it
has no dead frontier left to read once it has failed; the node engine's state is a value
that outlives the search, and `search-tree` is the read of it (docs/inference.md).  So a
goal the DFS reaches and the node engine does not — one needing more rewrites than
`:max-depth` allows — has no near miss reported, and `:nearest-search`'s `:status` and
`:max-depth` are what say so.  `:nearest` is attached to `:not-stored` alone: every
other reason already names the thing that stopped it.

### Contract notes: `edit!`

All-or-nothing is against a refusal, not against a reader: a reader on another thread
sees each add and each removal as it lands.  The batch's effect as one change is the
one `watch` event it produces, or `edit-with-consequences`.

The refusal is rethrown with its own `ex-data` plus `:rolled-back true` and
`:in` / `:index` / `:entry` naming the batch line that raised it, the original hung off
it as the cause.  A throw that is not an `ex-info` is rethrown exactly as raised; the
rollback ran the same.

**A removal is the half no rollback can put back**, so every `:remove` is asked for its
refusal (`teardown-refusal` — the unrecovered-premise and unrecovered-KB cases
`retract!` throws) while nothing has been removed yet, after the adds and before the
first teardown.  Past that point the batch is committed and the removals, the settle
and the teardown sweeps run to the end.

**A rolled-back batch changes nothing a listener is told about.**  The rollback runs
with the change feed off, so it accumulates no region and the one event this entry point
delivers has nothing to say (docs/feed.md).

What `check-edit` reports for the batch's own structure, this entry point refuses **before
applying anything**: a malformed `:add` entry is `:shape` (never applied with the
junk dropped), and a `:remove` handle naming nothing stored is `:unknown-handle` —
where `retract!` of one is an ordinary zero-count answer, a *batch* naming one is a
half-applied write waiting to happen, so the whole batch is refused while nothing
has landed.  (A nil `:remove` entry stays nothing-to-remove, matching `handle-of` of
an absent sentence.)

**An unrecovered KB refuses the whole batch** (`:unrecovered-kb`), before anything is
applied.  This entry point's headline guarantee is a JTMS claim — belief that survives the
edit is never swept and rebuilt — and over an empty network there is no belief for it
to be about; what is left is "assert these unchecked, delete those unswept".

### Contract notes: term operations

`rename-terms!`, `merge-terms!`, `copy-terms` and `remove-terms!` change a term in every
premise that uses it.  Each runs as one `edit!` whose batch `vaelii.impl.term-edit/batch`
builds, and each singular form (`rename-term!`, …) takes one term.

**A use** is the term in a premise's sentence outside a quotation, the term in the
expression of a reified NAT constant the sentence names, or the term as the premise's
context.  The argument of a `(Quote …)` or a `(Quasiquote …)` is a mention and keeps its
spelling; an `(Unquote …)` hole inside a `Quasiquote` is a use.  A `quotedArg` position
(`comment`, `seeAlso`) is not a quotation, so a term written there is a use.  A term
exists when a stored sentex uses it.  A rule is restated whole, its antecedent,
consequent and `exceptWhen` query alike.

**The restatement.**  A rename or a merge writes each premise it reaches as
`export-text!` writes it, with the new term in place of the old.  The batch adds that
sentence at the original's strength and options, and removes the original.  A reified
NAT is restated through its expression, so the assert finds or mints the constant for the
new expression, and the old constant's `natFormula` row goes with its last use
([nat.md](nat.md#rename-and-remove--keeping-the-11-invariant)).  A writer-spelled
constant, one a CxUniverse premise maps to an expression whose content name is another
constant, keeps its name: the batch restates its map as written and does not expand the
constant in a premise that names it.  A meta naming a restated premise by handle (`except`,
`defeat`) is restated naming the new handle.  The adds keep the originals' assertion
order.  The application provenance of each original, less
`:creator` and `:created`, is copied to its restatement before the originals are removed,
and a failed copy rolls the whole operation back.  `:handles` maps each original's
handle to its restatement's.  An `exceptWhen` premise is written with the rule it names,
and that rule is restated only when it uses the term itself; an exception whose query
alone uses the term is restated over the rule's own record.

**A merge** is a rename onto a stored term.  A restatement the KB already holds stays one
record.  A restatement that the merge turns into a reflexive `genl` or `genlCx` edge, or a
reflexive equality, is dropped, since `check` refuses one.  A copy restates and retracts
nothing, drops the same reflexive restatements, and onto a stored term is refused as a
merge of the two would be.  A remove retracts every premise using a term and every meta
naming one, and the settle takes what they alone supported.

`term-edit-plan` answers `{:batch :restates}`, the `edit!` batch an operation runs and
the originals of each add, and writes nothing; `preview` of the `:batch` answers what the
operation would change in belief.  `check-term-edit` answers what an operation refuses
before it builds the batch, and the operation throws the first of those problems with all
of them under `:problems`:

| `:type` | the operation refuses |
|---|---|
| `:shape` | an operation other than the four, an empty or ill-typed mapping (a map, or a collection for a remove), a term mapped to itself, a target the mapping also changes, or two terms renamed to one |
| `:reserved-term` | a non-symbol, a variable, or a namespaced symbol outside `lex/` (a reified constant, a wrapper), as either term |
| `:role-change` | a new term whose spelling admits none of the roles the old one's admits ([naming.md](naming.md)): a bare lowercase word admits a predicate and a type, and a sense a type; an old term whose spelling admits no role takes any new name |
| `:shipped-term` | a rename, merge or remove of a term a form of `resources/kb/upper/` or `resources/kb/middle/` names, or of a middle context; a copy of one, or a merge into one, runs |
| `:unknown-term` | a term no stored sentex names, as the old term, or as a merge's target |
| `:term-exists` | a rename onto a stored term, which is a merge |
| `:incompatible-terms` | a merge, or a copy onto a stored term, of a relation and a type, of two arities, or of two disjoint types |

Building the batch throws `:unrestatable-sentex`, with `:handles`, when a premise to
restate, or a meta naming one, has no text form or is inert; a remove takes such a
premise.  It throws `:nat-map-outside-universe`, with `:handles`, when any of the four
operations reaches a `natFormula` premise stored in a context other than CxUniverse
([nat.md](nat.md#what-reification-does-not-cover)).  An add the engine
refuses is `edit!`'s refusal, rolled back, with `:restates` naming the originals of the
refused line.

**A rename, merge or copy keeps every belief its substitution carries.**  Before its first
deletion, the operation settles its adds and the suspension of its retractions.  Each
handle that lost belief then gets an image.  An original's image is its restatement.  Any
other record's image is the record storing its sentence and context, with reified
constants expanded, the substitution applied and each named handle replaced by its
image's.  A reflexive tuple a merge drops holds without a record.  When an image is not believed, the operation throws
`:lost-belief`, rolled back, with `:handles` naming the handles in content order.  A merge
of two terms an `irreflexive` relation links refuses so, and so does a restatement that
defeats another premise.  `check-term-edit` does not answer this refusal, and `preview` of
the plan's `:batch` names the belief the operation would take.

A plan reads the KB as it stood when it was built.  An `edit!` of its `:batch` applies no
`:lost-belief` check, and leaves unrestated a premise a write between the plan and the
edit stored.  A reader beside a running operation reads belief as each settle publishes it
([storage.md](storage.md#the-single-writer-contract)), and reads storage live, so it can
find an original and its restatement both stored until the deletions.

`opts` are `edit!`'s (`edit-opt-keys`).  `:stop?` and `:max-ms` bound an operation until
its first deletion, through the adds and the re-chain the retractions release, and a stop
there rolls the operation back as `:interrupted`.  The deletions and the settle that
follow run to their end.  No operation
restates an inert sentex.  The browser's term bar runs an operation as a job
([web.md](web.md), "The term bar").

### Contract notes: `query`

The depth may also come from `*query-options*` `:max-depth`, which is where `prove`
reads it from too — so one dynamic binding sets the depth for every read in its scope.
`opts` wins over it.  It has no default, so a depth bound nowhere stays the
no-rule-expansion answer rather than a number nobody chose.

**`{:proof? true}`** changes the result shape to `[{:bindings … :proof …}]`, one
**justification tree** per answer — the derivation the search took, reading the way
`why` does (`:goal` / `:via` / `:because`).  `why` explains a *stored* belief by
reading the JTMS; this explains an *ephemeral* one by reading the search, and the two
are deliberately one shape.  Needs a depth, since without one no rule was expanded and
there is no derivation to show.

Everything else in `opts` is the node engine's, defaulting from `*query-options*` —
`:strategy` (`vaelii.impl.tactics`), `:portfolio?`, `:auto?`, `:racers` — and is
ignored where no depth sends the query there.  That is the whole key set
(`query-opt-keys`); a key off it is refused (`:unknown-option`) rather than handed on,
since the engine would ignore it and `{:max-deph 3}` would answer facts-only with
nothing to say so.  A non-map `opts` and a `:max-depth` that is not a natural number
are refused the same way.

**A depth reaches further, never against belief.**  An answer a rule expansion produced
whose sentence names a stored sentex the JTMS holds **defeated** is not returned at any
depth, and does not feed a rule above it either — so a depth answers more than the
registry alone and never disagrees with `ask` about which side of a settled clash holds
(docs/inference.md, "Answers belief has already decided against").

Two things this is not.  `prove` is the *unbounded* backward chainer: it terminates
on the data rather than on a bound, so it answers a chain deeper than any depth you
would have guessed, at the cost of facts-and-rules only.  `sentexes-matching` is the
belief-filtered index read, and returns sentexes rather than bindings.

### Contract notes: opening, forking, ordering and reading terms

**`open-kb` releases what a failed open took.**  A throw after the durable stores resolve
(a stale-index refusal, an identity mismatch, a fork base that grew into its handles, a
`recover` over a corrupt store) returns no KB, so the exclusive lock would stay held for
the JVM's life.  `open-kb` closes the directories this call newly opened, writes no image
(an image of a partly loaded index would replace the one on disk) and rethrows the original.

**`fork`'s `:tms` does not inherit**, because the two representations are belief-identical
(`jtms_dense_oracle_test`).  The naming policy and the registered reasoners inherit, since
a fork is a hypothesis over the base's content and a different convention would answer a
different question.  The fork's belief is rebuilt by one `recover` pass over the merged
records, so taking a fork costs the recovery, not a copy of the base.  A `:columnar` index
is refused because a KV decorator would fork its roots and leave the native trie behind.

**`sort-by-content` is public** so an application ranking its own answers breaks ties on
content, as the engine does.  The default comparator walks a key in place, so no ambient
`*print-*` var can elide two distinct keys to one, and a key outside the walked shapes (a
map, a set) is ordered by its full print with the print bounds released.  The key is built
once per element, where `sort-by` builds it once per comparison.

**`terms` and `find-terms` read the term-name set**, so cost is the size of the
vocabulary.  `terms` returns a sorted vector because a sorted set loses its order over EDN.
`:limit` is a stable prefix of the unbounded answer, selected by a bounded heap
(`smallest-n`) in O(m log n) over m hits, with the same ties as the full sort.  The heap's
capacity starts at a small floor, since `n` can be a URL offset a caller controls.  A cap
that is not a positive integer would otherwise raise a bare cast error (a 500 over the
daemon) or read as no cap with `:bounded?` false, so `check-limit!` refuses it for every
entry point taking a cap.  A regex runs over a `CharSequence` that counts the characters
the matcher reads (`:pattern-too-costly`), because `find-terms` runs under the daemon's
single-writer monitor and an unbounded match would stall every write behind it; the
counter is shared across the candidates of one call and refuses past `scan-budget` with
`:scope :scan`.

**The extent readers are lazy over live state.**  A root on an imported ontology runs to
a hundred thousand records and the browser shows fifty a page, so `records-of` fetches each
record as the seq is walked.  A seq held across a write yields what is stored when it is
walked.

**`term-role` precedence.**  A namespace decides `:lexeme` outright and the name half is
not ours to read; a context name is also CapitalCamel, so `:context` wins over
`:individual`; a sense is a type, so `:sense` is reported before `:type`. A `nat/`
constant's minted name declares no role, so it answers nil.

**`close!` releases process registries.**  An in-memory `:space` stays registered until
`clear!`; an engine-allocated space (an ephemeral fork's own half, a `kb-diff` side), the
derived index of a disk-backed KB and the incremental matcher's alpha index (keyed weakly,
so a KB dropped without `close!` is also reclaimed by GC) are dropped, so a process opening
durable KBs in a loop keeps no index per finished directory.

**`set-log-level` is not a daemon op.**  It changes the process, not a KB, and the
daemon's bearer token is optional on the loopback default, so an op that turns on `:trace`
would let a socket caller spend the operator's disk.

**`with-deferred-settle` and `assert-many` are not transactions**, on purpose: an
order-insensitive loader (`seed/load-sentences`) needs the sentences that landed to stay
landed, and rolling a bulk load back costs an audit entry per premise mark.  Use `edit!`
for all-or-nothing.  The depth potential is repaired on the way out even after a throw.

**`:on-progress` at `bulk-assert-facts!`** is the load's rate: it is not `assert`'s
chaining callback, since `:chain? false` is forced.

**`sentexes-matching` and `handle-of` refuse a malformed request** (`:shape`) because nil
means "not stored" and would report a malformed request as an absence; a variable context
names every context while `handle-of` answers one handle.
