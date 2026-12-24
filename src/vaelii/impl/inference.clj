;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.inference
  "A **backward** chainer whose state is a set of nodes ordered by cost: a node is a
  whole conjunction plus everything accumulated to reach it, and expanding one is a
  single rewrite that splices a rule's antecedents in under the head unifier.  Every
  node is a canonicalized conjunction, so alpha-variant nodes are one key and a rule is
  numbered past the node's variables.  Termination is the required per-literal depth
  bound (`*max-depth*`); which node pops next is `vaelii.impl.tactics`'s policy.

  See docs/inference.md."
  (:require [clojure.set :as set]
            [clojure.walk :as walk]
            [vaelii.impl.budget :as budget]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.plan :as plan]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.rewrite-query :as rewrite-query]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.tactics :as tactics]))

(def ^:dynamic *max-depth*
  "How many rule expansions any one literal may be rewritten through, and nil by default.
  The bound is per literal: each conjunct carries its own remaining budget, decremented
  only when that conjunct is rewritten (`res/prove-from` carries one depth per frame).
  Nil refuses to start (`required-depth`): the depth a query needs is a property of the
  data, so there is no default to pick."
  nil)

(defn- required-depth
  "The depth bound for this run, or a refusal naming the choice that was not made."
  [max-depth]
  (or max-depth *max-depth*
      (throw (ex-info (str "the node engine needs a depth bound: pass :max-depth, or bind "
                           "inference/*max-depth*.  There is no default because the depth a "
                           "query needs is a property of the data, not of the engine.")
                      {:type :no-depth-bound}))))

;; ---- the node ------------------------------------------------------------
;; {:literals   [{:sentence S :depth d} …]  the conjunction still to prove, in this
;;                                          node's own canonical namespace
;;  :from       the leftmost literal this node may rewrite (see `children`)
;;  :answer-terms {the asker's var -> a term here}
;;  :guards     [{:test <closure over a rule's own names> :rule <carrying rule's handle>
;;                :terms {rule-var -> term here}}]
;;  :derived    [S …]  goals a rewrite answered (`res/defeated-index`)
;;  :conclusions [S …] rule conclusions it placed (`checks/conclusion-check`)
;;  :nvars      how many variables this node names, so a rule is numbered past them
;;  :supports   the handles of the rules expanded above
;;  :tree-depth rewrites taken
;;  :id :parent-id}

(defn- push-term
  "A term written in the namespace of the node being rewritten, moved into the child's:
  substituted through the head unifier, then renamed into the child's canonical numbering.
  A term map, not a variable map: a rewrite can ground what the asker asked about."
  [t b vm-inv]
  (sx/rename-vars (res/substitute t b) vm-inv))

(defn- push-terms [m b vm-inv]
  (persistent!
   (reduce-kv (fn [acc k t] (assoc! acc k (push-term t b vm-inv))) (transient {}) m)))

(defn- resolve-terms
  "`{name -> term}` with each term resolved against a solution — how a node's answer, or
  a guard's argument, is read out of a solution in the node's own namespace."
  [m sol]
  (persistent!
   (reduce-kv (fn [acc k t] (assoc! acc k (res/substitute t sol))) (transient {}) m)))

(defn node-key
  "The key a node is claimed under: its literals, the depths they carry, `:answer-terms`,
  the set of pending guard identities, `:derived`, `:conclusions` and the rewrite start.
  The literals are already canonical, so alpha-variant conjunctions are one key.
  `:answer-terms` keeps apart two paths that ask the same question for different answers; a
  guard's identity is its rule and its term map, never a count.  Two rewrites with the same
  residual literals and different conclusions are two nodes, since one conclusion can be
  held inert and the other not.  See docs/inference.md."
  [{:keys [literals answer-terms guards derived conclusions from] :as _node}]
  [(mapv :sentence literals)
   (mapv :depth literals)
   answer-terms
   (into #{} (map (fn [g] [(:rule g) (:terms g)])) guards)
   derived
   conclusions
   from])

;; ---- the frontier order --------------------------------------------------

(def ^:dynamic *estimate*
  "`(fn [kb strategy node] -> long)`, the number the frontier is ordered by.
  `tactics/estimate` unless a caller substitutes one.  Whatever is bound here must be an
  **ordering** and not a filter: the search visits the same nodes in every order."
  tactics/estimate)

(def ^:dynamic *strategy*
  "The strategy a session runs under when its caller names none — nil for
  `tactics/defaults`.  A tactician keyword or a strategy map (`tactics/strategy`)."
  nil)

;; ---- the priority queue --------------------------------------------------
;; Entries are `[estimate content id]` in a sorted set: estimate first, then
;; `frontier-key`, then id.  The content tie-break keeps a bounded search's answer set
;; off the order the nodes were minted in; the id keeps the comparator total, so two
;; equal entries are two entries.

(defn frontier-key
  "What the frontier orders a cost tie by: the node's residual conjunction and the literal
  index a rewrite resumes from.  Read from the node's own content, so two searches over
  the same knowledge fill the frontier the same way whatever order it arrived in."
  [node]
  [(mapv :sentence (:literals node)) (long (:from node))])

(def ^:private frontier-order
  "Estimate first, then content (`nm/compare-form` — structural, so no key is printed),
  then id.  A `Comparator` for the frontier's sorted set."
  (fn [[^long e1 c1 ^long i1] [^long e2 c2 ^long i2]]
    (let [c (Long/compare e1 e2)]
      (if (zero? c)
        (let [c (long (nm/compare-form c1 c2))]
          (if (zero? c) (Long/compare i1 i2) c))
        c))))

(defn empty-queue [] (sorted-set-by frontier-order))

(defn queue-push [q ^long est content ^long id] (conj q [est content id]))

(defn queue-pop
  "`[entry queue']`, or **nil** when the queue is empty."
  [q]
  (when-let [e (first q)] [e (disj q e)]))

;; ---- the session ---------------------------------------------------------

(defn session
  "A search over `goals` (a vector of sentences) in `context`, ready to be stepped.

  Everything the search knows is in here and nothing is captured in a closure: the
  frontier, the node registry, the results, the claimed keys, the counters.  A caller
  may hold it, read it between steps, and hand it back."
  ([kb goals context] (session kb goals context {}))
  ([kb goals context {:keys [max-depth] :as opts}]
   (let [depth (long (required-depth max-depth))
         strat (tactics/strategy (get opts :strategy *strategy*))
         ;; the root is the asker's question canonicalized, and `vm` is the only record
         ;; of what they called its variables — every answer the search finds comes back
         ;; through here
         [canon vm] (sx/canonical-conjunction (vec goals))
         root  {:literals     (mapv (fn [g] {:sentence g :depth depth}) canon)
                :from         0
                ;; the asker's variables, each pointing at the canonical variable that
                ;; now stands for it — the direction every rewrite pushes forward
                :answer-terms (set/map-invert vm)
                :nvars        (count vm)
                :guards       []
                ;; nothing has been rewritten yet, so no answer of this node is a rule
                ;; expansion's and belief has nothing to have decided against
                :derived      []
                :conclusions  []
                :supports   #{}
                :tree-depth 0
                :context    context
                :id         0
                :parent-id  nil}
         sess  {:kb          kb
                :context     context
                :max-depth   depth
                :strategy    strat
                :leaf-solver (:leaf-solver opts)
                :head-reader (:head-reader opts)
                :conclusion-check (:conclusion-check opts)
                ;; the cost model the leaf is planned by, and only ever supplied with
                ;; one — the index model is right for a stored-facts leaf (`solve-inline`)
                :est-override (:est-override opts)
                :proof?      (boolean (:proof? opts))
                :prune-dead? (not= false (:prune-dead? opts)) ; off for `why-not`'s nearest report
                ;; What belief has already defeated, read once for the whole search: a
                ;; query writes nothing, so the derived defeated set cannot move
                ;; underneath it.  nil — the common case — is the presence check that keeps every
                ;; node's `:derived` empty and this check out of the search entirely.
                :defeated    (res/defeated-index kb)
                :queue      (atom (queue-push (empty-queue) (*estimate* kb strat root)
                                              (frontier-key root) 0))
                :nodes      (atom {0 root})
                :claimed    (atom #{(node-key root)})
                :seen       (atom #{})
                :counter    (atom 0)
                ;; Set to true when the depth bound stopped a rewrite the search would
                ;; otherwise have taken (`depth-truncated?`).  Allocated only under
                ;; `:track-truncation?`, so `step!`'s candidate-rule probe is off the plain
                ;; query path — `core/query-status` asks for it, `core/query` never does.
                :truncated  (when (:track-truncation? opts) (atom false))
                ;; The transitive predicates whose closure a leaf did not enumerate for a
                ;; both-open goal (`provers/*unenumerated*`), bound around each expansion's
                ;; solve in `step!`, so every driver of this session reads one set and a
                ;; resume keeps adding to it.
                :unenumerated (provers/unenumerated-collector)
                :stats      (atom {:expanded 0 :dropped 0 :solutions 0})}]
     sess)))

(defn- claim!
  "Take `k` for this session, or report that it was already taken.  `swap-vals!` is a
  compare-and-set, so the test and the take are one step — which is what lets a later
  driver run expansions concurrently without this becoming a rewrite."
  [sess k]
  (let [[old new] (swap-vals! (:claimed sess) conj k)]
    (not (identical? old new))))

;; ---- (a) solving a node's conjunction, at depth 0 ------------------------

(defn- solve-inline
  "Every substitution that proves the node's conjunction against facts alone; rule expansion
  is for the children.

  Conjuncts run in `plan/order`, so the join is strategy-independent.  A deferred literal
  is computed through the registry and never rewritten.  `leaf-solver` answers a literal
  the search will not rewrite (nil is the stored facts); `est-override` is the cost model
  that leaf is planned by."
  [kb literals context leaf-solver est-override head-reader]
  (let [planned (plan/order kb literals context
                            {:est-override (if (some res/rule-head-step? literals)
                                             (res/rule-head-estimator est-override head-reader)
                                             est-override)})]
    (reduce (fn [sols literal]
              (mapcat (fn [b]
                        (let [g (res/substitute literal b)]
                          (cond
                            (res/rule-head-step? g head-reader)
                            (res/solve-rule-head head-reader g b)

                            (sx/deferred-literal? g)
                            (map #(merge b %) (res/solve-deferred kb g context))
                            leaf-solver
                            (map #(merge b %) (leaf-solver kb g context))
                            :else
                            (map (fn [m] (merge b (nth m 1)))
                                 (res/matches-visible kb g context)))))
                      sols))
            [res/no-bindings]
            planned)))

;; ---- (b) the residual children -------------------------------------------

(defn- ask-guard
  "Is this guard satisfied by `sol`?

  A guard is an `exceptWhen` closure written over its own rule's variable names, plus the
  terms those names now stand for here.  The solution is **augmented** with them rather
  than replaced, so a guard that also reads a name both namespaces happen to share still
  finds it.  Resolving through the solution matters: the term may be a variable this node
  only just bound."
  [{:keys [test terms]} sol]
  (test (merge sol (resolve-terms terms sol))))

(defn- collapse-repeats
  "`literals` with each repeated sentence kept once, and the index a repeat folded onto.
  A kept literal takes the largest depth of the copies folded onto it, since a deeper copy
  admits every rewrite a shallower one does.

  Returns `[kept fold slots]`.  `fold` is the smallest index in `kept` that a later copy
  folded onto, and `slots` the index in `kept` each of `literals` landed on; both are nil
  when no sentence repeated."
  [literals]
  (if (< (count literals) 2)
    [literals nil nil]
    (let [acc (reduce (fn [{:keys [out idx fold] :as acc} l]
                        (if-let [j (get idx (:sentence l))]
                          (assoc acc
                                 :out  (update-in out [j :depth] max (long (:depth l)))
                                 :fold (if fold (min (long fold) (long j)) (long j)))
                          (assoc acc
                                 :out (conj out l)
                                 :idx (assoc idx (:sentence l) (count out)))))
                      {:out [] :idx {} :fold nil}
                      literals)]
      [(:out acc) (:fold acc)
       (when (:fold acc) (mapv #(get (:idx acc) (:sentence %)) literals))])))

(defn- restates-goal?
  "Does the rewrite's residual ask the goal it replaced again, or something stronger, so
  that the parent reaches every answer of the child through a sibling?  True when a
  residual literal would answer `g`, the goal under the head unifier, as a rule consequent
  does (a `res/subsuming-unifiers` unifier binding nothing) and lands at a depth no larger
  than `goal-depth`; the collapse raised no carried literal's depth; and the child's
  `rewrite-from` reopens nothing left of the parent's `from`.

  `spliced` is the conjunction before the collapse, `slots` the collapse's map, and
  positions `i` up to `i + arity` are the residual's."
  [kb context g goal-depth from rewrite-from spliced kept slots i arity]
  (let [i     (long i)
        end   (+ i (long arity))
        depth (fn [^long p] (long (:depth (if slots (nth kept (nth slots p)) (nth spliced p)))))]
    (boolean
     (and (>= (long rewrite-from) (long from))
          (or (nil? slots)
              (every? (fn [^long p] (= (long (:depth (nth spliced p))) (depth p)))
                      (concat (range i) (range end (count spliced)))))
          (some (fn [^long p]
                  (and (<= (depth p) (long goal-depth))
                       (not (res/rule-head-step? (:sentence (nth spliced p))))
                       (some #(= res/no-bindings %)
                             (res/subsuming-unifiers kb g (:sentence (nth spliced p))
                                                     res/no-bindings context))))
                (range i end))))))

(defn- rewrite-nonground-endpoint?
  "Does `sentence` hold a nonground compound argument on a goal `rewrite-query/applicable?`
  claims?  `rewrite-query/fact-matches` resolves a ground endpoint through `rewriteOf` and
  leaves a nonground application written.  A compound endpoint another literal later binds
  matches only its instance, so the literal is not dead as written."
  [kb sentence context]
  (and (rewrite-query/applicable? kb sentence context)
       (boolean (some #(and (sequential? %) (not (sx/ground-term? %))) (rest sentence)))))

(defn- dead-literal?
  "Can nothing answer `sentence` in `context`, under any instantiation of its variables?
  True for a positive atomic literal with a non-variable symbol functor and at least two
  arguments that no rule can rewrite (`provers/candidate-rules`), no stored fact matches
  (`rewrite-query/fact-matches`), and no registered prover could answer
  (`provers/prover-answerable?`).  A deferred literal, a formula head, a dotted or negated
  sentence, a variable- or compound-functor literal, a unary literal, a nonground rewrite
  endpoint (`rewrite-nonground-endpoint?`) and a rule-head step are never dead.
  See docs/inference.md, \"A dead conjunct prunes the node\"."
  [kb sentence context]
  (and (sequential? sentence)
       (>= (count sentence) 3)
       (let [f (first sentence)]
         (and (symbol? f)
              (not (sx/variable? f))
              (not (contains? provers/formula-heads f))
              (not (sx/deferred-literal? sentence))
              (not (sx/dotted? sentence))
              (not (sx/negation? sentence))
              (not (res/rule-head-step? sentence))
              (not (rewrite-nonground-endpoint? kb sentence context))
              (empty? (provers/candidate-rules kb sentence context))
              (empty? (rewrite-query/fact-matches kb sentence context))
              (not (provers/prover-answerable? kb sentence context))))))

(defn- dead-child?
  "Does any literal of `child` answer to nothing in `context` (`dead-literal?`)?"
  [kb child context]
  (boolean (some (fn [l] (dead-literal? kb (:sentence l) context)) (:literals child))))

(defn- children
  "The nodes reachable from this one by rewriting one literal through one rule.

  Rewriting goes left to right and never backwards (`:from`), so the frontier does not carry
  every interleaving of a conjunction's rewrites.  The rule is numbered past this node's
  variables before unifying, since stored rules and nodes are both spelled `?var0 ?var1 …`.
  The child is canonicalized in turn, every term the node is accountable for is pushed into
  the new numbering, the spliced conjunction goes through `collapse-repeats`, and a child
  whose residual restates its goal is not built (`restates-goal?`)."
  [kb node context defeated head-reader conclusion-check]
  (let [{:keys [literals guards supports tree-depth from nvars answer-terms derived
                conclusions]} node]
    (for [i     (range (long from) (count literals))
          :let  [{:keys [sentence depth]} (nth literals i)]
          :when (and (>= (long depth) 1) (not (sx/deferred-literal? sentence))
                     (not (res/rule-head-step? sentence)))
          rule  (provers/candidate-rules kb sentence context)
          :let  [{:keys [antecedents consequent guard handle]} rule
                 [shifted shift-back] (sx/canonical-conjunction
                                       (into [consequent] antecedents) nvars)]
          [b head-step] (res/rule-head-matches kb sentence (first shifted) res/no-bindings
                                               context head-reader)
          :let  [conclusion (res/substitute (first shifted) b)
                 f (nm/functor conclusion)
                 constrained? (and conclusion-check
                                   (or (sx/variable? f)
                                       ((:constrained? conclusion-check) f)))
                 carry (fn [l] (update l :sentence #(res/substitute % b)))
                 resid (mapv (fn [a] {:sentence (res/substitute a b)
                                      :depth    (dec (long depth))})
                             (cond-> (vec (rest shifted)) head-step (conj head-step)))
                 spliced (-> (mapv carry (take i literals))
                             (into resid)
                             (into (map carry) (drop (inc i) literals)))
                 [mixed fold slots] (collapse-repeats spliced)
                 ;; The child resumes rewriting at `i`, the first residual literal, except
                 ;; where a copy folded onto a literal left of that position.  The literal
                 ;; a copy folded onto carries a larger depth than the parent gave it, and
                 ;; a rewrite start to the right of that literal would never spend the
                 ;; difference.  A fold left of `i` also shortens the prefix, which moves
                 ;; the first residual literal one position left per fold; `fold` is at or
                 ;; below both indices, so one `min` covers the two.
                 rewrite-from (if fold (min (long i) (long fold)) (long i))]
          :when (not (restates-goal? kb context (res/substitute sentence b) depth from
                                     rewrite-from spliced mixed slots i (count resid)))
          :let  [[canon vm] (sx/canonical-conjunction (mapv :sentence mixed))
                 vm-inv (set/map-invert vm)]]
      {:literals     (mapv (fn [l s] (assoc l :sentence s)) mixed canon)
       :from         rewrite-from
       :answer-terms (push-terms answer-terms b vm-inv)
       :nvars        (count vm)
       ;; The goal this rewrite answers is carried into the child's namespace, so the
       ;; completing node can ask belief about the answer.  The conclusion this rewrite
       ;; places forward is carried beside it, so the same node can ask the argument
       ;; conviction the forward chainer holds it inert under.  A goal belief could not
       ;; have defeated and a conclusion no declaration reaches are not recorded, so a
       ;; KB with neither carries an empty vector and no cost.
       :derived      (cond-> (mapv #(push-term % b vm-inv) derived)
                       (res/defeatable-goal? defeated sentence)
                       (conj (push-term sentence b vm-inv)))
       :conclusions  (cond-> (mapv #(push-term % b vm-inv) conclusions)
                       constrained? (conj (push-term (first shifted) b vm-inv)))
       :guards       (cond-> (mapv (fn [g] (update g :terms push-terms b vm-inv)) guards)
                       guard (conj {:test  guard
                                    ;; the carrying rule — the guard's identity in
                                    ;; `node-key`, since the closure itself has none
                                    :rule  handle
                                    ;; the rule's own names, each pointing at the term it
                                    ;; stands for once the head has been unified
                                    :terms (push-terms (set/map-invert shift-back)
                                                       b vm-inv)}))
       :supports     (cond-> supports handle (conj handle))
       ;; the one rewrite that produced this child, in the *parent's* namespace — which
       ;; is the namespace the parent's own literals are written in, so a walk up
       ;; `:parent-id` replays the derivation without re-deriving anything.  One small
       ;; map per node against a node registry that already holds every node: the proof
       ;; is a read of the search's state rather than a second structure beside it.
       ;; `:push` is the same pair every other term here travels through — two map
       ;; references, no new allocation, and what lets a proof replay put every level of
       ;; the tree in one namespace instead of one per node.  `:slots` is the
       ;; collapse's map from each spliced position to the literal it landed on, nil
       ;; when nothing folded; `:arity` stays, since a nil `:slots` does not give it
       :rewrite      (cond-> {:rule handle :at i :arity (count resid) :slots slots :goal sentence
                              :push [b vm-inv]}
                       head-step (assoc :head-step? true))
       :tree-depth   (inc (long tree-depth))
       :context      context})))

;; ---- reading the proof back out ------------------------------------------

(defn- node-chain
  "`node` and every node above it, **root first** — one walk up `:parent-id`."
  [nodes node]
  (loop [n node, acc ()]
    (if-let [p (get nodes (:parent-id n))]
      (recur p (conj acc n))
      (vec (cons n acc)))))

(defn- rule-display
  "The rule sentex's sentence with the author's variable names back, for a proof to read
  the way it was written.  nil when the handle names nothing (a retracted rule)."
  [kb handle]
  (when-let [sx (and handle (p/get-sentex (:records kb) handle))]
    (sx/authored-sentence sx)))

(defn proof-tree
  "Why this node's conjunction follows: the derivation the search took, read back out of the
  state.  A vector, one tree per conjunct of the query:

      {:goal S :via :rule :rule <handle> :sentence <the rule, as written>
       :because [ <the same map, per antecedent> ]}
      {:goal S :via :leaf}                     a literal the search never rewrote

  The proof is a replay of `:parent-id`; `:slots` says where each spliced literal landed, and
  sentences carry the node's canonical variables.  `:because` reads as `core/why` does, about
  something merely derived."
  [kb {:keys [nodes]} node]
  (let [ns    @nodes
        chain (node-chain ns node)
        ;; `forest` is the proof so far, one tree per conjunct; `paths` holds, per literal
        ;; of the *current* node, the leaves in it that literal stands for, so a rewrite
        ;; knows what to grow
        forest (mapv (fn [l] {:goal (:sentence l) :via :leaf})
                     (:literals (first chain)))
        paths  (mapv (fn [i] [[i]]) (range (count forest)))]
    (loop [forest forest, paths paths, cs (rest chain)]
      (if-let [c (first cs)]
        (let [{:keys [rule at arity slots goal push head-step?]} (:rewrite c)
              [b vm-inv] push
              at    (long at)
              arity (long arity)
              body-arity (- arity (if head-step? 1 0))
              here  (nth paths at)
              lits  (:literals c)
              ;; each leaf being rewritten becomes a rule node — still in the *parent's*
              ;; namespace, like everything else in the forest
              node  (cond-> {:goal goal :via :rule :rule rule :because []}
                      rule (assoc :sentence (rule-display kb rule)))
              grown (reduce #(assoc-in %1 %2 node) forest here)
              ;; …then the whole forest moves into the child's, so one `?var0` means one
              ;; thing across the finished tree rather than one thing per level
              moved (walk/postwalk (fn [x]
                                     (if (and (map? x) (contains? x :goal))
                                       (update x :goal push-term b vm-inv)
                                       x))
                                   grown)
              landed (fn [j] (if slots (nth slots j) j))
              kids  (mapv (fn [k] {:goal (:sentence (nth lits (landed (+ at k)))) :via :leaf})
                          (range body-arity))
              ;; one entry per spliced position, then merged onto the literal each landed on
              spliced (-> (subvec paths 0 at)
                          (into (map (fn [k]
                                       (if (< k body-arity)
                                         (mapv #(into % [:because k]) here)
                                         [])))
                                (range arity))
                          (into (subvec paths (inc at))))]
          (recur (reduce #(assoc-in %1 (conj %2 :because) kids) moved here)
                 (if slots
                   (reduce-kv (fn [acc j ps] (update acc (nth slots j) into ps))
                              (vec (repeat (count lits) []))
                              spliced)
                   spliced)
                 (rest cs)))
        forest))))

;; ---- stepping ------------------------------------------------------------

(defn- rewritable?
  "Would any candidate rule's consequent unify with `sentence` in `context` — the unify
  half of `children`'s rewrite test.  The consequent is shifted past the node's `nvars`,
  as `children` shifts the whole rule, so the two `?varN` namespaces do not collide."
  [kb sentence context nvars head-reader]
  (boolean (some (fn [rule]
                   (let [[shifted _] (sx/canonical-conjunction [(:consequent rule)] nvars)]
                     (seq (res/rule-head-matches kb sentence (first shifted)
                                                 res/no-bindings context head-reader))))
                 (provers/candidate-rules kb sentence context))))

(defn- depth-truncated?
  "Did the depth bound stop a rewrite this node would otherwise have taken?  True when a
  live literal at index ≥ `:from` is at depth 0, is not a deferred literal, and has a
  candidate rule that unifies — the exact case `children`'s `(>= depth 1)` filter drops.
  Read only under `:track-truncation?`."
  [kb {:keys [literals from nvars]} context head-reader]
  (boolean
   (some (fn [{:keys [sentence depth]}]
           (and (< (long depth) 1)
                (not (sx/deferred-literal? sentence))
                (not (res/rule-head-step? sentence))
                (rewritable? kb sentence context nvars head-reader)))
         (subvec literals (long from)))))

(defn- node-solutions
  "The solutions `node`'s conjunction has against the leaf, in the asker's variables.  Each
  answer passes the node's guards, belief's defeats and the argument convictions the
  forward chainer holds a conclusion inert under.  The walk records nothing, so a `step!`
  stopped inside it leaves the session as it found it."
  [kb node context leaf-solver est-override defeated head-reader conclusion-check]
  (->> (solve-inline kb (mapv :sentence (:literals node)) context leaf-solver est-override head-reader)
       (filter (fn [s] (every? #(ask-guard % s) (:guards node))))
       (map res/resolve-bindings)
       ;; A rewrite above answered a goal; belief may already have decided against that
       ;; answer, and the proving levels agree with belief (`res/defeated-answer?`),
       ;; asked here where the argument is complete.
       (remove (fn [s]
                 (and (seq (:derived node))
                      (some #(res/defeated-answer?
                               kb defeated (res/substitute % s) context)
                            (:derived node)))))
       ;; A rule's conclusion is not an answer where the forward chainer holds it inert
       ;; for an argument conviction, asked at the same moment and skipped when the
       ;; node recorded none.
       (remove (fn [s]
                 (and (seq (:conclusions node))
                      conclusion-check
                      (some #((:convicted? conclusion-check) (res/substitute % s))
                            (:conclusions node)))))
       ;; the node solves in its own namespace; `:answer-terms` says what
       ;; each of the asker's variables now stands for here, so reading the
       ;; answer out is resolving those terms and nothing more.  A rule's own
       ;; scratch variables are named by nothing in that map, which is the
       ;; whole of why they never reach an answer
       (map #(resolve-terms (:answer-terms node) %))
       vec))

(defn step!
  "Expand the cheapest node: solve its conjunction inline, claim and enqueue its children, and
  return the solutions it completed, a vector, empty when it completed none.  **nil** when the
  frontier is empty.

  Solutions are run past the node's guards, projected onto the query's variables and deduped
  against everything already returned.  Under `:first-result?` a productive node builds no
  children; a dead child is not enqueued (`dead-child?`).  `dl` is the `System/nanoTime`
  instant a leaf's walk stops at; a node the deadline or the heap mark (`caches/heap-critical?`)
  stops returns as `::budget/interrupted`.  An interrupted thread throws before expanding."
  ([sess] (step! sess nil))
  ([{:keys [kb context queue nodes counter stats seen strategy leaf-solver est-override
            proof? prune-dead? defeated truncated unenumerated head-reader conclusion-check]
     :as sess}
    dl]
   ;; An interrupted thread stops here, between two expansions, with the session intact:
   ;; nothing else in the search reads the flag, and a cancelled future would otherwise
   ;; run its search to the depth bound.  `Thread/interrupted` clears the flag, as a
   ;; thrown `InterruptedException` does.
   (when (Thread/interrupted)
     (throw (InterruptedException. "the node engine's search was interrupted")))
   (let [q0 @queue]
     (when-let [[[_ _ id] q'] (queue-pop q0)]
       (reset! queue q')
       (if (and dl (caches/heap-critical?))
         (do (reset! queue q0) ::budget/interrupted)
         ;; One node expansion is one search step, so it is the scope the transitive-closure
         ;; memo and the held resident values belong to: the inline join below solves a literal
         ;; once per binding of its join variable, which is exactly the repetition the memo
         ;; collapses.  `sols` is reduced to a vector inside, so nothing lazy escapes.
         (observe/with-search-scope
           (let [node  (get @nodes id)
                 ;; The depth bound's one silent failure mode, made observable: a rewrite
                 ;; site this node reached and the bound refused (`depth-truncated?`).  Off
                 ;; entirely unless the session asked for it, and skipped once a prior node
                 ;; already found one — a report needs the bit set, not every place it was set.
                 _     (when (and truncated (not @truncated) (depth-truncated? kb node context head-reader))
                         (reset! truncated true))
                 found (budget/interruptible
                        dl #(binding [provers/*unenumerated* unenumerated]
                              (node-solutions kb node context leaf-solver est-override defeated
                                              head-reader conclusion-check)))]
             (if (identical? ::budget/interrupted found)
               (do (reset! queue q0) found)
               (let [;; Dedup keys on the **bindings**, with or without a proof: two
                     ;; derivations of one answer are one answer, and the proof returned is
                     ;; the first one found.  A caller wanting every derivation wants the
                     ;; search tree, not this seq.
                     sols (reduce (fn [acc s]
                                    (let [[old new] (swap-vals! seen conj s)]
                                      (if (identical? old new)
                                        acc
                                        (conj acc (if proof?
                                                    {:bindings s
                                                     :proof    (proof-tree kb sess node)}
                                                    s)))))
                                  [] found)
                     paid (boolean (seq sols))
                     bias (tactics/child-bias strategy paid)]
                 (when-not (and (:first-result? strategy) paid)
                   (doseq [kid (children kb node context defeated head-reader conclusion-check)
                           :when (or (not prune-dead?)
                                     (not (dead-child? kb kid context)))]
                     (if (claim! sess (node-key kid))
                       (let [kid-id (swap! counter inc)
                             kid    (assoc kid :id kid-id :parent-id id)]
                         (swap! nodes assoc kid-id kid)
                         (swap! queue queue-push (+ (long (*estimate* kb strategy kid)) (long bias))
                                (frontier-key kid) kid-id))
                       (swap! stats update :dropped inc))))
                 (swap! stats (fn [s] (-> s (update :expanded inc)
                                          (update :solutions + (count sols)))))
                 sols)))))))))

(defn search-seq
  "The session's solutions, lazily — one node expanded per pull, so a consumer that
  stops reading stops the search.  A node that completes nothing costs the consumer
  nothing but does advance the search: one pull runs `step!` until a node yields, so a
  wide unproductive stretch is inside one element.  A **deadline** therefore cannot be
  held between elements of this seq; `search-within` is the bounded drive."
  [sess]
  (lazy-seq
   (loop []
     (let [r (step! sess)]
       (cond
         (nil? r) nil
         (seq r)  (concat r (search-seq sess))
         :else    (recur))))))

(defn search-within
  "Drive `sess` under `budget` (`:max-ms` and `:max-results`) and return `budget/collect`'s
  partial-result contract.

  The bounds are checked before every node expansion, so the deadline stops the drive within
  one expansion.  The session is the continuation: `:resume` drives it further under a fresh
  budget, and solutions completed past a `:max-results` cap ride it as `pending`.  See
  docs/anytime.md."
  ([sess budget] (search-within sess budget [] false))
  ([sess budget pending unbounded-first?]
   (budget/check-budget! budget)
   (let [max-results (:max-results budget)
         dl          (budget/deadline budget)
         start       (System/nanoTime)]
     (loop [pending (vec pending), acc (transient []), unbounded? unbounded-first?]
       (cond
         (and max-results (>= (count acc) (long max-results)))
         (budget/from-batch (persistent! acc) :capped start
                            (fn [b] (search-within sess b pending unbounded?)))

         (and dl (>= (System/nanoTime) (long dl)))
         (budget/from-batch (persistent! acc) :timeout start
                            (fn [b] (search-within sess b pending unbounded?)))

         (seq pending)
         (recur (subvec pending 1) (conj! acc (nth pending 0)) unbounded?)

         :else
         (let [r (step! sess (when-not unbounded? dl))]
           (cond
             (nil? r)
             (budget/from-batch (persistent! acc) :complete start nil)

             (identical? ::budget/interrupted r)
             (budget/from-batch (persistent! acc) :timeout start
                                (fn [b] (search-within sess b [] true)))

             :else
             (recur (vec r) acc false))))))))

(defn- run-one
  "One search, under one strategy — the whole engine, and what every mode below drives.
  `:max-results` stops the search once that many solutions are in hand.  `:max-ms` drives
  it through `search-within`, and reaching the clock throws an ex-info carrying
  `::timeout`, which ends a portfolio race as any racer's throw does."
  [kb goals context opts]
  (let [sess (session kb goals context opts)]
    (if (:max-ms opts)
      (let [{:keys [results status elapsed-ms]}
            (search-within sess (select-keys opts [:max-ms :max-results]))]
        (when (= :timeout status)
          (throw (ex-info "the node engine's search reached its clock"
                          {::timeout true :elapsed-ms elapsed-ms})))
        results)
      (let [xs (search-seq sess)]
        (vec (if-let [n (:max-results opts)] (take n xs) xs))))))

(def default-racers
  "The tacticians a portfolio races when the caller names none: the shipped ordering, a
  dive, and level order.  Three orderings that disagree about everything, which is the
  only property a racer set needs."
  [:cost :depth-first :breadth-first])

(defn- answer-bindings
  "A `step!` solution's bindings, whether it came bare or wrapped beside a proof.  A
  binding map's keys are the query's variables, so `:bindings` names a slot only the
  wrapped shape has."
  [s]
  (if (and (map? s) (contains? s :bindings)) (:bindings s) s))

(defn portfolio-solutions
  "Race several tacticians over `goals` and return the union of their answers.

  Each racer is a complete search, so the union equals any single racer's answer set and the
  portfolio buys latency under a bound.  Incomplete strategies are refused.  A query writes
  nothing, so each racer touches its own session's atoms and reads the belief the caller
  reads.  The union is deduped on the bindings, as `step!` is."
  ([kb goals context] (portfolio-solutions kb goals context {}))
  ([kb goals context opts]
   (let [base   (tactics/strategy (get opts :strategy *strategy*))
         racers (get opts :racers default-racers)
         live?  (or observe/*live* (observe/hold-owner? (:clock kb)))]
     (when-not (tactics/complete? base)
       (throw (ex-info (str "a portfolio races complete searches only — the strategy in"
                            " force sets :first-result? "
                            (pr-str (:first-result? base))
                            ", which stops the search rather than steering it.  Drop"
                            " :first-result? to race it, or run it on its own")
                       {:type :incomplete-racer :strategy base})))
     (let [states (mapv (fn [_] [(atom :new) (promise)]) racers)
           runs   (mapv (fn [t [state done]]
                          ;; `tactics/with-tactician`, not `assoc`: a normalized strategy
                          ;; carries all three signs, and `strategy` lets an explicit sign
                          ;; win over the tactician's — so re-pointing one by `assoc` would
                          ;; race three copies of the base ordering under three names
                          (future
                            (when (compare-and-set! state :new :running)
                              (try
                                (binding [observe/*handle-cache*            nil
                                          kb/*chain-authoritative-functors* nil
                                          observe/*write-record*            nil
                                          observe/*live*                    live?]
                                  (run-one kb goals context
                                           (assoc opts :strategy
                                                  (tactics/with-tactician base t))))
                                (finally (deliver done true))))))
                        racers states)]
       ;; a racer that throws ends the race, and the rest are cancelled, since nothing would
       ;; consume their answers.  A caller reading live belief also waits for each started
       ;; racer to stop, so none reads that belief after the caller writes again
       (try
         (first (reduce (fn [[acc seen] s]
                          (let [k (answer-bindings s)]
                            (if (contains? seen k)
                              [acc seen]
                              [(conj acc s) (conj seen k)])))
                        [[] #{}]
                        (mapcat deref runs)))
         (catch Throwable t
           (run! future-cancel runs)
           (when live?
             (doseq [[state done] states]
               (when-not (compare-and-set! state :new :skipped) @done)))
           (throw t)))))))

(defn solutions
  "Every solution of `goals` in `context`, as `prove` returns them — a vector of binding
  maps over the query's variables, deduped.

  `opts` carries `:max-depth`, `:strategy` (`tactics/strategy`), `:portfolio?` to race
  the default racers, `:auto?` to let `tactics/auto-strategy` pick, and `:max-results`.
  An explicit `:strategy` answers `:auto?`.  Neither a portfolio nor an auto pick is an
  anytime mode; `core/prove-within` drives `search-seq` directly."
  ([kb goals context] (solutions kb goals context {}))
  ([kb goals context opts]
   (let [pick (when (and (:auto? opts) (not (:strategy opts)))
                (tactics/auto-strategy kb goals context (required-depth (:max-depth opts))))
         opts (cond-> opts (and pick (not= :portfolio pick)) (assoc :strategy pick))]
     (cond->> (if (or (:portfolio? opts) (= :portfolio pick))
                (portfolio-solutions kb goals context opts)
                (run-one kb goals context opts))
       (:max-results opts) (into [] (take (:max-results opts)))))))

(defn tree-stats
  "The search tree as data once (or while) it is running: how many nodes were built and
  expanded, how many arrivals the claimed-key set dropped, how many solutions were
  completed, and how deep the rewriting went."
  [{:keys [nodes claimed stats queue]}]
  (let [ns (vals @nodes)]
    (merge @stats
           {:nodes     (count ns)
            :claimed   (count @claimed)
            :frontier  (count @queue)
            :max-depth (reduce max 0 (map :tree-depth ns))})))

(defn unenumerated
  "`sess`'s collector as `provers/unenumerated-report`'s two keys: `:unenumerated`, the
  transitive predicates whose closure a both-open goal in the search did not enumerate,
  and `:unenumerated-in-guards`, those of them recorded inside an `unknown` or
  `exceptWhen` evaluation, where the missed pair can admit an answer (docs/inference.md)."
  [sess]
  (provers/unenumerated-report (:unenumerated sess)))

(defn search-report
  "One node-engine search over `goals`, driven to completion and reported:

      {:answers                 <vector of binding maps, `solutions`' own>
       :truncated?              <bool>   the depth bound stopped a rewrite
       :timeout?                <bool>   `opts`' `:max-ms` passed
       :time-to-first-answer-ms <double|nil>
       :total-time-ms           <double>
       :stats                   <tree-stats>
       :unenumerated            <vector>
       :unenumerated-in-guards  <vector>}

  `:truncated?` is conservative: a shallower branch may have answered a cut one."
  [kb goals context opts]
  (let [pick (when (and (:auto? opts) (not (:strategy opts)))
               (tactics/auto-strategy kb goals context (required-depth (:max-depth opts))))
        opts (cond-> (assoc opts :track-truncation? true)
               (and pick (not= :portfolio pick)) (assoc :strategy pick))
        sess (session kb goals context opts)
        dl   (budget/deadline opts)
        start (System/nanoTime)
        done (fn [acc first-ns timeout?]
               (merge {:answers                 (persistent! acc)
                       :truncated?              (boolean (some-> (:truncated sess) deref))
                       :timeout?                timeout?
                       :time-to-first-answer-ms (when first-ns (/ (double first-ns) 1e6))
                       :total-time-ms           (/ (double (- (System/nanoTime) start)) 1e6)
                       :stats                   (tree-stats sess)}
                      (unenumerated sess)))]
    (loop [acc (transient []), first-ns nil]
      (let [r (if (and dl (>= (long (budget/now)) (long dl))) ::budget/interrupted (step! sess dl))]
        (cond
          (nil? r)                              (done acc first-ns false)
          (identical? ::budget/interrupted r)   (done acc first-ns true)
          (empty? r)                            (recur acc first-ns)
          :else (recur (reduce conj! acc r) (or first-ns (- (System/nanoTime) start))))))))

;; ---- the search as data, for a debugger ----------------------------------

(def default-node-budget
  "How many node expansions `search-tree` drives before it stops and reports the tree
  **bounded**.  It bounds the work, not the render: a depth bound alone does not stop a
  wide frontier.  A run that hits it has not lost answers the way a depth bound does."
  2000)

(defn- node-data
  "One finished node as serializable data: its id and parent, how deep in the tree it sits,
  the itemized estimate that ordered it (`tactics/estimate-breakdown`), the one rewrite
  that produced it (nil for the root — the literal it replaced, the rule handle, and the
  rule as written), the answers that came off it, and how many guards it carries.  Read
  out of the node the search already built — no second structure beside it."
  [kb strat results node]
  (let [{:keys [id parent-id tree-depth rewrite guards]} node]
    (cond-> {:id         id
             :parent-id  parent-id
             :tree-depth tree-depth
             :estimate   (tactics/estimate-breakdown kb strat node)
             :results    (mapv answer-bindings (get results id))
             :guards     (count guards)}
      rewrite (assoc :rewrite {:goal     (:goal rewrite)
                               :rule     (:rule rewrite)
                               :sentence (rule-display kb (:rule rewrite))}))))

(defn- finish-tree
  [kb sess strat goals answers results status]
  (merge
   {:goals    (vec goals)
    :context  (:context sess)
    :strategy (:tactician strat)
    :status   status
    :bounded? (not= :complete status)
    :answers  answers
    :nodes    (mapv #(node-data kb strat results %) (sort-by :id (vals @(:nodes sess))))
    :stats    (tree-stats sess)}
   (unenumerated sess)))

(defn search-tree
  "Run a bounded backward search for `goals` in `context` and return the tree the run built as
  plain data.  The read behind the inference debugger.

  The work is bounded by `:max-depth` (required), `:node-budget` (`default-node-budget`) and
  an optional `:max-ms` that reports `:timeout`.  Pass the same `:leaf-solver` /
  `:est-override` as `query`.

  Returns `{:goals :context :strategy :status :bounded? :answers :nodes :stats :unenumerated
  :unenumerated-in-guards}`; `:status` is `:complete`, `:bounded` or `:timeout`.  `:nodes` is
  every node as `node-data`, in allocation order.  Read-only."
  ([kb goals context] (search-tree kb goals context {}))
  ([kb goals context {:keys [node-budget max-ms] :as opts}]
   (let [sess     (session kb (vec goals) context (assoc opts :proof? true))
         strat    (:strategy sess)
         queue    (:queue sess)
         budget   (long (or node-budget default-node-budget))
         deadline (budget/deadline {:max-ms max-ms})]
     (loop [answers [], results {}, expanded 0]
       (let [entry (first @queue)]
         (cond
           (nil? entry)
           (finish-tree kb sess strat goals answers results :complete)

           (>= expanded budget)
           (finish-tree kb sess strat goals answers results :bounded)

           (and deadline (>= (long (budget/now)) (long deadline)))
           (finish-tree kb sess strat goals answers results :timeout)

           :else
           ;; a frontier entry is `[estimate content id]`, and the tree is keyed by node
           (let [nid  (long (nth entry 2))
                 sols (step! sess deadline)]
             (cond
               (identical? ::budget/interrupted sols)
               (finish-tree kb sess strat goals answers results :timeout)

               (nil? sols)
               (finish-tree kb sess strat goals answers results :complete)

               :else
               (recur (into answers (map #(assoc % :node nid)) sols)
                      (cond-> results (seq sols) (assoc nid sols))
                      (inc expanded))))))))))

(def default-compare-tacticians
  "The tacticians `compare-tacticians` runs when the caller names no subset: the shipped
  default and three orderings that disagree with it and each other.  Enough spread to show
  the answer set is the *same* across genuinely different searches — the property the page
  asserts rather than assumes."
  [:ground-first :cost :depth-first :breadth-first])

(defn- compare-row
  [t sess answers status ms]
  (let [u (unenumerated sess)]
    (merge (tree-stats sess)
           u
           {:tactician t
            :status    (if (and (= :complete status) (seq (:unenumerated u))) :incomplete status)
            :ms        ms
            :answers   (into #{} (map answer-bindings) answers)})))

(defn compare-tacticians
  "Run `goals` in `context` under each of several tacticians, each to completion (bounded),
  and return one row per tactician: its `tree-stats`, its wall-clock `:ms`, its `:status` and
  its `:answers` set.  Every tactician reorders a complete search, so the answer sets must be
  identical.

  Bounded as `search-tree` is: `:node-budget` per run and an optional `:max-ms` for the whole
  call.  A tactician named twice runs once.  Pass `query`'s `:leaf-solver` / `:est-override`."
  ([kb goals context] (compare-tacticians kb goals context {}))
  ([kb goals context {:keys [tacticians node-budget] :as opts}]
   (let [ts       (distinct (or (seq tacticians) default-compare-tacticians))
         budget   (long (or node-budget default-node-budget))
         deadline (budget/deadline opts)]
     (mapv
      (fn [t]
        (let [sess     (session kb (vec goals) context (assoc opts :strategy t :proof? false))
              queue    (:queue sess)
              t0       (System/currentTimeMillis)
              elapsed  (fn [] (- (System/currentTimeMillis) t0))]
          (loop [answers [], expanded 0]
            (let [entry (first @queue)]
              (cond
                (nil? entry)
                (compare-row t sess answers :complete (elapsed))

                (>= expanded budget)
                (compare-row t sess answers :bounded (elapsed))

                (and deadline (>= (long (budget/now)) (long deadline)))
                (compare-row t sess answers :timeout (elapsed))

                :else
                (let [sols (step! sess deadline)]
                  (cond
                    (identical? ::budget/interrupted sols)
                    (compare-row t sess answers :timeout (elapsed))

                    (nil? sols)
                    (compare-row t sess answers :complete (elapsed))

                    :else
                    (recur (into answers sols) (inc expanded)))))))))
      ts))))
