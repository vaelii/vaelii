;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.wff
  "Well-formedness checks for the special predicates, each returning a seq of problem
  strings `assert` throws on.  The `:wff` column of `vaelii.impl.special`'s table assigns
  a check to each functor (`special/wff-problems`).  `negation-cycle` and
  `genl-negation-cycle` find a cycle through negation in the rule set.  See
  docs/taxonomy.md, \"Well-formedness\", and docs/exceptions.md, \"Stratification\"."
  (:require [clojure.string :as str]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.rewrite :as rewrite]
            [vaelii.impl.taxonomy :as tax]))

(defn- name-problems
  "One problem per occupant of `xs`, a run of positions that name a type, a predicate or a
  function, that cannot name one: an individual, read off its spelling, and a value
  (`nm/value?`), which denotes itself.  A compound and a reified `nat/` constant pass.
  `why` ends each message."
  [why xs]
  (keep (fn [x]
          (cond (nm/individual? x) (str x " is an individual; " why)
                (nm/value? x)      (str (pr-str x) " is a value; " why)))
        xs))

(defn- relation-name-problems
  "`name-problems` for positions that name a relation, a predicate or a function: a
  `…Fn` symbol (`nm/function-spelled?`) passes, whether or not its declaration has
  arrived.  A type slot keeps refusing one."
  [why xs]
  (name-problems why (remove nm/function-spelled? xs)))

(defn- shaped-problems
  "The leading refusals of a sentence over named types: `arity-msg` when `arity-ok?` is
  false, then `name-problems` of `xs` with `why`."
  [arity-ok? arity-msg why xs]
  (cond-> []
    (not arity-ok?) (conj arity-msg)
    :always         (into (name-problems why xs))))

(defn- sees-genl-path?
  "Does `context` see a `genl` path from `sub` up to `super` (`tax/genl?`)?  A scoped path
  is a global one, and the global walk reads no index, so it runs first and the scoped
  read runs only on a pair it admits."
  [tax sub super context]
  (and (tax/genl?-global tax sub super) (tax/genl? tax sub super context)))

(defn genl-problems
  "The refusals of the `genl` sentence `s` asserted in `context`.  The cycle test reads the
  edges `context` sees: an edge whose reverse path only another context sees is stored
  (docs/taxonomy.md)."
  [tax [_ sub super :as s] context]
  (cond-> (shaped-problems (= 3 (count s)) "genl takes two arguments" "genl relates types" [sub super])
    (= sub super)          (conj (str sub " genl itself"))
    (and tax (not= sub super) (sees-genl-path? tax super sub context))
    (conj (str "genl " sub " " super " creates a cycle (" super
               " is already a subtype of " sub " in " context ")"))))

(defn genlCx-problems
  "The refusals of the `genlCx` sentence `s`.  The cycle test reads the unscoped closure
  (`tax/genlCx-stored?-global`): a cycle is a property of the whole edge set, which no
  reader's context changes."
  [tax [_ sub super :as s] _context]
  (cond-> []
    (not= 3 (count s))        (conj "genlCx takes two arguments")
    (not (nm/context? sub))   (conj (str sub " is not a context (must start with Cx)"))
    (not (nm/context? super)) (conj (str super " is not a context (must start with Cx)"))
    (nm/query-context? sub)   (conj (str sub " is a query context, not a place in the "
                                         "hierarchy — nothing may genlCx it"))
    (nm/query-context? super) (conj (str super " is a query context, not a place in the "
                                         "hierarchy — nothing may genlCx it"))
    ;; the closure is reflexive, so a self-edge claims nothing
    (= sub super)             (conj (str sub " genlCx itself"))
    (and (not= sub super) (tax/root-context? sub))
    (conj (str "genlCx " sub " " super " places a context above " sub
               ", which every context sees; state universal vocabulary in " sub " itself"))
    (and tax (not= sub super) (tax/genlCx-stored?-global tax super sub))
    (conj (str "genlCx " sub " " super " creates a cycle (" super
               " already sees " sub ")"))))

(defn disjoint-problems [_ [_ a b :as s] _context]
  (cond-> (shaped-problems (= 3 (count s)) "disjoint takes two arguments" "disjoint relates types" [a b])
    (= a b)             (conj (str a " disjoint with itself"))))

(defn covering-problems
  "`covering`, `partition` and `separating`: a whole followed by two or more distinct
  parts, none the whole and none `context` already sees above the whole (docs/taxonomy.md,
  \"What a cover is refused for\")."
  [tax [f whole & parts :as s] context]
  (cond-> []
    ;; one part covering a whole says what `genl` in both directions says
    (< (count s) 4)
    (conj (str f " takes a whole and at least two parts"))

    :always
    (into (name-problems (str f " relates types") (cons whole parts)))

    (not= (count parts) (count (distinct parts)))
    (conj (str f " names a part twice; each part covers a different piece of " whole))

    (some #(= % whole) parts)
    (conj (str whole " is named as a part of itself"))

    (and tax (some #(and (not= % whole) (sees-genl-path? tax whole % context)) parts))
    (conj (str (first (filter #(and (not= % whole) (sees-genl-path? tax whole % context)) parts))
               " is already a supertype of " whole ", so it cannot be a part of it"))))

(defn disjoint-metatype-problems [_ [_ m :as s] _context]
  (shaped-problems (= 2 (count s)) "disjoint_metatype takes one argument" "disjoint_metatype marks a metatype" [m]))

(defn sibling-disjoint-problems [_ [_ c :as s] _context]
  (shaped-problems (= 2 (count s)) "sibling_disjoint takes one argument" "sibling_disjoint marks a collection" [c]))

(defn type-pair-problems
  "`(orthogonal a b)`, `(siblingDisjointException a b)` and `(diachronicallyDisjoint a b)`:
  two arguments, neither an individual.  One type named twice is a clash `decide.related`
  reports, not a refusal (docs/taxonomy.md, \"Disjointness\")."
  [_ [f a b :as s] _context]
  (shaped-problems (= 3 (count s)) (str f " takes two arguments") (str f " relates types") [a b]))

(defn arg-constraint-problems
  "`arg`, `genlArg` and `quotedArg`: a relation, a positive-integer position and a type.
  The relation is any symbol or non-atomic term: a function is spelled like an
  individual, and a NAT may denote a relation (docs/predicates.md, \"The five closed
  vocabularies\")."
  [_ [f pred n type :as s] _context]
  (cond-> []
    (not= 4 (count s))    (conj (str f " takes three arguments"))
    (not (or (symbol? pred) (sequential? pred)))
    (conj (str f " constrains a relation, which is named by a symbol or denoted by a"
               " non-atomic term; " (pr-str pred) " is neither"))
    (not (and (integer? n) (pos? n))) (conj (str f " position must be a positive integer"))
    :always (into (name-problems (str f " expects a type") [type]))))

(defn inter-arg-constraint-problems
  "`interArg`: a relation, a trigger position and type, and a target position and type,
  as in `(interArg eats 1 carnivore 2 meat)`.  The relation is held as
  `arg-constraint-problems` holds it.  The two positions may be equal."
  [_ [f pred n type m utype :as s] _context]
  (cond-> []
    (not= 6 (count s))    (conj (str f " takes five arguments"))
    (not (or (symbol? pred) (sequential? pred)))
    (conj (str f " constrains a relation, which is named by a symbol or denoted by a"
               " non-atomic term; " (pr-str pred) " is neither"))
    (not (and (integer? n) (pos? n)))
    (conj (str f " trigger position must be a positive integer"))
    (not (and (integer? m) (pos? m)))
    (conj (str f " target position must be a positive integer"))
    :always (into (name-problems (str f " expects a type") [type utype]))))

(defn inter-arg-equal-constraint-problems
  "`interArgEqual`: a relation, a trigger position, the value that triggers it, and a
  target position and type, as in `(interArgEqual closedExtentForArg 2 3 1
  at_least_ternary)`.  The relation is held as `arg-constraint-problems` holds it.  The
  value is an `unrepresented_term`, compared by `=` (docs/argtypes.md)."
  [_ [f pred n v m utype :as s] _context]
  (cond-> []
    (not= 6 (count s))    (conj (str f " takes five arguments"))
    (not (or (symbol? pred) (sequential? pred)))
    (conj (str f " constrains a relation, which is named by a symbol or denoted by a"
               " non-atomic term; " (pr-str pred) " is neither"))
    (not (and (integer? n) (pos? n)))
    (conj (str f " trigger position must be a positive integer"))
    (not (or (number? v) (string? v) (keyword? v) (boolean? v) (char? v)))
    (conj (str f " trigger value must be a number, string, keyword, boolean or character,"
               " which no equality merge holds; " (pr-str v) " is none of those"))
    (not (and (integer? m) (pos? m)))
    (conj (str f " target position must be a positive integer"))
    :always (into (name-problems (str f " expects a type") [utype]))))

(defn arg-arg-constraint-problems
  "`argArg`: a relation, the position it constrains, and the position whose argument
  names the type, as in `(argArg holdsOf 1 2)`.  The relation is held as
  `arg-constraint-problems` holds it.  One position named twice is refused."
  [_ [f pred n m :as s] _context]
  (cond-> []
    (not= 4 (count s)) (conj (str f " takes three arguments"))
    (not (or (symbol? pred) (sequential? pred)))
    (conj (str f " constrains a relation, which is named by a symbol or denoted by a"
               " non-atomic term; " (pr-str pred) " is neither"))
    (not (and (integer? n) (pos? n))) (conj (str f " position must be a positive integer"))
    (not (and (integer? m) (pos? m)))
    (conj (str f " type position must be a positive integer"))
    (and (integer? n) (= n m))
    (conj (str f " names argument " n " twice; an argument cannot be an instance of itself"))))

(defn covering-constraint-problems
  "The covering and homogeneity argument constraints: `args`, `argsGenl` and `interArgs`
  name a relation and a type; `argAndRest`, `argAndRestGenl`, `quotedArgAndRest` and
  `interArgAndRest` a relation, a positive-integer start position and a type.  The
  relation is held as `arg-constraint-problems` holds it."
  [_ [f pred a b :as s] _context]
  (let [tail? (contains? '#{argAndRest argAndRestGenl quotedArgAndRest interArgAndRest} f)
        type  (if tail? b a)
        start a]
    (cond-> []
      (not= (if tail? 4 3) (count s))
      (conj (str f " takes " (if tail? "three" "two") " arguments"))
      (not (or (symbol? pred) (sequential? pred)))
      (conj (str f " constrains a relation, which is named by a symbol or denoted by a"
                 " non-atomic term; " (pr-str pred) " is neither"))
      (and tail? (not (and (integer? start) (pos? start))))
      (conj (str f " start position must be a positive integer"))
      :always (into (name-problems (str f " expects a type") [type])))))

(defn arg-preserving-problems
  "`transitiveInArg` / `transitiveInArgInverse`: a relation, a positive-integer position,
  and a symbol naming the relation the argument is preserved along, which some context
  declares transitive or which is one of `inherit/virtual-relations` (docs/inherit.md,
  \"The transitivity has to have been declared\").  The first relation is held as
  `arg-constraint-problems` holds it."
  [tax [f pred n rel :as s] _context]
  (cond-> []
    (not= 4 (count s))    (conj (str f " takes three arguments"))
    (not (or (symbol? pred) (sequential? pred)))
    (conj (str f " is about a relation, which is named by a symbol or denoted by a"
               " non-atomic term; " (pr-str pred) " is neither"))
    (not (and (integer? n) (pos? n))) (conj (str f " position must be a positive integer"))
    ;; `fact-reach` walks `rel` by building `(rel x ?v)`, which needs a symbol
    (not (symbol? rel))   (conj (str f " preserves an argument along a relation named by"
                                     " a symbol; " (pr-str rel) " is not one"))
    ;; unscoped on purpose (docs/inherit.md, "From whose vantage")
    (and tax (symbol? rel) (not (inherit/usable-relation? tax rel nil)))
    (conj (str rel " is not transitive, and " f " walks the relation it names to a"
               " fixpoint — declare (transitive " rel ") before the preservation, or"
               " name one of " (str/join " / " (sort inherit/virtual-relations))))))

(defn- position-mark-problems
  "The problems of a `(Mark P n)` declaration naming a `:predicate` or a `:relation` (a
  predicate or a function) and one argument position."
  [kind [f pred n :as s]]
  (cond-> []
    (not= 3 (count s))    (conj (str f " takes two arguments"))
    :always               (into ((if (= :relation kind) relation-name-problems name-problems)
                                 (str f " marks a " (name kind)) [pred]))
    (not (and (integer? n) (pos? n)))
    (conj (str f " position must be a positive integer"))))

(defn functional-in-arg-problems
  "`functionalInArg`: a predicate and a positive-integer position, which may lie past
  the predicate's declared arity (docs/taxonomy.md, \"Well-formedness\")."
  [_ s _context]
  (position-mark-problems :predicate s))

(defn commutative-in-arg-and-rest-problems
  "`commutativeInArgAndRest` and `distinctInArgAndRest`: a relation, which may be a `…Fn`
  symbol, and a positive-integer start position, which may lie past the declared arity
  (docs/taxonomy.md, \"Well-formedness\")."
  [_ s _context]
  (position-mark-problems :relation s))

(defn commutative-in-args-problems
  "`commutativeInArgs`: a relation, which may be a `…Fn` symbol, and at least two distinct
  positive-integer positions, which may lie past the declared arity (docs/taxonomy.md,
  \"Well-formedness\")."
  [_ [f pred & positions :as s] _context]
  (let [ps (vec positions)]
    (cond-> []
      (< (count s) 4)       (conj (str f " takes a relation and at least two positions"))
      :always               (into (relation-name-problems (str f " marks a relation") [pred]))
      (not-every? #(and (integer? %) (pos? %)) ps)
      (conj (str f " positions must be positive integers"))
      (and (every? integer? ps) (not= (count ps) (count (distinct ps))))
      (conj (str f " names a position twice; the positions must be distinct")))))

(defn prop-problems [_ [f pred :as s] _context]
  (shaped-problems (= 2 (count s)) (str f " takes one argument") (str f " marks a predicate") [pred]))

(defn relation-prop-problems
  "`prop-problems` for a one-place mark on a relation, a predicate or a function
  (`commutative`, `associative`, `idempotent`): a `…Fn` symbol passes."
  [_ [f rel :as s] _context]
  (cond-> []
    (not= 2 (count s))    (conj (str f " takes one argument"))
    :always               (into (relation-name-problems (str f " marks a relation") [rel]))))

(defn meet-function-problems
  "`(meetFunctionOf F R)` — a function and the order it is the meet of, each a relation
  name."
  [_ [f fn order :as s] _context]
  (cond-> []
    (not= 3 (count s)) (conj (str f " takes two arguments"))
    :always            (into (relation-name-problems (str f " relates a function to an order")
                                                     [fn order]))))

(defn closed-extent-for-arg-problems
  "`(closedExtentForArg P n v)` — a predicate, a positive-integer position, and the value
  that position holds in the goals whose extent the grant closes.  The value is any term."
  [_ [f pred n :as s] _context]
  (cond-> []
    (not= 4 (count s))    (conj (str f " takes three arguments"))
    :always               (into (name-problems (str f " marks a predicate") [pred]))
    (not (and (integer? n) (pos? n)))
    (conj (str f " position must be a positive integer"))))

;; ---- equality: rewriteOf / sameAs / equals / different -------------------
;; See docs/equality.md.  Three assertable relations feed one closure and one
;; unassertable one reads it.

(defn- rewrite-reaches?
  "Is `to` reachable from `from` along the active `[preferred dispreferred]` claims?
  Adding `(rewriteOf P D)` closes a cycle exactly when `P` is already reachable from
  `D`, which is the multi-edge case a pairwise `(rewriteOf D P)` test would miss."
  [prefs from to]
  (let [out (reduce (fn [m [p d]] (update m p (fnil conj #{}) d)) {} prefs)]
    (contains? (graph/reach-all [from] #(get out % #{})) to)))

(defn- rewrite-role
  "The role of a `rewriteOf` argument for the same-role check (docs/equality.md,
  \"Merging predicates and types\"):

    :individual   CapitalCamelCase, underscores allowed (Muffet, Tom)
    :predicate    camelCase, not a valid type (bornIn, parentOf)
    :type         snake_case, not a valid predicate (physical_object)
    :either       a bare lowercase word (dog, canine), compatible with any non-individual
    :opaque       a namespaced symbol, an identity the engine minted; clashes with nothing"
  [x]
  (cond
    (namespace x)                                   :opaque
    (nm/individual? x)                              :individual
    (and (nm/predicate? x) (not (nm/type-symbol? x))) :predicate
    (and (nm/type-symbol? x) (not (nm/predicate? x))) :type
    :else                                          :either))

(defn- roles-clash?
  "Do two `rewriteOf` roles name incompatible kinds — one an individual and the other
  not, or one a predicate and the other a type?  `:either` clashes with neither
  non-individual role, and `:opaque` with none at all."
  [ra rb]
  (and (not= :opaque ra) (not= :opaque rb)
       (or (not= (= :individual ra) (= :individual rb))
           (= #{:predicate :type} (hash-set ra rb)))))

(defn function-decl-problems
  "`reifiable_function` / `unreifiable_function`: one argument, a function name.  A
  function name is spelled like an individual, so the check asks only for a symbol."
  [_ [f fname :as s] _context]
  (cond-> []
    (not= 2 (count s))    (conj (str f " takes one argument"))
    (not (symbol? fname)) (conj (str f " expects a function name (a symbol)"))))

(defn context-arg-subrelation-problems
  "`(contextArgSubrelation F pos R)`: a function name `F`, a positive-integer position
  `pos` and a predicate name `R` (docs/context-nat.md).  Whether `pos` is in `F`'s arity
  is left to the producer, which orders no pair when it is out of range."
  [_ [f fname pos rel :as s] _context]
  (cond-> []
    (not= 4 (count s))    (conj (str f " takes a function, an argument position, and a sub-relation"))
    (not (symbol? fname)) (conj (str f " expects a function name (a symbol)"))
    (not (and (integer? pos) (pos? pos)))
    (conj (str f "'s argument position must be a positive integer"))
    (not (symbol? rel))   (conj (str f " expects a sub-relation name (a symbol)"))
    (and (symbol? rel) (nm/individual? rel))
    (conj (str rel " is an individual; " f " names the sub-relation ordering " fname "'s contexts"))))

(defn context-arg-genlcx-problems
  "`(contextArgGenlCx F pos)` makes every `F`-context a spec of the context at argument
  `pos` (docs/context-nat.md).  `F` is a function name and `pos` a 1-based positive
  integer; whether `pos` is in `F`'s arity is left to the producer, as
  `context-arg-subrelation-problems` leaves it."
  [_ [f fname pos :as s] _context]
  (cond-> []
    (not= 3 (count s))    (conj (str f " takes a function and an argument position"))
    (not (symbol? fname)) (conj (str f " expects a function name (a symbol)"))
    (not (and (integer? pos) (pos? pos)))
    (conj (str f "'s argument position must be a positive integer"))))

(defn non-eternal-slice-problems
  "`(non_eternal_time_slice_context C)` types a context whose time is not Forever.  `C`
  must be a context, not the root, and must not state `Forever`; a stated bounded time is
  consistent, since the rule in `time.txt` concludes the same membership.  A defeated
  time refuses nothing.  A nil `tax` checks the shape alone."
  [tax [f c :as s] _context]
  (cond-> []
    (not= 2 (count s))    (conj (str f " takes one context"))
    (not (nm/context? c)) (conj (str c " is not a context (must start with Cx)"))
    (and tax (nm/context? c) (tax/root-context? c))
    (conj (str c " is the root context, which is not a time slice"))
    :always
    (into (when (and tax (nm/context? c) (not (tax/root-context? c)))
            (let [{idx :index sf :supporter-sentence visible? :supporter-visible?} @tax]
              (when (and idx sf visible?)
                (for [h (reads/as-stored-with-args idx 'cxTimeOf {1 c})
                      :when (visible? h c)
                      :let  [time (nth (sf h) 2 nil)]
                      :when (= 'Forever time)]
                  (str c " states Forever, which clashes with " f))))))))

(defn correspondence-problems
  "`(functionCorrespondingPredicate F P N)`: a function name `F`, a predicate `P` that is
  not an individual, and the positive-integer position `N` of `P` that carries `F`'s value
  (docs/nat.md).  Whether `N` is in range is not checked: it depends on the application's
  arity, which no declaration states."
  [_ [f fname pred pos :as s] _context]
  (cond-> []
    (not= 4 (count s))
    (conj (str f " takes a function, a predicate, and the argument position of the value"))
    (not (symbol? fname)) (conj (str f " expects a function name (a symbol)"))
    (not (symbol? pred))  (conj (str f " expects a predicate name (a symbol)"))
    (nm/individual? pred) (conj (str pred " is an individual; " f " names the predicate "
                                     fname " corresponds to"))
    (and (= 4 (count s)) (not (and (integer? pos) (pos? pos))))
    (conj (str f "'s argument position must be a positive integer"))))

(defn equality-problems
  "The well-formedness problems of a `rewriteOf` / `sameAs` / `equals` sentence.  The
  arguments are symbols, with two exceptions: `(rewriteOf T E)` with a compound `E` is a
  NAT reify-to-term declaration (docs/nat.md), whose target `T` must be a symbol, and a
  schematic `(equals L R)` must orient into a terminating rewrite (`rewrite/orient`,
  docs/equational.md).  A `rewriteOf` is refused as a self-edge, as an edge closing a
  cycle over the active preferences, and across roles (`rewrite-role`, `roles-clash?`).
  `(sameAs A A)` is accepted."
  [tax [f a b :as s] _context]
  (cond
    (and (= f 'rewriteOf) (sequential? b))
    (cond-> []
      (not= 3 (count s))   (conj "rewriteOf takes two arguments")
      (not (symbol? a))    (conj (str (pr-str a) " must be a term (rewriteOf-to-NAT target)")))

    (rewrite/schematic-equation? s)
    (cond-> []
      (nil? (rewrite/orient a b))
      (conj (str "cannot orient " (pr-str s) " into a terminating rewrite:"
                 " it is permutative (no term order can orient it), or a side carries"
                 " a variable the other lacks")))

    :else
    (cond-> []
      (not= 3 (count s))  (conj (str f " takes two arguments"))
      (sequential? a)     (conj (str (pr-str a) " is a compound; " f " relates symbols"))
      (sequential? b)     (conj (str (pr-str b) " is a compound; " f " relates symbols"))
      (and (= f 'rewriteOf) (= a b))
      (conj (str a " rewriteOf itself"))
      (and (= f 'rewriteOf) (symbol? a) (symbol? b)
           (roles-clash? (rewrite-role a) (rewrite-role b)))
      (conj (str "rewriteOf " a " " b " crosses roles (" (name (rewrite-role a)) " vs "
                 (name (rewrite-role b)) "); it merges same-role terms — predicate with"
                 " predicate, type with type, individual with individual"))
      (and tax (= f 'rewriteOf) (not= a b) (rewrite-reaches? (tax/equality-prefs tax) b a))
      (conj (str "rewriteOf " a " " b " creates a cycle (" a
                 " is already rewritten away from " b ")")))))

(defn different-problems
  "`different` is **not assertible**: it is answered from the equality closure and never
  stored (docs/equality.md, \"The unique-name assumption survives\")."
  [_ [_ & args] _context]
  [(str "different is not assertible: it is answered from the equality closure"
        " (a positive commitment that two terms differ would be OWL's differentFrom,"
        " which vaelii does not build) — ask it instead: (ask? kb '(different "
        (str/join " " args) "))")])

(defn common-genl-problems
  "`minCommonGenl` and `maxCommonSpec` are not assertible: `provers/CommonGenlProver`
  computes each from the `genl` closure (docs/naf.md)."
  [_ [f & args] _context]
  [(str f " is not assertible: it is computed from the genl closure and never stored —"
        " assert the genl edges and ask it, e.g. (ask? kb '(" f " " (str/join " " args) "))")])

(defn structure-problems
  "The structure relations and the constructors' corresponding predicates are not
  assertible: `provers/StructureProver` computes each from the structure term it names
  (docs/nat.md, \"A data structure is a structural term\")."
  [_ [f & args] _context]
  [(str f " is not assertible: it is computed from the structure term it names and never"
        " stored — ask it instead, e.g. (ask? kb '(" f " " (str/join " " args) "))")])

(defn brave-cautious-problems
  "`bravely` and `cautiously` are not assertible: the `:brave-cautious` reasoner answers
  each from the current dilemmas (docs/labeling.md)."
  [_ [f & args] _context]
  [(str f " is not assertible: it reads the current dilemmas (in every optimal labeling"
        " for cautiously, in some for bravely) and is answered by the :brave-cautious"
        " reasoner, not stored — ask it, e.g. (ask? kb '(" f " " (str/join " " args) "))")])

(defn naf-problems
  "`unknown`, `thereExists`, `forall`, `stored`, `monotonic` and the five aggregates are
  not assertible: each is a query operator a prover answers (docs/naf.md, docs/aggregate.md)."
  [_ [f & _args] _context]
  [(str f " is not assertible: it is a query operator answered by a prover, not a fact"
        " to store — use it in a rule antecedent or ask it, e.g. (ask? kb '(" f " ...))")])

(defn duration-problems
  "`totalDuration` and `overlapDuration` are not assertible: the `:duration` reasoner
  computes each from the stored `length` facts (docs/duration.md)."
  [_ [f & args] _context]
  [(str f " is not assertible: the :duration reasoner computes it from the stored length"
        " facts and never reads a stored one — state the lengths and ask it, e.g. (ask? kb '("
        f " " (str/join " " args) "))")])

(defn inverse-problems [_ [_ p q :as s] _context]
  (shaped-problems (= 3 (count s)) "inverse takes two arguments" "inverse relates predicates" [p q]))

(defn negates-problems
  "The argument count alone.  Whether an argument is a predicate, and of which length, is
  read from stored content and placed as a clash of the declaration (docs/taxonomy.md,
  \"Predicate metadata\")."
  [_ s _context]
  (cond-> [] (not= 3 (count s)) (conj "negates takes two arguments")))

(defn genl-inverse-problems [_ [_ p q :as s] _context]
  (shaped-problems (= 3 (count s)) "genlInverse takes two arguments" "genlInverse relates predicates" [p q]))

;; ---- stratification: no cycle through negation ---------------------------
;; See docs/exceptions.md, "Stratification".

(defn- concluded-key
  "What the walk keys a rule node's consequent by: `::any` for a rule whose consequent
  functor is a variable, which concludes every predicate, else its consequent predicate
  (nil for a rule that concludes nothing)."
  [node]
  (if (:concludes-any? node) ::any (:consequent-pred node)))

(defn- edge-kind
  "The edge from `reader` to a rule concluding something at or below `pred`, which
  `reader` reads: `:excepts-on` when `pred` is among its negative predicates, else
  `:depends-on`."
  [reader pred]
  (if (some #(= pred %) (:exception-preds reader)) :excepts-on :depends-on))

(defn- merge-reached
  "The predicates whose answers a stored merge moves through a `reflexive` declaration,
  for a conclusion whose global upward closure is `up`, or nil.  `(reflexive R)` answers
  `(R a b)` where `a` and `b` name one equality class, so a stored `rewriteOf`, `sameAs`
  or `equals` adds to the extent of `R` and of every predicate at or above `R`.  The set
  is the global closure of every `reflexive` mark, read unscoped as the walk reads
  `genl`, and it is nil unless `up` holds an equality relation."
  [tax up]
  (when (some rewrite/equality-relations up)
    (not-empty (into #{} (mapcat #(tax/genls-global tax %)) (tax/props tax :reflexive)))))

(defn- merges?
  "Does rule node `node` store a merge: is it not backward-only, and does it conclude
  every predicate or one whose global closure, read unscoped as the graph reads `genl`,
  holds an equality relation?"
  [tax node]
  (and (not (:backward-only? node))
       (or (:concludes-any? node)
           (when-let [c (:consequent-pred node)]
             (boolean (some rewrite/equality-relations (tax/genls-global tax c)))))))

(defn reflexive-at-or-below?
  "Is some `reflexive` mark on `p` or on a predicate below it, read unscoped?"
  [tax p]
  (boolean (some #(contains? (tax/genls-global tax %) p) (tax/props tax :reflexive))))

(defn- negation-walk
  "Breadth-first over the dependency graph's edges reversed, from `starts` (`[node
  negative?]` pairs in content order), to the first state `closes?` (node, negative?)
  accepts: its chain, or nil.  `readers` answers a predicate's rule nodes in content
  order, and every rule when called with no argument.  A step reads the global closure of
  the node's consequent, since a narrowed one would under-approximate the graph, and its
  `merge-reached` unless the node is `:backward-only?`.  A step from a backward-only node
  skips a reader holding the predicate in `:closure-only`.  A state is the consequent,
  `:backward-only?` and `negative?`, and `closes?` is asked of every successor first.

  The chain is `[start [edge pred node read] …]`: each step is the graph edge from its
  node to the one before it, which reads `pred` through `read` (nil from an `::any` node).
  See docs/exceptions.md, \"The search\"."
  [tax readers starts closes?]
  (let [seen-c (java.util.HashSet.)
        seen-g (java.util.HashSet.)
        push   (fn [q [node negative? :as state]]
                 (if (.add seen-c [(concluded-key node) (boolean (:backward-only? node)) negative?])
                   (conj q state)
                   q))
        steps  (fn [node negative?]
                 (let [c (concluded-key node)]
                   (cond
                     (= ::any c)
                     (when (.add seen-g [::any negative?])
                       (for [r (readers)
                             :let [negs (seq (:exception-preds r))
                                   pred (first (nm/sort-by-content-key
                                                identity (or negs (:antecedent-preds r))))]
                             :when pred]
                         [(if negs :excepts-on :depends-on) pred r nil]))
                     (some? c)
                     (for [g (let [up (tax/genls-global tax c)]
                               (nm/sort-by-content-key
                                identity
                                (cond-> up
                                  (not (:backward-only? node)) (into (merge-reached tax up)))))
                           :when (.add seen-g [g (boolean (:backward-only? node)) negative?])
                           r (readers g)
                           :when (not (and (:backward-only? node)
                                           (contains? (:closure-only r) g)))]
                       [(edge-kind r g) c r g]))))]
    (or (some (fn [[node negative?]] (when (closes? node negative?) [node])) starts)
        (loop [q (reduce push clojure.lang.PersistentQueue/EMPTY
                         (map (fn [[node negative?]] [node negative? [node]]) starts))]
          (when-let [[node negative? chain] (peek q)]
            (let [out (reduce (fn [q [edge _ r :as step]]
                                (let [neg?  (or negative? (= :excepts-on edge))
                                      chain (conj chain step)]
                                  (if (closes? r neg?)
                                    (reduced {:closed chain})
                                    (push q [r neg? chain]))))
                              (pop q)
                              (steps node negative?))]
              (if (map? out) (:closed out) (recur out))))))))

(defn- forward-path
  "A walk's chain written in the graph's direction: the last node's label, then each
  edge as `\"<edge> <pred>\"` and the node it reaches, ending at the start's label.  The
  path's metadata names what the cycle rests on: `:rules`, its nodes' ids; `:climbs`, each
  `[pred read]` a step reads through `genl` edges; and `:negatives`, the predicates its
  negative edges read."
  [[start & steps]]
  (with-meta
    (reduce (fn [path [edge pred node]] (into [(:label node) (str (name edge) " " pred)] path))
            [(:label start)]
            steps)
    {:rules     (into #{(:id start)} (map #(:id (nth % 2))) steps)
     :climbs    (into #{} (keep (fn [[_ pred _ read]] (when (and read (not= pred read)) [pred read])))
                      steps)
     :negatives (into #{} (keep (fn [[edge pred _ read]] (when (= :excepts-on edge) (or read pred))))
                      steps)}))

(defn negation-cycle
  "The cycle through negation that adding rule node `rule` closes, as a vector of strings
  naming the nodes and edges around it, or nil.  Only cycles through `rule` are looked
  for (docs/exceptions.md, \"The search\").

  A rule node is `{:id :label :antecedent-preds :exception-preds :consequent-pred
  :concludes-any?}`.  `readers` maps a predicate to the rule nodes reading it, in content
  order (`checks/stratification-readers`), and includes `rule` under each predicate it
  reads, since `rule` is not stored yet."
  [tax readers rule]
  (some-> (negation-walk tax readers [[rule false]]
                         (fn [node negative?] (and negative? (= (:id rule) (:id node)))))
          forward-path))

(defn negation-starts
  "The starts of `genl-negation-cycle`'s walk for an edge whose upper end has the upward
  closure `above`: each rule `readers` answers under a predicate of `above`, once, in
  content order, paired with whether it excepts on a predicate of `above`."
  [readers above]
  ;; each reader once; stored rules' contents are distinct, so the order is content's
  (->> (into {} (for [g above, r (readers g)] [(:id r) r]))
       vals
       (nm/sort-by-content-key :content)
       (mapv (fn [r] [r (boolean (some above (:exception-preds r)))]))))

(defn- closed-path
  "The `forward-path` of an edge walk's `chain`, closed by the edge from its start, which
  reads `r?` of the closing rule's conclusion `c`."
  [chain r? c]
  (let [[start] chain
        closing (if (= 1 (count chain)) start (nth (peek chain) 2))
        neg     (first (filter r? (:exception-preds start)))
        read    (or neg (first (filter r? (:antecedent-preds start))))]
    (-> (forward-path chain)
        (conj (str (name (if neg :excepts-on :depends-on)) " " c) (:label closing))
        (vary-meta (fn [m] (cond-> (update m :climbs conj [c read])
                             neg (update :negatives conj neg)))))))

(defn genl-negation-cycle
  "The cycle through negation the edge `(genl sub super)` closes, described as
  `negation-cycle` describes one, or nil.  `tax` holds the edge already; `readers` is the
  stored graph's (`checks/stratification-readers`).  The walk starts at the rules reading
  a predicate in the global closure `genls-global(super)` or its `merge-reached`, as
  `negation-walk` reads it (docs/exceptions.md, \"A taxonomy edge closes a cycle too\").
  A backward-only closing rule reaches no start through a `:closure-only` or a
  `merge-reached` read, so a second walk over the starts less those reads looks for one,
  and runs only when some start has such a read.  `starts-of` maps that closure to the
  walk's starts (`negation-starts`)."
  ([tax readers sub super]
   (genl-negation-cycle tax readers #(negation-starts readers %) sub super))
  ([tax readers starts-of sub super]
   (let [up      (tax/genls-global tax super)
         above   (into up (merge-reached tax up))
         starts  (starts-of above)
         merge?  (reflexive-at-or-below? tax sub)
         below?  (fn [node]
                   (or (:concludes-any? node)
                       (some-> (:consequent-pred node) (->> (tax/genls-global tax)) (contains? sub))
                       (and merge? (merges? tax node))))
         ;; what a start reads of `up` when the closing rule is backward-only, which no
         ;; `:closure-only` or `merge-reached` read reaches (`negation-walk`)
         reads   (fn [start backward-only?]
                   (if backward-only?
                     #(and (up %) (not (contains? (:closure-only start) %)))
                     above))
         stored  (into [] (keep (fn [[r _]]
                                  (let [r? (reads r true)]
                                    (when (or (some r? (:antecedent-preds r))
                                              (some r? (:exception-preds r)))
                                      [r (boolean (some r? (:exception-preds r)))]))))
                       starts)
         walk    (fn [starts closing?]
                   (negation-walk tax readers starts
                                  (fn [node negative?] (and negative? (closing? node)))))
         chain   (if (= starts stored)
                   (walk starts below?)
                   (or (walk starts #(and (below? %) (not (:backward-only? %))))
                       (walk stored #(and (below? %) (:backward-only? %)))))]
     (when chain
       (let [[start] chain
             closing (if (= 1 (count chain)) start (nth (peek chain) 2))]
         (closed-path chain (reads start (:backward-only? closing))
                      (if (:concludes-any? closing) sub (:consequent-pred closing))))))))

(defn reflexive-negation-cycle
  "The cycle through negation the mark `(reflexive r)` closes, described as
  `negation-cycle` describes one, or nil.  `tax` holds the mark already.  The mark adds
  graph edges from each rule reading a predicate in `genls-global(r)` to each rule storing
  a merge (`merges?`), so the walk starts at those readers and closes at such a rule.  The
  closure is read unscoped, as the graph reads `genl`.
  `starts-of` maps the closure to the walk's starts (`negation-starts`)."
  [tax readers starts-of r]
  (let [above (tax/genls-global tax r)
        chain (negation-walk tax readers (starts-of above)
                             (fn [node negative?] (and negative? (merges? tax node))))]
    (when chain
      (let [[start] chain
            closing (if (= 1 (count chain)) start (nth (peek chain) 2))]
        (closed-path chain above
                     (if (:concludes-any? closing) 'equals (:consequent-pred closing)))))))

(defn cycle-description
  "Render a `negation-cycle` path as one line, for an error message."
  [cycle]
  (str/join " -> " cycle))
