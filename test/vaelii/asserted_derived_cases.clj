;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.asserted-derived-cases
  "The cases of `vaelii.asserted-derived-predicates-test`, one per predicate.")

;; The keys of a case:
;;
;;   :witness       the sentence asserted on one side and derived on the other
;;   :setup         facts stored first, on every side and before every probe rule
;;   :via           `{label facts}`, each a way the engine itself derives the witness.  A map
;;                  for `facts` replaces the case's own keys, its `:from` the facts
;;   :given         facts stored after the witness, for `:effect` to read
;;   :effect        what the KB shows because of the witness and not without it; the readings
;;                  are `observe`'s.  A case without one checks proof and rule reading alone
;;   :read          `[antecedent variables arguments]` of the probe rules, for a witness
;;                  holding a sentence
;;   :reach         `:open` when absent.  `:bound` for a witness a rule reads only with its
;;                  arguments bound, or the type a rule naming it is refused with, on every side
;;                  alike
;;   :computed      a prover answers the witness with nothing stored, which is one derivation
;;   :query-only    `assert` refuses the witness, with `:refusal` or `:not-well-formed`
;;   :from          the facts a prover answers a query-only witness from
;;   :reasoner      the optional reasoner that answers it
;;   :unassertable  `[refusal reason]` of the witness asserted
;;   :underivable   `[refusal reason]` of a rule concluding the witness
;;   :not-stored    the reason `assert` stores no such sentence
;;   :unprobed      storing a probe rule throws, so only the `:reach` test stores one
;;   :red           `{label #{part}}`, the parts the engine fails today.  The parts of
;;                  `:query-only` are the orders a rule does not read the witness in
(def cases
  "`{predicate case}`.  A term spelled `A`, `t_a`, `relP`, `AFn`, `CxA` or `CxFn` stands for a
  fresh one per run; every other term is the upper ontology's.  The comment above lists
  the keys of a case."
  '{;; ---- the closures and separations
    genlCx {:witness (genlCx CxA CxC)
            :via     {:closure [(genlCx CxA CxB) (genlCx CxB CxC)]
                      ;; the edges the engine builds between a day, its month and its year
                      :nested  {:witness (genlCx (contextOf (CxTimeFn CxUniverse (DayFn 1990 5 3)))
                                                 (contextOf (CxTimeFn CxUniverse (YearFn 1990))))
                                :from    [(ist (CxTimeFn CxUniverse (DayFn 1990 5 3)) (relQ A B))
                                          (ist (CxTimeFn CxUniverse (MonthFn 1990 5)) (relQ A B))
                                          (ist (CxTimeFn CxUniverse (YearFn 1990)) (relQ A B))]
                                :given   [(ist (CxTimeFn CxUniverse (YearFn 1990)) (relP A B))]
                                :effect  [(ist (CxTimeFn CxUniverse (DayFn 1990 5 3)) (relP A B))]}}
            :given   [(ist CxC (relP A B))]
            :effect  [(ist CxA (relP A B))]
            :red {:closure #{:reach} :nested #{:reach}}}
    genl {:witness (genl t_a t_c)
          :via     {:closure [(genl t_a t_b) (genl t_b t_c)]}
          :given   [(t_a A)]
          :effect  [(t_c A)]
          :red {:closure #{:reach}}}
    disjoint {:witness (disjoint t_a t_b)
              :via     {:inherited [(set/monotonic (genl t_a t_c)) (disjoint t_c t_b)]
                        :metatype  [(disjoint_metatype t_m) (set/monotonic (t_m t_a)) (set/monotonic (t_m t_b))]
                        :partition [(partition t_w t_a t_b)]}
              :given   [(t_a A)]
              :effect  [(not (t_b A)) [:refused (t_b A)]]
              :red {:inherited #{:reach} :metatype #{:reach} :partition #{:reach}}}
    diachronicallyDisjoint {:witness (diachronicallyDisjoint t_a t_b)
                            :via     {:disjoint [(disjoint t_a t_b)]}
                            :given   [(t_a A)]
                            :effect  [[:refused (t_b A)]]}
    disjoint_metatype {:witness (disjoint_metatype t_m)
                       :via     {:separatedByType [(separatedByType t_w t_m)]}
                       :given   [(t_m t_a) (t_m t_b)]
                       :effect  [(disjoint t_a t_b)]}
    sibling_disjoint {:witness (sibling_disjoint t_c)
                      :given   [(genl t_a t_c) (genl t_b t_c)]
                      :effect  [(disjoint t_a t_b)]}
    siblingDisjointException {:witness (siblingDisjointException t_a t_b)
                              :given   [(sibling_disjoint t_c) (genl t_a t_c) (genl t_b t_c)]
                              :effect  [[:unproved (disjoint t_a t_b)]]}
    orthogonal {:witness (orthogonal t_a t_b)
                :given   [(genl t_a t_b)]
                :effect  [[:clash (orthogonal t_a t_b)]]}
    typeOrthogonal {:witness (typeOrthogonal t_m t_b)
                    :given   [(t_m t_a)]
                    :effect  [(orthogonal t_b t_a)]}
    orthogonalMetatypes {:witness (orthogonalMetatypes t_m t_n)
                         :given   [(t_m t_a) (t_n t_b)]
                         :effect  [(orthogonal t_a t_b)]}
    covering {:witness (covering t_w t_a t_b)
              :given   [(t_w A) (not (t_a A))]
              :effect  [(t_b A) (genl t_a t_w)]}
    separating {:witness (separating t_w t_a t_b)
                :given   [(t_a A)]
                :effect  [(disjoint t_a t_b) (t_w A) [:refused (t_b A)]]}
    partition {:witness (partition t_w t_a t_b)
               :given   [(t_a A)]
               :effect  [(disjoint t_a t_b) (t_w A) [:refused (t_b A)]]}
    separatedByType {:witness (separatedByType t_w t_m)
                     :via     {:partitionedByType [(partitionedByType t_w t_m)]}
                     :given   [(t_m t_a) (t_m t_b)]
                     :effect  [(genl t_a t_w) (disjoint t_a t_b)]}
    partitionedByType {:witness (partitionedByType t_w t_m)
                       :given   [(t_m t_a) (t_m t_b)]
                       :effect  [(genl t_a t_w) (disjoint t_a t_b)]}
    intersection {:witness (intersection t_c t_a t_b)
                  :effect  [(genl t_c t_a)]}
    typeAllSpecified {:witness (typeAllSpecified t_m t_a)
                      :given   [(t_m t_b) (t_a A)]
                      :effect  [[:integrity A]]}

    ;; ---- identity
    equals {:witness (equals A B)
            :via     {:closure [(equals A D) (equals D B)] :functional [(functional relP) (set/monotonic (relP D A)) (set/monotonic (relP D B))]}
            :given   [(relQ A E)]
            :effect  [(relQ B E)]
            :red {:closure #{:reach} :functional #{:reach}}}
    sameAs {:witness (sameAs A B)
            :via     {:closure [(sameAs A D) (sameAs D B)]}
            :given   [(relQ A E)]
            :effect  [(relQ B E)]
            :red {:closure #{:reach}}}
    rewriteOf {:witness (rewriteOf A B)
               :via     {:closure [(rewriteOf A D) (rewriteOf D B)]}
               :given   [(relQ B E)]
               :effect  [(relQ A E)]}
    different {:witness (different A B) :query-only true :reach :bound}

    ;; ---- algebraic marks
    transitive {:witness (transitive relP)
                :via     {:equivalence [(equivalence_relation relP)]}
                :given   [(relP A B) (relP B D)]
                :effect  [(relP A D)]}
    symmetric {:witness (symmetric relP)
               :via     {:equivalence [(equivalence_relation relP)]}
               :given   [(relP A B)]
               :effect  [(relP B A) [:same (relP A B) (relP B A)]]}
    reflexive {:witness (reflexive relP)
               :via     {:equivalence [(equivalence_relation relP)]}
               :given   [(relP A B)]
               :effect  [(relP A A)]}
    equivalence_relation {:witness (equivalence_relation relP)
                          :given   [(relP A B)]
                          :effect  [(relP B A) (symmetric relP) (transitive relP)]}
    irreflexive {:witness (irreflexive relP)
                 :via     {:asymmetric [(asymmetric relP)]}
                 :effect  [[:refused (relP A A)]]
                 :red {:asymmetric #{:effect}}}
    asymmetric {:witness (asymmetric relP)
                :given   [(relP A B)]
                :effect  [[:refused (relP B A)]]}
    anti_symmetric {:witness (anti_symmetric relP)
                    :via     {:asymmetric [(asymmetric relP)]}
                    :given   [(set/monotonic (relP A B))]
                    :effect  [[:merges (set/monotonic (relP B A)) (equals A B)]]
                    :red {:asymmetric #{:effect}}}
    anti_transitive {:witness (anti_transitive relP)
                     :given   [(relP A B) (relP B D)]
                     :effect  [[:refused (relP A D)]]}
    functional {:witness (functional relP)
                :via     {:injective [(injective_predicate relP)]}
                :given   [(relP A 1)]
                :effect  [[:refused (relP A 2)]]}
    functionalInArg {:witness (functionalInArg relP 1)
                     :via     {:injective [(injective_predicate relP)]}
                     :given   [(relP 1 A)]
                     :effect  [[:refused (relP 2 A)]]}
    functional_at_instant {:witness (functional_at_instant AFn)}
    injective_predicate {:witness (injective_predicate relP)
                         :via     {:bijective [(bijective_predicate relP)]}
                         :given   [(relP A 1)]
                         :effect  [(functional relP) [:refused (relP A 2)]]}
    surjective_predicate {:witness (surjective_predicate relP)
                          :via     {:bijective [(bijective_predicate relP)]}
                          :given   [(relP A 1)]
                          :effect  [(functional relP) [:refused (relP A 2)]]}
    bijective_predicate {:witness (bijective_predicate relP)
                         :given   [(relP A 1)]
                         :effect  [(functional relP) [:refused (relP A 2)]]}
    commutative {:witness (commutative relP)
                 :given   [(relP A B D)]
                 :effect  [(relP D A B) [:same (relP A B D) (relP D A B)]]}
    commutativeInArgAndRest {:witness (commutativeInArgAndRest relP 2)
                             :given   [(relP A B D)]
                             :effect  [[:same (relP A B D) (relP A D B)]]}
    commutativeInArgs {:witness (commutativeInArgs relP 1 3)
                       :given   [(relP A B D)]
                       :effect  [[:same (relP A B D) (relP D B A)]]}
    associative {:witness (associative AFn)
                 :given   [(relP A (AFn (AFn B D) E))]
                 :effect  [[:same (relP A (AFn B D E)) (relP A (AFn (AFn B D) E))]]}
    idempotent {:witness (idempotent AFn)
                :given   [(relP A (AFn B B))]
                :effect  [[:same (relP A B) (relP A (AFn B B))]]}
    distinctInArgAndRest {:witness (distinctInArgAndRest AFn 1)
                          :given   [(relP A (AFn B D B))]
                          :effect  [[:same (relP A (AFn B D)) (relP A (AFn B D B))]]}
    meetFunctionOf {:witness (meetFunctionOf AFn subtimeOf)
                    :given   [(relP A (AFn (DatetimeFn "2000") (DatetimeFn "2000-03")))]
                    :effect  [[:same (relP A (DatetimeFn "2000-03")) (relP A (AFn (DatetimeFn "2000") (DatetimeFn "2000-03")))]]}
    inverse {:witness (inverse relP relQ)
             :given   [(relP A B)]
             :effect  [(relQ B A)]}
    genlInverse {:witness (genlInverse relP relQ)
                 :given   [(relP A B)]
                 :effect  [(relQ B A)]}
    negates {:witness (negates relP relQ)
             :given   [(relP A B)]
             :effect  [(not (relQ A B))]}
    properCounterpart {:witness (properCounterpart relP relQ)
                       :given   [(relP A B) (not (relP B A))]
                       :effect  [(relQ A B)]}
    transitiveInArg {:witness (transitiveInArg relP 2 genl)
                     :given   [(relP A t_a) (genl t_a t_b)]
                     :effect  [(relP A t_b)]}
    transitiveInArgInverse {:witness (transitiveInArgInverse relP 2 genl)
                            :given   [(relP A t_b) (genl t_a t_b)]
                            :effect  [(relP A t_a)]}

    ;; ---- arity
    arity {:witness (arity relP 2)
           :effect  [[:refused (relP A B D)]]}
    arityMin {:witness (arityMin relP 3)
              :setup   [(unbounded_arity_predicate relP)]
              :effect  [[:refused (relP A B)]]}
    admitsArgnum {:witness (admitsArgnum relP 2)
                  :via     {:arity [(arity relP 2)]}
                  :red {:arity #{:reach}}}
    storedTupleLength {:witness (storedTupleLength relP 2)
                       :via     {:tuple [(relP A B)]}
                       :red {:asserted #{:proved} :tuple #{:reach}}}
    relationTypeByArity {:witness (relationTypeByArity t_a 7)
                         :given   [(arity relP 7)]
                         :effect  [(t_a relP)]}
    predicateTypeByArity {:witness (predicateTypeByArity t_a 7)
                          :effect  [(definitional_predicate t_a)]}
    functionTypeByArity {:witness (functionTypeByArity t_a 7)
                         :effect  [(definitional_predicate t_a)]}
    unary {:witness (unary t_a) :via {:arity [(arity t_a 1)]} :effect [(admitsArgnum t_a 1)]}
    binary {:witness (binary relP) :via {:arity [(arity relP 2)]} :effect [[:refused (relP A B D)]]}
    ternary {:witness (ternary relP) :via {:arity [(arity relP 3)]} :effect [[:refused (relP A B)]]}
    quaternary {:witness (quaternary relP) :via {:arity [(arity relP 4)]} :effect [[:refused (relP A B)]]}
    quinary {:witness (quinary relP) :via {:arity [(arity relP 5)]} :effect [[:refused (relP A B)]]}
    unary_predicate {:witness (unary_predicate t_a)
                     :effect  [(admitsArgnum t_a 1)]}
    binary_predicate {:witness (binary_predicate relP)
                      :via     {:mark [(symmetric relP)]}
                      :effect  [[:refused (relP A B D)]]
                      :red {:mark #{:effect}}}
    ternary_predicate {:witness (ternary_predicate relP)
                       :effect  [[:refused (relP A B)]]}
    quaternary_predicate {:witness (quaternary_predicate relP)
                          :effect  [[:refused (relP A B)]]}
    quinary_predicate {:witness (quinary_predicate relP)
                       :effect  [[:refused (relP A B)]]}
    unary_function {:witness (unary_function AFn) :effect [[:refused (binary_function AFn)]]}
    binary_function {:witness (binary_function AFn) :effect [[:refused (unary_function AFn)]]}
    ternary_function {:witness (ternary_function AFn) :effect [[:refused (unary_function AFn)]]}
    quaternary_function {:witness (quaternary_function AFn) :effect [[:refused (unary_function AFn)]]}
    quinary_function {:witness (quinary_function AFn) :effect [[:refused (unary_function AFn)]]}
    fixed_arity {:witness (fixed_arity relP) :via {:binary [(binary relP)]}
                 :effect  [[:refused (unbounded_arity relP)]]}
    fixed_arity_predicate {:witness (fixed_arity_predicate relP) :via {:binary [(binary_predicate relP)]}
                           :effect  [(fixed_arity relP) (predicate relP)]}
    fixed_arity_function {:witness (fixed_arity_function AFn) :via {:binary [(binary_function AFn)]}
                          :effect  [(fixed_arity AFn) (function AFn)]}
    unbounded_arity {:witness (unbounded_arity relP) :via {:predicate [(unbounded_arity_predicate relP)]}
                     :effect  [[:refused (arity relP 2)]]}
    unbounded_arity_predicate {:witness (unbounded_arity_predicate relP)
                               :effect  [(unbounded_arity relP) [:refused (arity relP 2)]]}
    unbounded_arity_function {:witness (unbounded_arity_function AFn)
                              :effect  [(unbounded_arity AFn) [:refused (arity AFn 2)]]}
    at_least_binary {:witness (at_least_binary relP) :via {:arity [(arity relP 2)]}
                     :effect  [[:refused (unary relP)]]}
    at_least_ternary {:witness (at_least_ternary relP) :via {:arity [(arity relP 3)]}
                      :effect  [(at_least_binary relP)]}
    at_least_quaternary {:witness (at_least_quaternary relP) :via {:arity [(arity relP 4)]}
                         :effect  [(at_least_ternary relP)]}
    at_least_quinary {:witness (at_least_quinary relP) :via {:arity [(arity relP 5)]}
                      :effect  [(at_least_quaternary relP)]}
    relation {:witness (relation relP) :via {:predicate [(predicate relP)]}}
    predicate {:witness (predicate relP) :via {:binary [(binary_predicate relP)]}
               :effect  [[:refused (function relP)]]}
    function {:witness (function AFn) :via {:binary [(binary_function AFn)]}
              :effect  [[:refused (predicate AFn)]]}
    relation_kind {:witness (relation_kind t_a)
                   :given   [(relation_kind t_b)]
                   :effect  [(disjoint t_a t_b)]}
    instance_relation_predicate {:witness (instance_relation_predicate relP)
                                 :effect  [[:refused (genlArg relP 1 t_a)]]}
    type_relation_predicate {:witness (type_relation_predicate relP)
                             :effect  [[:refused (instance_relation_predicate relP)]]}
    thing {:witness (thing A) :via {:membership [(t_a A) (genl t_a thing)]}}

    ;; ---- argument declarations
    arg {:witness (arg relP 1 t_b)
         :via     {:widened [(arg relP 1 t_a) (genl t_a t_b)]}
         :given   [(relP A B)]
         :effect  [(t_b A)]
         :red {:widened #{:reach}}}
    arg1 {:witness (arg1 relP t_a) :via {:arg [(arg relP 1 t_a)]} :given [(relP A B)] :effect [(t_a A)]}
    arg2 {:witness (arg2 relP t_a) :via {:arg [(arg relP 2 t_a)]} :given [(relP A B)] :effect [(t_a B)]}
    arg3 {:witness (arg3 relP t_a) :via {:arg [(arg relP 3 t_a)]} :given [(relP A B D)] :effect [(t_a D)]}
    arg4 {:witness (arg4 relP t_a) :via {:arg [(arg relP 4 t_a)]} :given [(relP A B D E)] :effect [(t_a E)]}
    arg5 {:witness (arg5 relP t_a) :via {:arg [(arg relP 5 t_a)]} :given [(relP A B D E F)] :effect [(t_a F)]}
    genlArg {:witness (genlArg relP 1 t_b)
             :via     {:widened [(genlArg relP 1 t_a) (genl t_a t_b)]}
             :given   [(relP t_c B)]
             :effect  [(genl t_c t_b)]
             :red {:widened #{:reach}}}
    quotedArg {:witness (quotedArg relP 2 number)
               :via     {:widened [(quotedArg relP 2 integer)]}
               :effect  [[:refused (relP A "text")]]
               :red {:widened #{:reach}}}
    args {:witness (args relP t_b)
          :via     {:widened [(args relP t_a) (genl t_a t_b)]}
          :given   [(relP A B)]
          :effect  [(t_b A) (t_b B)]
          :red {:widened #{:reach}}}
    argsGenl {:witness (argsGenl relP t_b)
              :via     {:widened [(argsGenl relP t_a) (genl t_a t_b)]}
              :given   [(relP t_c t_d)]
              :effect  [(genl t_c t_b) (genl t_d t_b)]
              :red {:widened #{:reach}}}
    argAndRest {:witness (argAndRest relP 2 t_b)
                :via     {:widened [(argAndRest relP 2 t_a) (genl t_a t_b)]}
                :given   [(relP A B D)]
                :effect  [(t_b B) (t_b D)]
                :red {:widened #{:reach}}}
    argAndRestGenl {:witness (argAndRestGenl relP 2 t_b)
                    :via     {:widened [(argAndRestGenl relP 2 t_a) (genl t_a t_b)]}
                    :given   [(relP A t_c t_d)]
                    :effect  [(genl t_c t_b) (genl t_d t_b)]
                    :red {:widened #{:reach}}}
    quotedArgAndRest {:witness (quotedArgAndRest relP 2 number)
                      :via     {:widened [(quotedArgAndRest relP 2 integer)]}
                      :effect  [[:refused (relP A "text")]]
                      :red {:widened #{:reach}}}
    interArg {:witness (interArg relP 1 t_a 2 t_c)
              :via     {:widened [(interArg relP 1 t_a 2 t_b) (genl t_b t_c)]}
              :given   [(t_a A) (relP A B)]
              :effect  [(t_c B)]
              :red {:widened #{:reach}}}
    argArg {:witness (argArg relP 1 2) :given [(relP A t_a)] :effect [(t_a A)]}
    interArgEqual {:witness (interArgEqual relP 1 7 2 t_b)
                   :via     {:widened [(interArgEqual relP 1 7 2 t_a) (genl t_a t_b)]}
                   :given   [(relP 7 B)]
                   :effect  [(t_b B)]
                   :red {:widened #{:reach}}}
    interArgs {:witness (interArgs relP t_a) :given [(t_a A) (relP A B)] :effect [(t_a B)]}
    interArgAndRest {:witness (interArgAndRest relP 1 t_a) :given [(t_a A) (relP A B)] :effect [(t_a B)]}
    result {:witness (result AFn t_a) :given [(relP A (AFn B))] :effect [(t_a (AFn B))]}
    genlResult {:witness (genlResult AFn t_a)
                :given   [(reifiable_function AFn) (relP A (AFn t_b))]
                :effect  [(genl (AFn t_b) t_a)]}
    resultArg {:witness (resultArg AFn 1)
               :given   [(reifiable_function AFn) (relP A (AFn t_b))]
               :effect  [(t_b (AFn t_b))]}
    argN {:witness (argN A 1 (relP A B)) :query-only true :reach :bound}
    temporalIndexArg {:witness (temporalIndexArg relP 3) :effect [(time_indexed_relation relP)] :setup [(arg temporalIndexArg 1 time_indexed_relation)]}

    ;; ---- extents, storage and force
    decontextualized_predicate {:witness (decontextualized_predicate relP)
                                :given   [(ist CxA (relP A B))]
                                :effect  [(relP A B)]
                                :red {:rule #{:effect}}}
    eternal_predicate {:witness (eternal_predicate relP)
                       :given   [(ist (CxTimeFn CxA (YearFn 2000)) (relP A B))]
                       :effect  [(ist CxA (relP A B)) (time_invariant_relation relP)]}
    forced_decontextualized_predicate {:witness (forced_decontextualized_predicate relP)
                                       :effect  [[:stored-from CxA (relP A B)]]}
    forced_monotonic_predicate {:witness (forced_monotonic_predicate relP)
                                :given   [(relQ A B) (set/forwardRule (implies (relQ ?x ?y) (relP ?x ?y)))]
                                :effect  [[:unproved (relP A B)]]}
    forced_monotonic_between_predicates {:witness (forced_monotonic_between_predicates relP)
                                         :given   [(relR partOf properPartOf)
                                                   (set/forwardRule (implies (relR ?x ?y) (relP ?x ?y)))]
                                         :effect  [[:unproved (relP partOf properPartOf)]]}
    target_following_predicate {:witness (target_following_predicate relP)
                                :effect  [[:follows relP]]}
    abducible_predicate {:witness (abducible_predicate relP)
                         :effect  [[:abduces (relP A B)]]}
    not_assertible {:witness (not_assertible relP) :effect [[:refused (relP A B)]]}
    closed_extent_predicate {:witness (closed_extent_predicate relP)
                             :given   [(relP A B)]
                             :effect  [(not (relP B A))]}
    closedExtentForArg {:witness (closedExtentForArg relP 2 A)
                        :via     {:projection [(closedExtentForArg2 relP A)]}
                        :given   [(relP B A)]
                        :effect  [(not (relP D A))]}
    closedExtentForArg1 {:witness (closedExtentForArg1 relP A) :given [(relP A B)] :effect [(not (relP A D))]}
    closedExtentForArg2 {:witness (closedExtentForArg2 relP A) :given [(relP B A)] :effect [(not (relP D A))]}
    closedExtentForArg3 {:witness (closedExtentForArg3 relP A) :given [(relP B D A)] :effect [(not (relP D B A))]}
    closedExtentForArg4 {:witness (closedExtentForArg4 relP A) :given [(relP B D E A)] :effect [(not (relP D B E A))]}
    closedExtentForArg5 {:witness (closedExtentForArg5 relP A) :given [(relP B D E F A)] :effect [(not (relP D B E F A))]}
    modal_predicate {:witness (modal_predicate relP)
                     :given   [(ist CxAgentA (relQ B D))]
                     :effect  [(relP A (relQ B D))]}
    empty {:witness (empty t_a) :effect [[:refused (nonempty t_a)]]}
    nonempty {:witness (nonempty t_a) :via {:member [(t_a A)]} :effect [[:refused (empty t_a)]]
              :red {:member #{:reach :effect}}}

    ;; ---- functions and contexts
    reifiable_function {:witness (reifiable_function AFn)
                        :given   [(relP A (AFn B))]
                        :effect  [[:reified (AFn B)]]}
    unreifiable_function {:witness (unreifiable_function AFn)
                          :effect  [[:refused (reifiable_function AFn)]]}
    natFormula {:witness (natFormula A (AFn B))}
    functionCorrespondingPredicate {:witness (functionCorrespondingPredicate AFn relP 2)
                                    :via     {:binary [(functionCorrespondingBinaryPredicate AFn relP)]}
                                    :setup   [(reifiable_function AFn)]
                                    :given   [(relQ D (AFn A))]
                                    :effect  [(relP A (AFn A))]}
    functionCorrespondingBinaryPredicate {:witness (functionCorrespondingBinaryPredicate AFn relP)
                                          :setup   [(reifiable_function AFn)]
                                          :given   [(relQ D (AFn A))]
                                          :effect  [(relP A (AFn A))]}
    contextArgSubrelation {:witness (contextArgSubrelation CxFn 1 genl)
                           :setup   [(result CxFn context)]
                           :given   [(set/monotonic (genl t_a t_b)) (ist (CxFn t_a) (relP A B)) (ist (CxFn t_b) (relP B A))]
                           :effect  [(ist (CxFn t_a) (relP B A))]}
    contextArgGenlCx {:witness (contextArgGenlCx CxFn 1)
                      :setup   [(result CxFn context)]
                      :given   [(ist (CxFn CxA A) (relP A B)) (ist CxA (relP B A))]
                      :effect  [(ist (CxFn CxA A) (relP B A))]}
    contextArgFold {:witness (contextArgFold CxFn 1 TimeIntersectionFn)}
    contextArgCalendarSpelling {:witness (contextArgCalendarSpelling CxFn 2)
                                :setup   [(result CxFn context)]
                                :given   [(ist (CxFn CxA (YearFn 2000)) (relP A B))]
                                :effect  [(ist (CxFn CxA (DatetimeFn "2000")) (relP A B))]}
    contextsOrderedBothWays {:witness (contextsOrderedBothWays CxA CxB)}
    non_eternal_time_slice_context {:witness (non_eternal_time_slice_context CxA)
                                    :effect  [[:refused (cxTimeOf CxA Forever)]]
                                    :red {:rule #{:effect}}}
    time_slice_context {:witness (time_slice_context CxA)
                        :via     {:non_eternal [(non_eternal_time_slice_context CxA)]
                                  ;; an inferred slice membership refuses no Forever
                                  :time        {:from [(cxTimeOf CxA (YearFn 2000))] :effect []}}
                        :effect  [[:refused (cxTimeOf CxA Forever)]]
                        :red {:rule #{:effect}}}
    cxTimeOf {:witness (cxTimeOf CxA (YearFn 2000))
              :effect  [(non_eternal_time_slice_context CxA)]}
    cxMonadOf {:witness (cxMonadOf (CxTimeFn CxA (YearFn 2000)) CxA)
               :from   [(ist (CxTimeFn CxA (YearFn 2000)) (relP A B))]
               :query-only true :reach :bound
               :red {:query-only #{:rules-first :rules-last :source-last}}}
    genlMonad {:witness (genlMonad CxA CxB) :from [(genlCx CxA CxB)] :query-only true :reach :bound
               :red {:query-only #{:rules-first :rules-last :source-last}}}
    subtimeOf {:witness (subtimeOf (YearFn 1990) D)
               :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)
                         (intermittent_time D) (timeOf A D)]
               :via     {:subinterval [(subintervalOf (YearFn 1990) D)]}
               :effect  [(partOf (YearFn 1990) D)
                         [:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]
               :red {:rule #{:effect}}}
    subintervalOf {:witness (subintervalOf A Forever) :setup [(time_interval A)] :computed true
                   :red {:computed #{:reach}}}
    includesInstant {:witness (includesInstant Forever A) :setup [(time_point A)] :computed true
                     :red {:computed #{:reach}}}
    startDate {:witness (startDate A (YearFn 2000))
               :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)]
               :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 1990)) (relP A B))]]}
    endDate {:witness (endDate A (YearFn 1990))
             :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)]
             :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]}
    partOf {:witness (partOf (YearFn 1990) D)
            :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)
                      (intermittent_time D) (timeOf A D)]
            :via     {:subtime    [(subtimeOf (YearFn 1990) D)]
                      :proper     [(properPartOf (YearFn 1990) D)]
                      ;; a part of a piece is not a piece, so it bounds nothing
                      :transitive {:from [(partOf (YearFn 1990) E) (partOf E D)] :effect []}}
            :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]
            :red {:rule #{:effect} :transitive #{:reach}}}
    intermittent_time {:witness (intermittent_time D)
                       :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)
                                 (timeOf A D) (partOf (YearFn 1990) D)]
                       :via     {:covering [(time D) (not (uninterrupted_time D))]}
                       :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]
                       :red {:covering #{:reach :effect}}}
    timeOf {:witness (timeOf A (YearFn 1990))
            :setup   [(binary_predicate relP) (existenceBoundedInArg relP 1)]
            :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]
            :red {:rule #{:effect}}}
    existenceBoundedInArg {:witness (existenceBoundedInArg relP 1)
                           :setup   [(binary_predicate relP) (endDate A (YearFn 1990))]
                           :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (relP A B))]]}
    time_invariant_relation {:witness (time_invariant_relation t_a)
                             :setup   [(unary_predicate t_a) (disjoint t_a sempiternal)
                                       (endDate A (YearFn 1990))]
                             :via     {:subtype [(genl t_m time_invariant_relation) (t_m t_a)]
                                       ;; the existence of its argument bounds no eternal predicate
                                       :eternal {:from [(eternal_predicate t_a)] :effect []}}
                             :effect  [[:withheld (ist (CxTimeFn CxUniverse (YearFn 2000)) (t_a A))]]}
    time_varying_relation {:witness (time_varying_relation relP)
                           :setup   [(binary_predicate relP) (cxTimeOf CxA Forever)]
                           :via     {:subtype [(genl t_m time_varying_relation) (t_m relP)]}
                           :effect  [[:withheld (ist CxA (relP A B))]]}

    ;; ---- definitions, generators and audits
    defnNecessary {:witness (defnNecessary t_a (relP ?x A)) :given [(t_a B)] :effect [(relP B A)] :underivable [:not-range-restricted "its condition is written over ?x, which a rule conclusion leaves unbound"] :unprobed true
                   :red {:asserted #{:reach}}}
    defnSufficient {:witness (defnSufficient t_a (relP ?x A)) :given [(relP B A)] :effect [(t_a B)] :underivable [:not-range-restricted "its condition is written over ?x, which a rule conclusion leaves unbound"] :unprobed true
                    :red {:asserted #{:reach}}}
    defnIff {:witness (defnIff t_a (relP ?x A)) :given [(relP B A) (t_a D)] :effect [(t_a B) (relP D A)] :underivable [:not-range-restricted "its condition is written over ?x, which a rule conclusion leaves unbound"] :unprobed true
             :red {:asserted #{:reach}}}
    predAllInstance {:witness (predAllInstance relP t_a B) :given [(t_a A)] :effect [(relP A B)]}
    predInstanceAll {:witness (predInstanceAll relP B t_a) :given [(t_a A)] :effect [(relP B A)]}
    predAllExists {:witness (predAllExists relP t_a t_b) :given [(t_a A)]
                   :effect  [[:audited A]]}
    predExistsAll {:witness (predExistsAll relP t_b t_a) :given [(t_a A)] :effect [[:audited A]]}
    predExistsInstance {:witness (predExistsInstance relP t_a A) :effect [[:audited A]]}
    predInstanceExists {:witness (predInstanceExists relP A t_a) :effect [[:audited A]]}
    predAllSpecified {:witness (predAllSpecified relP t_a)
                      :given   [(arg relP 1 t_a) (arg relP 2 t_b) (t_a A)]
                      :effect  [[:audited A]]}
    predSpecifiedAll {:witness (predSpecifiedAll relP t_a)
                      :given   [(arg relP 1 t_b) (arg relP 2 t_a) (t_a A)]
                      :effect  [[:audited A]]}
    predAllQuotedSpecified {:witness (predAllQuotedSpecified relP string)
                            :effect  [[:audited relP]]}
    predSpecifiedAllQuoted {:witness (predSpecifiedAllQuoted relP string)
                            :effect  [[:audited relP]]}
    indeterminate_term {:witness (indeterminate_term A) :effect [[:unproved (different A B)]]}
    placeholder_term {:witness (placeholder_term A) :effect [[:refused (indeterminate_term A)]]}
    proxy_term {:witness (proxy_term A)
                :given   [(functional relP) (relP D A) (relP D B)]
                :effect  [(equals A B)]}

    ;; ---- metadata and meta-sentexes
    comment {:witness (comment relP "a relation") :effect [[:described relP "a relation"]]}
    seeAlso {:witness (seeAlso relP relQ)}
    termsRelated {:witness (termsRelated relP relQ)}
    predicateDisplayOrder {:witness (predicateDisplayOrder relP relQ)
                           :effect  [[:display-order relP relQ]]}
    definitional_predicate {:witness (definitional_predicate relP) :effect [[:unclassified relP]]}
    acknowledgedFinding {:witness (acknowledgedFinding :rule-macro (Quote (symmetric relP)) "reviewed")}
    calculus_predicate {:witness (calculus_predicate relP)}
    believes {:witness (believes A (relP B D))
              :via     {:projected [(ist CxAgentA (relP B D))]}
              :red {:projected #{:reach}}}
    ist {:witness (ist CxA (relP A B))
         :not-stored "assert stores the sentence in the context ist names, and no ist sentex"}
    except {:witness (except (sentexHandle (relP A B))) :setup [(relP A B)] :effect [[:unproved (relP A B)]]}
    exceptWhen {:witness (exceptWhen (relQ ?x ?y) (implies (relP ?x ?y) (relR ?x ?y)))
                :not-stored "assert stores the rule and the exception apart, the exception naming the rule's handle"}
    defeat {:witness (defeat (sentexHandle (relP A B)))
            :setup   [(relP A B) (set/monotonic (relP B A))]
            :via     {:nogood [(asymmetric relP)]}
            :effect  [[:unproved (relP A B)]]
            :unassertable [:derived-only "only a placed nogood or a guard stores a defeat"]
            :underivable  [:derived-only "a rule concluding one is refused as an assert is"]
            :reach        :derived-only}
    contradicts {:witness (contradicts (sentexHandle (relP A B)) (sentexHandle (relP B A)))
                 :setup   [(relP A B) (relP B A)]
                 :via     {:nogood [(asymmetric relP)]}}

    ;; ---- computed: the prover answers
    lessThan {:witness (lessThan 1 2) :computed true :reach :bound}
    greaterThan {:witness (greaterThan 2 1) :computed true :reach :bound}
    evaluate {:witness (evaluate 3 (+ 1 2)) :computed true :reach :bound}
    matchesPattern {:witness (matchesPattern "abc" "a.c") :computed true :reach :bound}
    dimensionOf {:witness (dimensionOf A Mass)
                 :given   [(conversionFactor A Kilogram 2)]
                 :effect  [(quantityLessThan (QuantityFn 1 Kilogram) (QuantityFn 1 A))]}
    conversionFactor {:witness (conversionFactor A Kilogram 2)
                      :given   [(dimensionOf A Mass)]
                      :effect  [(quantityLessThan (QuantityFn 1 Kilogram) (QuantityFn 1 A))]}
    sameQuantity {:witness (sameQuantity (QuantityFn 1 Kilogram) (QuantityFn 1000 Gram)) :computed true :reach :bound}
    quantityLessThan {:witness (quantityLessThan (QuantityFn 1 Gram) (QuantityFn 1 Kilogram)) :computed true :reach :bound}
    quantityGreaterThan {:witness (quantityGreaterThan (QuantityFn 1 Kilogram) (QuantityFn 1 Gram)) :computed true :reach :bound}
    quantityLessThanOrEqual {:witness (quantityLessThanOrEqual (QuantityFn 1 Gram) (QuantityFn 1 Kilogram)) :computed true :reach :bound}
    quantityGreaterThanOrEqual {:witness (quantityGreaterThanOrEqual (QuantityFn 1 Kilogram) (QuantityFn 1 Gram)) :computed true :reach :bound}
    measuresAgree {:witness (measuresAgree (QuantityFn 1 Kilogram) (QuantityFn 1000 Gram)) :computed true :reach :bound}
    string {:witness (string "abc") :computed true :reach :bound}
    number {:witness (number 5) :computed true :reach :bound}
    integer {:witness (integer 5) :computed true :reach :bound}
    keyword {:witness (keyword :abc) :computed true :reach :bound}
    boolean {:witness (boolean true) :computed true :reach :bound}
    character {:witness (character \a) :computed true :reach :bound}
    symbol {:witness (symbol (Quote A)) :computed true
            :red {:computed #{:reach}}}
    positive_integer {:witness (positive_integer 5)}
    negative_integer {:witness (negative_integer -5)}
    non_negative_integer {:witness (non_negative_integer 5)}
    non_positive_integer {:witness (non_positive_integer -5)}
    unrepresented_term {:witness (unrepresented_term (Quote "abc")) :computed true
                        :red {:computed #{:reach}}}
    formula {:witness (formula (Quote (relP A B))) :computed true :setup [(binary_predicate relP)]
             :red {:computed #{:reach}}}
    sentence {:witness (sentence (Quote (and (relP A B) (relP B A)))) :computed true :setup [(binary_predicate relP)]
              :red {:computed #{:reach}}}
    non_atomic_term {:witness (non_atomic_term (Quote (AFn A))) :computed true :setup [(unary_function AFn)]
                     :red {:computed #{:reach}}}
    atomic_expression {:witness (atomic_expression (Quote A)) :computed true
                       :red {:computed #{:reach}}}
    atomic_term {:witness (atomic_term (Quote A)) :computed true
                 :red {:computed #{:reach}}}
    closed_expression {:witness (closed_expression (Quote (relP A B))) :computed true
                       :red {:computed #{:reach}}}
    closed_literal {:witness (closed_literal (Quote (relP A B))) :computed true :setup [(binary_predicate relP)]
                    :red {:computed #{:reach}}}
    closed_predication {:witness (closed_predication (Quote (relP A B))) :computed true :setup [(binary_predicate relP)]
                        :red {:computed #{:reach}}}
    denotational_term {:witness (denotational_term (Quote A)) :computed true
                       :red {:computed #{:reach}}}
    expression {:witness (expression (Quote (relP A B))) :computed true
                :red {:computed #{:reach}}}
    ill_formed {:witness (ill_formed (Quote (relP A))) :computed true :setup [(binary_predicate relP)]
                :red {:computed #{:reach}}}
    ill_formed_expression {:witness (ill_formed_expression (Quote (AFn A B))) :computed true :setup [(unary_function AFn)]
                           :red {:computed #{:reach}}}
    ill_formed_sentence {:witness (ill_formed_sentence (Quote (relP A))) :computed true :setup [(binary_predicate relP)]
                         :red {:computed #{:reach}}}
    literal {:witness (literal (Quote (relP A B))) :computed true :setup [(binary_predicate relP)]
             :red {:computed #{:reach}}}
    non_atomic_expression {:witness (non_atomic_expression (Quote (relP A B))) :computed true
                           :red {:computed #{:reach}}}
    open_expression {:witness (open_expression (Quote (relP ?x B))) :computed true
                     :red {:computed #{:reach}}}
    open_formula {:witness (open_formula (Quote (and (relP ?x B) (relP B ?x)))) :computed true :setup [(binary_predicate relP)]
                  :red {:computed #{:reach}}}
    open_literal {:witness (open_literal (Quote (relP ?x B))) :computed true :setup [(binary_predicate relP)]
                  :red {:computed #{:reach}}}
    open_predication {:witness (open_predication (Quote (relP ?x B))) :computed true :setup [(binary_predicate relP)]
                      :red {:computed #{:reach}}}
    predication {:witness (predication (Quote (relP A B))) :computed true :setup [(binary_predicate relP)]
                 :red {:computed #{:reach}}}
    sentex_handle_term {:witness (sentex_handle_term (Quote (sentexHandle 5))) :computed true
                        :red {:computed #{:reach}}}
    variable {:witness (variable (Quote ?x)) :computed true
              :red {:computed #{:reach}}}
    wff_expression {:witness (wff_expression (Quote (AFn A))) :computed true :setup [(unary_function AFn)]
                    :red {:computed #{:reach}}}

    ;; ---- query operators
    minCommonGenl {:witness (minCommonGenl t_c t_a t_b) :from [(genl t_a t_c) (genl t_b t_c)] :query-only true :reach :bound
                   :red {:query-only #{:rules-first :rules-last :source-last}}}
    maxCommonSpec {:witness (maxCommonSpec t_c t_a t_b) :from [(genl t_c t_a) (genl t_c t_b)] :query-only true :reach :bound
                   :red {:query-only #{:rules-first :rules-last :source-last}}}
    elementOf {:witness (elementOf A (SetFn A B)) :query-only true :reach :bound}
    cardinalityOf {:witness (cardinalityOf 2 (SetFn A B)) :query-only true :reach :bound}
    multiplicityOf {:witness (multiplicityOf 2 A (MultisetFn A A)) :query-only true :reach :bound}
    valueAt {:witness (valueAt A 1 (ListFn A B)) :query-only true :reach :bound}
    listOf {:witness (listOf (ListFn A B) A B) :query-only true :reach :bound}
    multisetOf {:witness (multisetOf (MultisetFn A B) A B) :query-only true :reach :bound}
    setOf {:witness (setOf (SetFn A B) A B) :query-only true :reach :bound}
    mapOf {:witness (mapOf (MapFn (EntryFn A B)) (EntryFn A B)) :query-only true :reach :bound}
    entryOf {:witness (entryOf (EntryFn A B) A B) :query-only true :reach :bound}
    unknown {:witness (unknown (relP A B)) :query-only true
             :read [(unknown (relP ?v0 ?v1)) [?v0 ?v1] [A B]] :reach :bound}
    stored {:witness (stored (relP A B)) :from [(relP A B)] :query-only true
            :read [(stored (relP ?v0 ?v1)) [?v0 ?v1] [A B]]}
    monotonic {:witness (monotonic (genl t_a t_b)) :from [(set/monotonic (genl t_a t_b))] :query-only true
               :read [(monotonic (genl ?v0 ?v1)) [?v0 ?v1] [t_a t_b]]
               :red {:query-only #{:rules-last :source-last}}}
    thereExists {:witness (thereExists ?x (relP A ?x)) :from [(relP A B)] :query-only true
                 :read [(thereExists ?x (relP ?v0 ?x)) [?v0] [A]]}
    forall {:witness (forall ?x (implies (relP A ?x) (relQ A ?x))) :from [(relP A B) (relQ A B)] :query-only true
            :read [(forall ?x (implies (relP ?v0 ?x) (relQ ?v0 ?x))) [?v0] [A]] :reach :bound}
    bravely {:witness (bravely (relP A B)) :from [(relP A B)] :query-only true :reasoner :brave-cautious
             :read [(bravely (relP ?v0 ?v1)) [?v0 ?v1] [A B]] :reach :bound
             :red {:query-only #{:rules-first :rules-last :source-last}}}
    cautiously {:witness (cautiously (relP A B)) :from [(relP A B)] :query-only true :reasoner :brave-cautious
                :read [(cautiously (relP ?v0 ?v1)) [?v0 ?v1] [A B]] :reach :bound
                :red {:query-only #{:rules-first :rules-last :source-last}}}
    totalDuration {:witness (totalDuration (list A) (QuantityFn 1 Hour))
                   :from [(length A (QuantityFn 1 Hour))] :query-only true :reasoner :duration :reach :bound
                   :red {:query-only #{:rules-first :rules-last}}}
    overlapDuration {:witness (overlapDuration A B (QuantityFn 1 Hour))
                     :from [(length A (QuantityFn 1 Hour)) (length B (QuantityFn 2 Hour)) (during A B)]
                     :query-only true :reasoner :duration :reach :bound
                     :red {:query-only #{:rules-first :rules-last}}}
    agg/count {:witness (agg/count 1 ?x (relP A ?x)) :from [(relP A B)] :query-only true :refusal :not-ground
               :read [(agg/count ?v0 ?x (relP A ?x)) [?v0] [1]]}
    agg/sum {:witness (agg/sum 5 ?x (relP A ?x)) :from [(relP A 5)] :query-only true :refusal :not-ground
             :read [(agg/sum ?v0 ?x (relP A ?x)) [?v0] [5]]}
    agg/min {:witness (agg/min 5 ?x (relP A ?x)) :from [(relP A 5)] :query-only true :refusal :not-ground
             :read [(agg/min ?v0 ?x (relP A ?x)) [?v0] [5]]}
    agg/max {:witness (agg/max 5 ?x (relP A ?x)) :from [(relP A 5)] :query-only true :refusal :not-ground
             :read [(agg/max ?v0 ?x (relP A ?x)) [?v0] [5]]}
    agg/avg {:witness (agg/avg 5 ?x (relP A ?x)) :from [(relP A 5)] :query-only true :refusal :not-ground
             :read [(agg/avg ?v0 ?x (relP A ?x)) [?v0] [5]] :reach :bound}})
