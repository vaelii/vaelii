;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.conjunctive-prover-test
  "The `ConjunctiveProver` protocol: a prover that answers two or more literals of a
  conjunction in one read, consulted before the engine's ordered join."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.inference :as inference]
            [vaelii.impl.types.prover :as prover-types]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- variable? [x] (and (symbol? x) (str/starts-with? (name x) "?")))

(defn- match-args
  "The bindings extending `bindings` that unify the argument pattern `pattern` with the
  ground tuple `tuple`, or nil."
  [pattern tuple bindings]
  (when (= (count pattern) (count tuple))
    (reduce (fn [b [p t]]
              (cond
                (variable? p) (if (contains? b p)
                                (if (= (get b p) t) b (reduced nil))
                                (assoc b p t))
                (= p t)       b
                :else         (reduced nil)))
            bindings (map vector pattern tuple))))

(defn- literal-rows [rows literal bindings]
  (keep #(match-args (rest literal) % bindings) (get rows (first literal))))

(defn- row-answers
  "The bindings of the in-memory join of `literals` over `rows`."
  [rows literals]
  (reduce (fn [acc lit]
            (vec (mapcat #(literal-rows rows lit %) acc)))
          [{}]
          literals))

(defn- passes-filter? [bindings [op a b]]
  (let [va (if (variable? a) (get bindings a) a)
        vb (if (variable? b) (get bindings b) b)]
    (when (and (number? va) (number? vb))
      (case op
        lessThan    (< va vb)
        greaterThan (> va vb)
        false))))

(defn- join-answers
  "The in-memory join of `claim`'s literals over `rows`, filtered by its comparison
  literals and projected onto `project`."
  [rows claim project]
  (let [filters (:filters claim)]
    (->> (row-answers rows (:literals claim))
         (filter #(every? (partial passes-filter? %) filters))
         (map #(select-keys % project))
         distinct)))

(defrecord PlainStub [preds rows]
  prover-types/Prover
  (applicable? [_ _ goal _] (and (sequential? goal) (contains? preds (first goal))))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve [_ _ goal _] (distinct (literal-rows rows goal {})))
  prover-types/BackingProver
  (backs? [_ _ pred _] (contains? preds pred)))

(defrecord JoinStub [preds rows calls]
  prover-types/Prover
  (applicable? [_ _ goal _] (and (sequential? goal) (contains? preds (first goal))))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve [_ _ goal _] (distinct (literal-rows rows goal {})))
  prover-types/BackingProver
  (backs? [_ _ pred _] (contains? preds pred))
  prover-types/ConjunctiveProver
  (claim-conjunction [_ _ literals _]
    (let [lits  (filterv #(and (seq? %) (contains? preds (first %))) literals)
          vars  (reduce into #{} (map #(filter variable? (rest %)) lits))
          filts (filterv (fn [l]
                           (and (seq? l)
                                (contains? '#{lessThan greaterThan} (first l))
                                (some vars (rest l))))
                         literals)]
      (when (>= (count lits) 2)
        {:literals lits :filters filts})))
  (solve-claimed [_ _ claim _ {:keys [project]}]
    (swap! calls conj {:claim claim :project project})
    (join-answers rows claim project)))

(defrecord ContextJoinStub [preds rows contexts calls]
  prover-types/Prover
  (applicable? [_ _ goal ctx]
    (and (sequential? goal) (contains? preds (first goal)) (contains? contexts ctx)))
  (est-bindings [_ _ goal _] (if (every? (complement variable?) (rest goal)) 1 10))
  (cost [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve [_ _ goal _] (distinct (literal-rows rows goal {})))
  prover-types/BackingProver
  (backs? [_ _ pred ctx] (and (contains? preds pred) (contains? contexts ctx)))
  prover-types/BackingContexts
  (backed-contexts [_] contexts)
  prover-types/ConjunctiveProver
  (claim-conjunction [_ _ literals ctx]
    (let [lits (filterv #(and (seq? %) (contains? preds (first %)) (contains? contexts ctx))
                        literals)]
      (when (>= (count lits) 2)
        {:literals lits :filters []})))
  (solve-claimed [_ _ claim _ {:keys [project]}]
    (swap! calls conj {:claim claim :project project})
    (join-answers rows claim project)))

(def ^:private shipped-dfs
  "The two vars that route `prove` to the DFS chainer, which holds the group hook."
  [#'v/*query-engine* #'inference/*max-depth*])

(defn- sample [pred-a pred-b]
  (let [a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        c (tu/tmp-ind "TmpC")
        x (tu/tmp-ind "TmpX")
        y (tu/tmp-ind "TmpY")
        z (tu/tmp-ind "TmpZ")]
    {:a a :b b :c c :x x :y y :z z
     :rows {pred-a [[a 1] [b 2] [c 3]]
            pred-b [[1 x] [2 y] [3 z]]}}))

(tu/deftest-kb a-conjunctive-prover-answers-a-claimed-group-in-one-read
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        {:keys [a b c x y z rows]} (sample p q)
        goal [(list p '?x '?n) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}}
        calls (atom [])
        plain (->PlainStub #{p q} rows)]
    (v/add-prover kb plain)
    (is (= expected (set (v/query kb goal 'CxUniverse))))
    (v/remove-prover kb plain)
    (v/add-prover kb (->JoinStub #{p q} rows calls))
    (testing "the claimed group is answered once and the answers match the ordered join"
      (is (= expected (set (v/query kb goal 'CxUniverse))))
      (is (= 1 (count @calls)))
      (is (= #{'?x '?n '?y} (:project (first @calls)))))
    (testing "a conjunction in the reverse order claims the same group"
      (reset! calls [])
      (is (= expected (set (v/query kb (vec (reverse goal)) 'CxUniverse))))
      (is (= 1 (count @calls))))))

(tu/deftest-kb a-comparison-over-a-join-variable-is-claimed-and-consumed
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        {:keys [a b x y rows]} (sample p q)
        goal [(list p '?x '?n) (list 'lessThan '?n 3) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y}}
        calls (atom [])
        plain (->PlainStub #{p q} rows)]
    (v/add-prover kb plain)
    (is (= expected (set (v/query kb goal 'CxUniverse))))
    (v/remove-prover kb plain)
    (v/add-prover kb (->JoinStub #{p q} rows calls))
    (is (= expected (set (v/query kb goal 'CxUniverse))))
    (is (= 1 (count @calls)))
    (is (= [(list 'lessThan '?n 3)] (:filters (:claim (first @calls)))))))

(tu/deftest-kb a-rule-antecedent-group-projects-away-the-existential-variable
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        r (tu/tmp-pred "relR")
        {:keys [a b c x y z rows]} (sample p q)
        expected #{{'?x a '?y x} {'?x b '?y y} {'?x c '?y z}}
        calls (atom [])]
    (v/add-prover kb (->JoinStub #{p q} rows calls))
    (v/assert kb (list 'implies (list 'and (list p '?x '?n) (list q '?n '?y))
                       (list r '?x '?y))
              'CxUniverse {:strength :monotonic})
    (tu/with-shipped shipped-dfs
      (is (= expected (set (v/prove kb (list r '?x '?y) 'CxUniverse)))))
    (is (= 1 (count @calls)))
    (is (= #{'?var0 '?var2} (:project (first @calls))))
    (is (not (contains? (:project (first @calls)) '?var1)))))

(tu/deftest-kb a-stored-fact-for-a-claimed-literal-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        d (tu/tmp-ind "TmpD")
        {:keys [a b c x y z rows]} (sample p q)
        goal [(list p '?x '?n) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}
                   {'?x d '?n 1 '?y x}}
        without #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}}
        calls (atom [])
        prover (->JoinStub #{p q} rows calls)
        fact (list p d 1)
        answers (fn []
                  (reset! calls [])
                  [(set (v/query kb goal 'CxUniverse)) (count @calls)])]
    (testing "the prover arrives before the stored fact"
      (v/add-prover kb prover)
      (let [[baseline n] (answers)]
        (is (= without baseline))
        (is (= 1 n))
        (let [h (v/assert kb fact 'CxUniverse {:strength :monotonic})]
          (let [[with-fact n2] (answers)]
            (is (= expected with-fact))
            (is (zero? n2)))
          (v/retract! kb h)
          (let [[after n3] (answers)]
            (is (= without after))
            (is (= 1 n3))
            (is (= baseline after))))))
    (v/remove-prover kb prover)
    (testing "the stored fact arrives before the prover"
      (let [h (v/assert kb fact 'CxUniverse {:strength :monotonic})]
        (v/add-prover kb prover)
        (let [[with-fact n] (answers)]
          (is (= expected with-fact))
          (is (zero? n)))
        (v/retract! kb h)
        (let [[after n] (answers)]
          (is (= without after))
          (is (= 1 n)))))))

(tu/deftest-kb a-rule-concluding-a-claimed-literal-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        s (tu/tmp-pred "relS")
        e (tu/tmp-ind "TmpE")
        {:keys [a b c x y z rows]} (sample p q)
        goal [(list p '?x '?n) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}
                   {'?x e '?n 2 '?y y}}
        without #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}}
        calls (atom [])
        prover (->JoinStub #{p q} rows calls)
        rule (list 'implies (list s '?x '?n) (list p '?x '?n))
        fact (list s e 2)
        answers (fn []
                  (reset! calls [])
                  [(tu/with-shipped shipped-dfs
                     (set (v/prove kb goal 'CxUniverse)))
                   (count @calls)])]
    (testing "the prover arrives before the rule and its fact"
      (v/add-prover kb prover)
      (let [[baseline n] (answers)]
        (is (= without baseline))
        (is (= 1 n))
        (let [rh (v/assert kb rule 'CxUniverse {:strength :monotonic})
              fh (v/assert kb fact 'CxUniverse {:strength :monotonic})]
          (let [[with-rule n2] (answers)]
            (is (= expected with-rule))
            (is (zero? n2)))
          (v/retract! kb rh)
          (let [[after n3] (answers)]
            (is (= without after))
            (is (= 1 n3))
            (is (= baseline after)))
          (v/retract! kb fh))))
    (v/remove-prover kb prover)
    (testing "the rule and its fact arrive before the prover"
      (let [rh (v/assert kb rule 'CxUniverse {:strength :monotonic})
            fh (v/assert kb fact 'CxUniverse {:strength :monotonic})]
        (v/add-prover kb prover)
        (let [[with-rule n] (answers)]
          (is (= expected with-rule))
          (is (zero? n)))
        (v/retract! kb rh)
        (let [[after n] (answers)]
          (is (= without after))
          (is (= 1 n)))
        (v/retract! kb fh)))
    (v/remove-prover kb prover)
    (testing "retracting only the fact keeps the rule's claim decline"
      (let [rh (v/assert kb rule 'CxUniverse {:strength :monotonic})
            fh (v/assert kb fact 'CxUniverse {:strength :monotonic})]
        (v/add-prover kb prover)
        (v/retract! kb fh)
        (let [[no-fact n] (answers)]
          (is (= without no-fact))
          (is (zero? n)))
        (v/retract! kb rh)
        (let [[after n] (answers)]
          (is (= without after))
          (is (= 1 n)))))))

(tu/deftest-kb another-applicable-prover-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        d (tu/tmp-ind "TmpD")
        w (tu/tmp-ind "TmpW")
        rows {p [[a 1] [b 2]]
              q [[1 w]]}
        plain-rows {p [[d 4]]
                    q [[4 w]]}
        goal [(list p '?x '?n) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y w} {'?x d '?n 4 '?y w}}
        calls (atom [])
        join (->JoinStub #{p q} rows calls)
        plain (->PlainStub #{p q} plain-rows)]
    (testing "the conjunctive prover arrives before the plain prover"
      (v/add-prover kb join)
      (v/add-prover kb plain)
      (is (= expected (set (v/query kb goal 'CxUniverse))))
      (is (empty? @calls))
      (v/remove-prover kb join)
      (v/remove-prover kb plain))
    (testing "the plain prover arrives before the conjunctive prover"
      (v/add-prover kb plain)
      (v/add-prover kb join)
      (is (= expected (set (v/query kb goal 'CxUniverse))))
      (is (empty? @calls)))))

(tu/deftest-kb a-stored-fact-on-a-claimed-filter-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        a (tu/tmp-ind "TmpA")
        x (tu/tmp-ind "TmpX")
        rows {p [[a "abc"]]
              q [["abc" x]]}
        goal [(list p '?x '?n) (list q '?n '?y) (list 'lessThan '?n 4)]
        expected #{{'?x a '?n "abc" '?y x}}
        calls (atom [])
        prover (->JoinStub #{p q} rows calls)
        fact (list 'lessThan "abc" 4)
        answers (fn []
                  (reset! calls [])
                  [(set (v/query kb goal 'CxUniverse)) (count @calls)])]
    (testing "the prover arrives before the stored filter fact"
      (v/add-prover kb prover)
      (let [[baseline n] (answers)]
        (is (empty? baseline))
        (is (= 1 n))
        (let [h (v/assert kb fact 'CxUniverse {:strength :monotonic})]
          (let [[with-fact n2] (answers)]
            (is (= expected with-fact))
            (is (zero? n2)))
          (v/retract! kb h)
          (let [[after n3] (answers)]
            (is (empty? after))
            (is (= 1 n3))
            (is (= baseline after))))))
    (v/remove-prover kb prover)
    (testing "the stored filter fact arrives before the prover"
      (let [h (v/assert kb fact 'CxUniverse {:strength :monotonic})]
        (v/add-prover kb prover)
        (let [[with-fact n] (answers)]
          (is (= expected with-fact))
          (is (zero? n)))
        (v/retract! kb h)
        (let [[after n] (answers)]
          (is (empty? after))
          (is (= 1 n)))))))

(tu/deftest-kb another-applicable-prover-on-a-claimed-filter-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        a (tu/tmp-ind "TmpA")
        x (tu/tmp-ind "TmpX")
        rows {p [[a 1]]
              q [[1 x]]}
        goal [(list p '?x '?n) (list q '?n '?y) (list 'lessThan '?n 4)]
        expected #{{'?x a '?n 1 '?y x}}
        calls (atom [])
        join (->JoinStub #{p q} rows calls)
        plain (->PlainStub #{'lessThan} {'lessThan [[1 4]]})]
    (testing "the conjunctive prover arrives before the filter prover"
      (v/add-prover kb join)
      (v/add-prover kb plain)
      (is (= expected (set (v/query kb goal 'CxUniverse))))
      (is (empty? @calls))
      (v/remove-prover kb join)
      (v/remove-prover kb plain))
    (testing "the filter prover arrives before the conjunctive prover"
      (v/add-prover kb plain)
      (v/add-prover kb join)
      (is (= expected (set (v/query kb goal 'CxUniverse))))
      (is (empty? @calls)))))

(tu/deftest-kb a-rule-concluding-a-claimed-filter-keeps-the-ordered-join
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        s (tu/tmp-pred "relS")
        a (tu/tmp-ind "TmpA")
        x (tu/tmp-ind "TmpX")
        rows {p [[a 1]]
              q [[1 x]]}
        goal [(list p '?x '?n) (list q '?n '?y) (list 'lessThan '?n 4)]
        expected #{{'?x a '?n 1 '?y x}}
        calls (atom [])
        prover (->JoinStub #{p q} rows calls)
        rule (list 'implies (list s '?v) (list 'lessThan '?v 4))
        fact (list s 1)
        answers (fn []
                  (reset! calls [])
                  [(tu/with-shipped shipped-dfs
                     (set (v/prove kb goal 'CxUniverse)))
                   (count @calls)])]
    (testing "the prover arrives before the rule and its fact"
      (v/add-prover kb prover)
      (let [[baseline n] (answers)]
        (is (= expected baseline))
        (is (= 1 n))
        (let [rh (v/assert kb rule 'CxUniverse {:strength :monotonic})
              fh (v/assert kb fact 'CxUniverse {:strength :monotonic})]
          (let [[with-rule n2] (answers)]
            (is (= expected with-rule))
            (is (zero? n2)))
          (v/retract! kb rh)
          (let [[after n3] (answers)]
            (is (= expected after))
            (is (= 1 n3)))
          (v/retract! kb fh))))
    (v/remove-prover kb prover)
    (testing "the rule and its fact arrive before the prover"
      (let [rh (v/assert kb rule 'CxUniverse {:strength :monotonic})
            fh (v/assert kb fact 'CxUniverse {:strength :monotonic})]
        (v/add-prover kb prover)
        (let [[with-rule n] (answers)]
          (is (= expected with-rule))
          (is (zero? n)))
        (v/retract! kb rh)
        (let [[after n] (answers)]
          (is (= expected after))
          (is (= 1 n)))
        (v/retract! kb fh)))))

(tu/deftest-kb a-depth-cut-group-records-a-refused-rule
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        s (tu/tmp-pred "relS")
        a (tu/tmp-ind "TmpA")
        b (tu/tmp-ind "TmpB")
        x (tu/tmp-ind "TmpX")
        rows {p [[a 1] [b 2]]
              q [[1 x]]}
        goal [(list p '?x '?n) (list q '?n '?y)]
        calls (atom [])
        plain (->PlainStub #{p q} rows)
        cut? (fn [f]
               (try (f) nil
                    (catch clojure.lang.ExceptionInfo e
                      (when (= :depth-cut (:status (ex-data e)))
                        (:type (ex-data e))))))]
    (v/assert kb (list 'implies (list s '?x) (list p '?x 2))
              'CxUniverse {:strength :monotonic})
    (v/assert kb (list s a) 'CxUniverse {:strength :monotonic})
    (tu/with-shipped shipped-dfs
      (v/add-prover kb plain)
      (testing "the ordered join reports the depth cut"
        (is (true? (:truncated? (v/prove-within kb goal 'CxUniverse {:max-depth 0}))))
        (is (= :budget-exhausted
               (cut? #(v/prove kb goal 'CxUniverse {:max-depth 0 :refuse-depth-cut? true})))))
      (v/remove-prover kb plain)
      (v/add-prover kb (->JoinStub #{p q} rows calls))
      (testing "a claimed group reports the same depth cut"
        (is (true? (:truncated? (v/prove-within kb goal 'CxUniverse {:max-depth 0}))))
        (is (seq @calls))
        (is (= :budget-exhausted
               (cut? #(v/prove kb goal 'CxUniverse {:max-depth 0 :refuse-depth-cut? true}))))))))

(tu/deftest-kb a-backing-contexts-group-answers-the-joint-read
  (let [p (tu/tmp-pred "relP")
        q (tu/tmp-pred "relQ")
        cx (tu/tmp-ctx "SourceOnly")
        {:keys [a b c x y z rows]} (sample p q)
        calls (atom [])
        goal [(list p '?x '?n) (list q '?n '?y)]
        expected #{{'?x a '?n 1 '?y x} {'?x b '?n 2 '?y y} {'?x c '?n 3 '?y z}}]
    (v/add-prover kb (->ContextJoinStub #{p q} rows #{cx} calls))
    (testing "a concrete source context answers through the claim"
      (is (= expected (set (v/query kb goal cx))))
      (is (= 1 (count @calls))))
    (testing "the joint read answers through the claim in the source context"
      (reset! calls [])
      (let [answers (v/query kb goal 'CxInference)]
        (is (= expected (set (map #(select-keys % ['?x '?n '?y]) answers))))
        (is (seq @calls))))
    (testing "a context that does not see the source context gets no answer"
      (reset! calls [])
      (is (empty? (v/query kb goal 'CxUniverse)))
      (is (empty? @calls)))))
