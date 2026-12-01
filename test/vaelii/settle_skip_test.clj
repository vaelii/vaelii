;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.settle-skip-test
  "The rows a settle asks before it skips its pass (`settle/idle-conditions`) name every arm
  the pass calls.  The suite's cross-check (`settle/*check-skip?*`) holds a row to what its
  arms do, where a test reaches them; this holds the lists to `pass-work`'s body, so an arm
  added to the pass fails here before any write reaches it (docs/nmtms.md, \"A settle that
  owes nothing\")."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [vaelii.impl.settle :as settle]))

(defn- calls
  "The vars `form`, read in `ns`, calls: each symbol heading a list that resolves to a
  function var outside `clojure.core`.  A macro is not a call, and the forms it wraps are
  read as any other."
  [ns form]
  (into #{}
        (comp (filter seq?)
              (keep #(when (symbol? (first %)) (ns-resolve ns (first %))))
              (filter var?)
              (remove #(:macro (meta %)))
              (remove #(= 'clojure.core (ns-name (:ns (meta %))))))
        (tree-seq coll? seq form)))

(defn- definition
  "The top-level `defn` or `defn-` form that defines `v`, read from its namespace's
  classpath resource.  `clojure.repl/source-fn` reads from the var's `:line`, and cloverage
  rewrites that to a `:require` entry's line when it instruments the namespace in sequence,
  so the coverage job would read the wrong form."
  [v]
  (let [{:keys [file name ns]} (meta v)]
    (binding [*ns* ns *read-eval* false]
      (with-open [r (java.io.PushbackReader. (io/reader (io/resource file)))]
        (loop []
          (let [f (read {:eof ::eof :read-cond :allow} r)]
            (cond
              (= ::eof f) (throw (ex-info (str file " defines no " name)
                                          {:file file :name name}))
              (and (seq? f) (= name (second f))) f
              :else (recur))))))))

(deftest every-pass-call-names-a-row
  (let [ns    (the-ns 'vaelii.impl.settle)
        body  (definition #'settle/pass-work)
        made  (calls ns body)
        named (into @#'settle/pass-reads (mapcat :arms) @#'settle/idle-conditions)]
    (testing "a call of `pass-work` no row names: add it to the rows it reads, or to `pass-reads`"
      (is (= #{} (into #{} (remove named) made))))
    (testing "a row or `pass-reads` names a var `pass-work` no longer calls"
      (is (= #{} (into #{} (remove made) named))))))

(deftest rows-asked-cheapest-first
  (let [order (zipmap @#'settle/cost-order (range))
        costs (map (comp order :cost) @#'settle/idle-conditions)]
    (is (every? some? costs))
    (is (= costs (sort costs)))
    (is (apply distinct? (map :id @#'settle/idle-conditions)))))
