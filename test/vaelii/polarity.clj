;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.polarity
  "An extra assertion for direct closed reads in test namespaces, including
  calls inside helper functions. Installed only by the test profile. No engine var is rebound."
  (:require [clojure.string :as str]
            [clojure.test :as t]
            [vaelii.core :as v]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.sentex :as sx]))

(def ^:dynamic *test-opposite-polarity?*
  "Bound during tests. Bind false around a measurement of the original read."
  false)

(defn opposite-polarity [verdict]
  (case verdict
    :true :false
    :false :true
    :unknown :unknown
    :contradiction :contradiction))

(defn- supported? [goal context opts]
  ;; A join or outer ist cannot be flipped as one literal in the supplied context.
  (and context (not (nm/query-context? context))
       (not (sx/some-symbol? sx/variable? context))
       (seq? goal) (seq goal)
       (not= sx/ist-functor (first goal))
       (sx/closed? {:sentence goal})
       (not (:max-ms opts))))

(defn- support [answer]
  (if (boolean? answer) answer (boolean (seq answer))))

(defn- check! [op read-fn [kb goal ctx opts] answer]
  (when *test-opposite-polarity?*
    (let [query-op? (#{:query :query?} op)
          single?   (and query-op? (vector? goal) (= 1 (count goal)))
          sentence  (if single? (first goal) goal)]
      (when (supported? sentence ctx opts)
        (binding [*test-opposite-polarity?* false]
          (let [neg   (sx/negate sentence)
                depth (when query-op? (:max-depth v/*query-options*))
                opts  (if (and depth (not (:max-depth opts))) (assoc opts :max-depth depth) opts)]
            (t/testing (str op " " (pr-str goal) " in " (pr-str ctx))
              (if (= :argue op)
                (t/is (= (opposite-polarity (:verdict answer))
                         (:verdict (v/argue kb neg ctx opts))))
                ;; A lazy answer can throw. The caller, not the extra is, must see that refusal.
                (let [original (support answer)]
                  (t/is (= [original (support (read-fn kb (if single? [neg] neg) ctx opts))]
                           (let [r (v/argue kb neg ctx opts)]
                             [(support (:against r)) (support (:for r))]))))))))))))

(defn- checked [op read-fn args]
  (let [answer (apply read-fn args)]
    (check! op read-fn args answer)
    answer))

(defn argue [& args] (checked :argue v/argue args))
(defn ask [& args] (checked :ask v/ask args))
(defn ask? [& args] (checked :ask? v/ask? args))
(defn query [& args] (checked :query v/query args))
(defn query? [& args] (checked :query? v/query? args))

(def ^:private replacements
  {#'v/argue `argue #'v/ask `ask #'v/ask? `ask? #'v/query `query #'v/query? `query?})

(defn- test-caller?
  "The compiler calls :inline-arities in the caller's namespace. Only Vaelii
  tests and their two helper namespaces opt in, never the engine or this adapter."
  [_arity]
  (let [n (str (ns-name *ns*))]
    (or (contains? #{"vaelii.test-util" "vaelii.ref.gen"} n)
        (and (str/starts-with? n "vaelii.") (str/ends-with? n "-test")))))

(defonce ^:private installed? (atom false))

(defn install! []
  (when (compare-and-set! installed? false true)
    ;; Redirect compiled calls only. The adapter still reads the original Var at runtime.
    (doseq [[api wrapper] replacements]
      (alter-meta! api assoc
                   :inline-arities test-caller?
                   :inline (fn [& args] (cons wrapper args))))
    (alter-var-root #'t/test-var
                    (fn [test-var]
                      (fn [test]
                        (binding [*test-opposite-polarity?* true]
                          (test-var test)))))))
