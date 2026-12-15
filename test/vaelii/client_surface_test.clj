;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.client-surface-test
  "The client's wrapper surface against the daemon's op table — the claim
  `docs/operations.md` makes about it, checked rather than asserted in prose.

  Three things, and they are the three ways the claim could be false: an op with no
  wrapper (a remote caller reaching for `call` and a keyword), a wrapper naming no op (a
  call that 400s at run time on `:unknown-op`), and a wrapper spelling the fn differently
  from `vaelii.core` (a caller who has to remember which side of the wire they are on).

  Plus the drift check that keeps it true: the generated sections are compared against
  what `vaelii.regen-client` would write **now**, so an op added to `serve/ops` reds this
  file until somebody runs `lein regen-client` and reads the diff.  That is the same
  bargain the goldens make — the red is the notification, not the chore.

  These read var metadata and file text, or call a wrapper with its HTTP send stubbed,
  never a KB, so they are identical across the backends and owe the matrix nothing."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [vaelii.client :as vc]
            [vaelii.host.client :as client]
            [vaelii.host.serve :as serve]
            [vaelii.regen-client :as regen])
  (:import [java.net URI]
           [java.net.http HttpRequest]))

(def ^:private hand-written
  "The public vars of each client namespace that are **not** op wrappers, so the
  every-wrapper-names-an-op check below has something to except.  Each is here for a
  reason of its own rather than as an exemption:

  - the connection and the escape hatch (`client`, `call`, `health`) — `health` is a GET
    and takes no op at all;
  - the change feed (`watch` / `poll` / `unwatch` / `watchers`), which is
    `serve/feed-ops` rather than a `vaelii.core` fn: `core/watch` takes a callback and a
    callback does not cross an EDN wire (docs/feed.md);
  - `max-wait-ms`, the daemon's own cap mirrored so the client can extend its read
    timeout without requiring the engine;
  - the two deprecated spellings, which name ops that already have a wrapper."
  '{vaelii.host.client #{client call health watch poll unwatch watchers max-wait-ms
                         assert! assert-rule!}
    vaelii.client      #{client call health watch poll unwatch watchers}})

(defn- wrappers
  "The public vars of `ns-sym` that are meant to be op wrappers, by name."
  [ns-sym]
  (require ns-sym)
  (into {} (remove (fn [[nm _]] (contains? (hand-written ns-sym) nm)))
        (ns-publics ns-sym)))

(defn- conn-first-arglists
  "The arglists a wrapper for `op` must carry — `vaelii.core`'s, `kb` replaced by
  `conn` — as a set, since the order a `defn` writes them in is not the claim."
  [op]
  (set (regen/signatures op)))

(deftest every-op-has-a-wrapper-spelled-as-core-spells-the-fn
  (doseq [ns-sym '[vaelii.host.client vaelii.client]]
    (let [ws (wrappers ns-sym)]
      (doseq [op (sort (keys serve/ops))]
        (let [nm (regen/wrapper-name op)]
          (testing (str ns-sym " / " op)
            (is (contains? ws nm)
                (str op " has no wrapper named " nm " — `lein regen-client`"))
            (when-let [v (ws nm)]
              (is (= (conn-first-arglists op) (set (:arglists (meta v))))
                  (str nm " is short of an arity the daemon accepts, which is a read a"
                       " remote caller cannot make")))))))))

(deftest every-wrapper-names-an-op
  ;; The other direction, and the one that catches a rename: a wrapper whose op was
  ;; spelled away is a call that reaches the daemon and comes back `:unknown-op`.
  (let [by-name (into {} (map (juxt regen/wrapper-name identity)) (keys serve/ops))]
    (doseq [ns-sym '[vaelii.host.client vaelii.client]]
      (doseq [nm (sort (keys (wrappers ns-sym)))]
        (is (contains? by-name nm)
            (str ns-sym "/" nm " names no op — either it is an op wrapper whose op went"
                 " away, or it belongs in this test's hand-written list"))))))

(deftest no-op-resolves-under-both-spellings
  ;; The generator tries the bare `vaelii.core` name and then the `!`-marked one, since
  ;; the daemon's keywords drop the suffix (`:retract` runs `retract!`).  Were both live
  ;; vars for one op, the wrapper would silently be whichever was tried first.
  (doseq [op (sort (keys serve/ops))]
    (let [bare (ns-resolve 'vaelii.core (symbol (name op)))
          bang (ns-resolve 'vaelii.core (symbol (str (name op) "!")))]
      (is (some? (or bare bang)) (str op " resolves to no vaelii.core var"))
      (is (not (and bare bang))
          (str op " resolves to both " (name op) " and " (name op) "!")))))

(deftest the-deprecated-spellings-are-aliases-and-say-so
  #_{:clj-kondo/ignore [:deprecated-var]}
  (doseq [[o n] [[#'client/assert! #'client/assert]
                 [#'client/assert-rule! #'client/assert-rule]]]
    (let [nm (:name (meta o))]
      (testing (str nm)
        (is (:deprecated (meta o)) (str nm " is kept, so it has to say it is deprecated"))
        (is (re-find #"[Dd]eprecated" (:doc (meta o)))
            "the docstring says so too — metadata is not what a reader sees")
        (is (= (set (:arglists (meta o))) (set (:arglists (meta n))))
            "an alias that is short of an arity is not an alias")))))

(deftest the-generated-sections-are-what-the-generator-would-write
  ;; The drift check.  A red here is an op somebody added to `serve/ops`: run
  ;; `lein regen-client`, read the diff, and commit it with the change that moved it.
  (let [{:keys [path] :as target} regen/target]
    (testing path
      (is (.exists (io/file path)))
      (is (= (slurp (io/file path)) (regen/rendered target))
          (str path " is out of step with vaelii.host.serve/ops — `lein regen-client`")))))

(defn- accepts?
  "Does fn `f` have an arity taking `n` arguments?  Read off the compiled class rather
  than `:arglists`, since the arglists are metadata a `defn` can state wrongly."
  [f n]
  (or (some #(and (= "invoke" (.getName ^java.lang.reflect.Method %))
                  (= n (alength (.getParameterTypes ^java.lang.reflect.Method %))))
            (.getDeclaredMethods (class f)))
      (and (instance? clojure.lang.RestFn f)
           (>= n (.getRequiredArity ^clojure.lang.RestFn f)))))

(defn- feed-shapes
  "The argument vectors feed op `op` accepts, as its own `feed-args!` call names them."
  [op]
  (with-redefs [serve/feed-args! (fn [_ _ shapes] (throw (ex-info "shapes" {::shapes shapes})))]
    (try ((serve/feed-ops op) {} []) nil
         (catch clojure.lang.ExceptionInfo e (::shapes (ex-data e))))))

(defn- daemon-accepts?
  "Does the daemon run `op` on `args` without an arity refusal?  An engine op applies
  its `vaelii.core` fn to the KB and `args` (`args` alone for a `kbless-ops` op); a
  feed op checks `args` against its own shapes."
  [op args]
  (cond
    (serve/ops op)      (accepts? @(regen/core-var op)
                                  (cond-> (count args) (not (serve/kbless-ops op)) inc))
    (serve/feed-ops op) (contains? (set (map count (feed-shapes op))) (count args))
    :else               false))

(defn- sent
  "The `{:op :args}` body wrapper `f` POSTs when called on `args`, with the HTTP send
  stubbed, so no socket opens."
  [f args]
  (let [body (atom nil)]
    (with-redefs [client/send-edn (fn [_ _ b & _] (reset! body (edn/read-string b))
                                    [200 {:ok true :result nil}])]
      (apply f args))
    @body))

(deftest every-wrapper-sends-an-op-the-daemon-serves-at-an-arity-it-accepts
  ;; Called at every arity, rather than read off the file: what reaches the daemon is the
  ;; op keyword and the argument vector the body builds, and neither the arglists nor the
  ;; generated text say what that is.  The shim is called beside the implementation, so a
  ;; shim delegating to the wrong wrapper sends a different body.
  (let [conn  (client/client "localhost" 4200 {:token nil})
        own   (into {} (map (juxt regen/wrapper-name identity)) (keys serve/ops))
        hosts (ns-publics 'vaelii.host.client)]
    (doseq [ns-sym '[vaelii.host.client vaelii.client]
            [nm v] (sort-by key (apply dissoc (ns-publics ns-sym) '[client health]))
            params (:arglists (meta v))]
      (let [args (if (= 'call nm)
                   (cond-> [conn :contexts []] (= 4 (count params)) (conj {:timeout-ms 5}))
                   (into [conn] (map #(keyword (str "arg" %))) (range 1 (count params))))
            body (sent @v args)]
        (testing (str ns-sym "/" nm " at " (count params))
          (is (daemon-accepts? (:op body) (:args body))
              (str "sends " (pr-str body) ", which the daemon refuses"))
          (is (= (if (= 'call nm) [] (subvec args 1)) (:args body))
              "the arguments cross the wire as the caller passed them")
          (when (own nm)
            (is (= (own nm) (:op body)) "a generated wrapper sends the op it is named for"))
          (when (= 'vaelii.client ns-sym)
            (is (= (sent @(hosts nm) args) body)
                "the shim sends what the implementation sends")))))
    (testing "the shim's conn is the implementation's"
      (is (= (dissoc (client/client "localhost" 4200 {:token nil}) :http)
             (dissoc (vc/client "localhost" 4200 {:token nil}) :http)))
      (is (= (dissoc (client/client "localhost" 4200) :http)
             (dissoc (vc/client "localhost" 4200) :http))))))

(deftest the-client-requires-no-engine
  ;; A caller extracting this one file gets a client, and that is a property with one way
  ;; to lose it.
  (let [required (->> (ns-refers 'vaelii.host.client)
                      vals
                      (into #{} (map #(ns-name (:ns (meta %))))))
        aliased  (into #{} (map (comp ns-name val)) (ns-aliases 'vaelii.host.client))]
    (is (empty? (filter #{'vaelii.core 'vaelii.host.serve} (into required aliased)))
        "the client reaches the engine only over HTTP")
    (testing "and what it does require is a leaf, so the independence is transitive"
      (doseq [ns-sym '[vaelii.host.guard vaelii.impl.opts]]
        (is (every? #(re-find #"^clojure\." (str %))
                    (map (comp ns-name val) (ns-aliases ns-sym)))
            (str ns-sym " requires something beyond clojure.*"))))))

(deftest a-conn-option-the-client-does-not-read-is-refused
  ;; No socket opens; `client` builds a value.
  (doseq [bad [{:timeoutms 500} {:tokenn "x"} {:timeout-ms 500 :retries 3}]]
    (let [e (is (thrown? clojure.lang.ExceptionInfo (client/client "localhost" 4200 bad))
                (pr-str bad))]
      (is (= :unknown-option (:type (ex-data e))) (pr-str bad))
      (is (= [:digests? :timeout-ms :token] (:options (ex-data e))) (pr-str bad))))
  (testing "a non-map opts is refused too, rather than reading every key as absent"
    (let [e (is (thrown? clojure.lang.ExceptionInfo (client/client "localhost" 4200 :nope)))]
      (is (= :unknown-option (:type (ex-data e))))))
  (testing "and the two keys it does read still build a conn"
    (let [c (client/client "localhost" 4200 {:timeout-ms 500 :token "t"})]
      (is (= 500 (:timeout-ms c)))
      (is (= "t" (:token c))))))

(deftest a-token-no-http-header-can-carry-is-refused-without-quoting-it
  ;; No socket opens: `with-token` sets a header on a builder.
  (let [with-token #'client/with-token
        secret     "s3cret-token"
        builder    #(HttpRequest/newBuilder (URI/create "http://127.0.0.1:4200/op"))]
    (doseq [[label bad] [["a trailing newline"  (str secret "\n")]
                         ["an injected header"  (str secret "\r\nX-Injected: 1")]
                         ["a control character" (str secret (char 1))]
                         ["a non-latin-1 char"  (str secret "☃")]]]
      (let [e (is (thrown? clojure.lang.ExceptionInfo (with-token (builder) {:token bad}))
                  label)]
        (is (= :unknown-option (:type (ex-data e))) label)
        (is (not (re-find (re-pattern (java.util.regex.Pattern/quote secret))
                          (str (ex-message e) " " (pr-str (ex-data e)))))
            (str label " — the refusal quotes the token"))))
    (testing "a token a header can carry is set, so the guard refuses only what the JDK does"
      (is (= ["Bearer s3cret-token"]
             (-> ^java.net.http.HttpRequest$Builder (with-token (builder) {:token secret})
                 (.GET) (.build) (.headers) (.allValues "authorization") vec))))
    (testing "and a conn with no token sets no header at all"
      (is (= [] (-> ^java.net.http.HttpRequest$Builder (with-token (builder) {:token nil})
                    (.GET) (.build) (.headers) (.allValues "authorization") vec))))))

;; ---- what comes back off the wire ---------------------------------------

(deftest a-reply-that-is-not-the-daemons-is-refused-with-a-type
  ;; No socket opens: the parse is handed the string a response would have carried.
  (let [read-reply #'client/read-reply]
    (testing "a body that does not read as EDN at all"
      (let [e (is (thrown? clojure.lang.ExceptionInfo (read-reply "{:ok true" 200)))]
        (is (= :bad-reply (:type (ex-data e))))
        (is (= "{:ok true" (:body (ex-data e)))
            "and it hands the body back, which is the whole of what says who sent it")))
    (testing "and one that reads as EDN and is not a reply"
      (let [e (is (thrown? clojure.lang.ExceptionInfo (read-reply "[:ok true]" 200)))]
        (is (= :bad-reply (:type (ex-data e))))
        (is (= [:ok true] (:reply (ex-data e))))))
    (testing "the status is on the refusal, which is what tells a dead proxy from a
              daemon that answered a truncated body"
      (is (= 502 (:status (ex-data (try (read-reply "<html>502</html>" 502)
                                        (catch clojure.lang.ExceptionInfo e e))))))
      (is (= 200 (:status (ex-data (try (read-reply "<html>502</html>" 200)
                                        (catch clojure.lang.ExceptionInfo e e)))))))
    (testing "a reply the daemon actually sends parses to the map a caller reads"
      (is (= {:ok true :result 3} (read-reply (pr-str {:ok true :result 3}) 200))))))

(deftest a-daemon-refusal-with-no-type-still-leaves-the-caller-one-to-catch
  ;; `send-edn` is redefined, so no socket opens.
  (let [conn     (client/client "localhost" 4200 {:token nil})
        data-of  (fn [reply]
                   (with-redefs [client/send-edn (fn [& _] [400 reply])]
                     (try (client/call conn :contexts []) nil
                          (catch clojure.lang.ExceptionInfo e (ex-data e)))))]
    (testing "a refusal carrying no :type at all"
      (is (= :daemon-error (:type (data-of {:ok false :error "something went wrong"})))))
    (testing "and one carrying the key with nothing in it — present and useless, which a
              merged default would have left in place"
      (is (= :daemon-error (:type (data-of {:ok false :error "x" :type nil})))))
    (testing "a daemon that did send one keeps it, so the fallback is a floor and not a
              flattening"
      (is (= :naming (:type (data-of {:ok false :error "x" :type :naming})))))
    (testing "and the call is on the ex-data either way, since the reply alone does not
              say which op was refused"
      (is (= :contexts (:op (data-of {:ok false :error "x"}))))
      (is (= [] (:args (data-of {:ok false :error "x"})))))
    (testing "and so is the status, which is the coarse client-fault/server-fault split
              under the one :type vocabulary"
      (is (= 400 (:status (data-of {:ok false :error "x" :type :naming})))))
    (testing "an :ok reply is a result rather than a refusal, so the fallback bears on
              failures alone"
      (is (nil? (data-of {:ok true :result ['CxUniverse]}))
          "nothing was thrown, so there is no ex-data to read"))))
