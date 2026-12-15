;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.host.guard
  "The HTTP guards both servers hold to — `vaelii.browser.web` (the browser) and
  `vaelii.host.serve` (the daemon).  Loopback is what makes the checks here necessary
  rather than sufficient: a browser running on the same machine *is* a local client, so
  \"only this machine may reach it\" does not mean \"only this machine's owner may drive
  it\".  Two attacks follow from that, and each guard below closes one — cross-site
  request forgery (`same-origin?`, `edn-body?`) and DNS rebinding (`host-allowed?`).
  Both are stated with their refusals in docs/operations.md."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]))

(def loopback-hosts
  "The `Host` values that name this machine.  Both bracketed and bare IPv6 spellings,
  since a client picks either."
  #{"localhost" "127.0.0.1" "[::1]" "::1"
    "0:0:0:0:0:0:0:1" "[0:0:0:0:0:0:0:1]"})

(defn- strip-port
  "The host part of a `Host` header value.  An IPv6 literal is bracketed when it
  carries a port (RFC 3986), so the bracket — not the last colon — is what delimits
  it; a bare `::1` has no port to strip at all."
  [^String h]
  (cond
    (str/starts-with? h "[") (if-let [c (str/index-of h "]")] (subs h 0 (inc c)) h)
    (> (count (re-seq #":" h)) 1) h
    :else (if-let [c (str/index-of h ":")] (subs h 0 c) h)))

(defn- parse-allowlist
  "The host names a `VAELII_ALLOWED_HOSTS` value names, as the set `host-allowed?`
  compares a request's `Host` against — or **nil** when it names none.  Each entry gets
  the same `strip-port` the request side gets, so the two are compared in one shape.

  Nil rather than the empty set for a value that names nothing, because those are
  different answers: an empty allowlist admits no `Host` on any interface, and a
  whitespace-only variable is the shell saying nothing rather than an operator asking for
  a server that refuses every request."
  [raw]
  (not-empty
   (into #{} (comp (map str/trim)
                   (remove str/blank?)
                   (map str/lower-case)
                   (map strip-port))
         (str/split (str raw) #","))))

(defn allowed-hosts
  "The allowlist for a server bound to `bound-host`: `VAELII_ALLOWED_HOSTS` when it
  names any host, else loopback names for a loopback bind, else `::any`.  Left open on an
  address bind rather than guessed at, since a reverse proxy sets a `Host` the operator
  cannot always enumerate in advance (docs/operations.md)."
  [bound-host]
  (or (parse-allowlist (System/getenv "VAELII_ALLOWED_HOSTS"))
      (when (contains? loopback-hosts (str/lower-case (str bound-host)))
        loopback-hosts)
      ::any))

(defn allowlist-open?
  "Does `allowed` — as `allowed-hosts` returns it — admit every `Host`?  True only for
  a public bind with no `VAELII_ALLOWED_HOSTS`: the loopback default and any
  `VAELII_ALLOWED_HOSTS` value both resolve to a concrete set instead.  What a caller
  above this namespace uses to turn the sentinel into an operator-facing word — `serve`'s
  startup line names the posture rather than logging the keyword."
  [allowed]
  (= allowed ::any))

(defn host-allowed?
  "Does this request's `Host` name an interface `allowed` covers?  A request carrying
  **no** `Host` is allowed: HTTP/1.1 requires the header and every browser sends it, so
  its absence marks a non-browser client with no ambient browser context to ride
  (docs/operations.md).  Same carve-out `same-origin?` makes, for the same reason."
  [allowed req]
  (or (= allowed ::any)
      (if-let [h (get-in req [:headers "host"])]
        (contains? allowed (str/lower-case (strip-port (str/trim h))))
        true)))

(defn url-origin
  "The `scheme://authority` a URL names, or `::opaque` when it names none — a
  sandboxed frame sends `Origin: null`, which is a real origin claim that matches
  nothing and must not be read as \"no header\"."
  [url]
  (or (try (let [u (java.net.URI. (str url))]
             (when (and (.getScheme u) (.getAuthority u))
               (str (.getScheme u) "://" (.getAuthority u))))
           (catch Exception _ nil))
      ::opaque))

(defn request-scheme
  "The scheme the **browser** reached this site by: the first value of
  `X-Forwarded-Proto` when a proxy set one, else the connector's own `:scheme`
  (docs/operations.md).  Reading an untrusted header is safe **here**: it only
  reconstructs the host side of an origin comparison whose security rests on the
  browser's unforgeable `Origin`, so forging the proto cannot forge a matching one."
  [req]
  (or (some-> (get-in req [:headers "x-forwarded-proto"])
              (str/split #",") first str/trim str/lower-case not-empty)
      (name (:scheme req :http))))

(defn same-origin?
  "Does this request come from the browser's own copy of this site?  A browser sets
  `Origin` (falling back to `Referer`) on a form or fetch POST and a page on another
  site cannot forge it, so comparing it to the request's own `Host` rejects a
  cross-site write while leaving the browser's own pages alone.  A request carrying
  **neither** header is same-origin by default: that is a non-browser client.  It is
  `host-allowed?` that keeps this from being the whole story — on its own this check
  folds under DNS rebinding, where both headers are the attacker's."
  [req]
  (if-let [claimed (some #(get-in req [:headers %]) ["origin" "referer"])]
    (= (url-origin claimed)
       (when-let [host (get-in req [:headers "host"])]
         (str (request-scheme req) "://" host)))
    true))

(defn edn-body?
  "Is this request's body declared `application/edn`?  The requirement is a CSRF guard
  rather than a parsing one: the three content types a cross-site `fetch` may set
  without a preflight are `text/plain`, `application/x-www-form-urlencoded` and
  `multipart/form-data`, so demanding anything else forces a preflight the daemon
  cannot answer (docs/operations.md)."
  [req]
  (-> (get-in req [:headers "content-type"] "")
      str/trim
      str/lower-case
      (str/starts-with? "application/edn")))

(defn wrap-host-allowed
  "Wrap `handler` so a request whose `Host` falls outside `allowed` gets `refusal`
  instead.  Applied to the whole server rather than to its write routes: a rebound
  page reads as well as it writes, and the KB is what it came for."
  [handler allowed refusal]
  (fn [req]
    (if (host-allowed? allowed req)
      (handler req)
      (refusal req))))

;; ---- the shared bearer token --------------------------------------------

(defn api-token
  "The daemon's shared bearer token, `VAELII_API_TOKEN`, or nil when it is unset or
  blank.  **Read here rather than at either end of the wire**, for `max-body-bytes`'
  reason: the daemon that requires the token and the client that presents it are two
  readers of one variable, and two readings of \"set\" is one of them wrong.  A
  whitespace-only value is *unset*, and anything else is the token byte for byte,
  untrimmed, because trimming a secret silently changes it (docs/operations.md)."
  []
  (let [v (System/getenv "VAELII_API_TOKEN")]
    (when-not (str/blank? v) v)))

;; ---- the per-principal token table ---------------------------------------

(def ^:private grant-keys #{:principal :writes :admin?})

(defn- bad-table!
  "Throw `:bad-token-table` for the table at `source`.  `what` never quotes a token: the
  table's keys are secrets, so an entry is named by its principal or its position."
  [source what]
  (throw (ex-info (str "the token table " (pr-str (str source)) " " what
                       " — the daemon does not start on a table it cannot read whole")
                  {:type :bad-token-table :source (str source)})))

(defn check-token-table
  "`table` — a map from a bearer token to its grant `{:principal <symbol> :writes #{<context>
  …} :admin? <boolean>}` — returned as it is, or `:bad-token-table` naming `source`.  A
  table naming no token, a token that is not a non-blank string, a grant with a key
  outside the three, a `:principal` that is not a symbol, a `:writes` that is not a set
  and an `:admin?` that is not a boolean are each refused.  `:admin? true` grants every
  context, and `:writes` may then be empty (docs/operations.md, \"The token table\")."
  [table source]
  (when-not (and (map? table) (seq table))
    (bad-table! source "is not a map naming at least one token"))
  (when-not (every? #(and (string? %) (not (str/blank? %))) (keys table))
    (bad-table! source "holds a key that is not a non-blank string"))
  ;; The grants are sorted by token, each a string after the check above, so `grant i`
  ;; names one grant in any map order.  The message prints the index and never the token.
  (doseq [[i [_ grant]] (map-indexed vector (sort-by key table))
          :let [who (if (symbol? (:principal grant))
                      (str "the grant for " (:principal grant))
                      (str "grant " i))]]
    (when-not (map? grant)
      (bad-table! source (str "holds " who ", which is not a map")))
    (when-let [extra (seq (remove grant-keys (keys grant)))]
      (bad-table! source (str "holds " who " with keys outside " (pr-str (sort grant-keys))
                              ": " (pr-str (vec extra)))))
    (when-not (symbol? (:principal grant))
      (bad-table! source (str "holds " who ", whose :principal is not a symbol")))
    (when-not (set? (:writes grant #{}))
      (bad-table! source (str "holds " who ", whose :writes is not a set of contexts")))
    (when-not (boolean? (:admin? grant false))
      (bad-table! source (str "holds " who ", whose :admin? is not true or false"))))
  table)

(defn read-token-table
  "The token table in the EDN file at `path`, checked (`check-token-table`).  A file that
  does not exist, does not read as EDN, or holds no valid table is refused
  (`:bad-token-table`)."
  [path]
  (let [f (java.io.File. (str path))]
    (when-not (.isFile f)
      (bad-table! path "names no readable file"))
    (check-token-table (try (edn/read-string (slurp f))
                            (catch Exception _ (bad-table! path "does not read as EDN")))
                       path)))

(defn token-table
  "The per-principal token table `VAELII_TOKEN_TABLE` names, or nil when the variable is
  unset or blank.  Set, the file is read and checked here (`read-token-table`) and every
  failure refuses (`:bad-token-table`): a daemon given a table it cannot read does not fall
  back to the shared token."
  []
  (let [v (System/getenv "VAELII_TOKEN_TABLE")]
    (when-not (str/blank? v)
      (read-token-table (str/trim v)))))

;; ---- what a bind requires ------------------------------------------------

(defn public-bind?
  "Does `host` name an interface other than this machine's own?  Membership in
  `loopback-hosts` rather than equality with one spelling of it, so the bind that
  requires a token is exactly the bind that drops the `Host` allowlist:
  `--listen 127.0.0.1` is the default said out loud and is held to the loopback rule,
  `--listen 0.0.0.0` is not."
  [host]
  (not (contains? loopback-hosts (str/lower-case (str host)))))

(defn require-token!
  "Refuse (`:unauthorized`) a **public** bind with no token, naming the variable that
  lifts the refusal and the bind that does not need one.  Returns nil for a loopback
  bind and for a public bind that has a token.  One rule for both servers, and the
  argument for it is [defenses.md](docs/defenses.md#what-a-server-binds-decides-what-it-requires).
  `what` names the server in the message, since an operator reading one line on stderr
  has only the message to go on."
  [what host token]
  (when (and (public-bind? host) (str/blank? token))
    (throw (ex-info (str "VAELII_API_TOKEN must be set to bind " host " — naming an"
                         " address publishes the " what "'s write routes, and they"
                         " authenticate nobody without it.  Set the variable, or bind"
                         " loopback (the default, and what --listen 127.0.0.1 says out"
                         " loud), which answers only this machine")
                    {:type :unauthorized :host host :server what}))))

;; ---- the shared bearer token, on the wire --------------------------------

(defn bearer-matches?
  "Is `presented` the `expected` token?  Compared in **constant time**
  (`MessageDigest/isEqual`), since `=` on strings leaks both the token's length and the
  prefix a guess shares with it, and a refusal that returns faster for a wrong first byte
  is a token oracle a caller can walk (docs/operations.md).  No timing test asserts this,
  deliberately: a wall-clock assertion over a nanosecond difference is flaky by
  construction.  What is testable is that one named fn does the comparison, which is why
  it lives here rather than inline in the wrapper below."
  [expected presented]
  (java.security.MessageDigest/isEqual
   (.getBytes (str expected) java.nio.charset.StandardCharsets/UTF_8)
   (.getBytes (str presented) java.nio.charset.StandardCharsets/UTF_8)))

(defn presented-bearer-token
  "The token an `Authorization: Bearer …` header carries, or nil when the header is
  absent or names another scheme.  The scheme is matched case-insensitively, as RFC
  7235 defines it, and the token's own case is kept."
  [req]
  (let [auth (str (get-in req [:headers "authorization"]))]
    (when (str/starts-with? (str/lower-case auth) "bearer ")
      (subs auth 7))))

(defn wrap-bearer
  "Wrap `handler` so every request presents `token` as `Authorization: Bearer <token>`,
  answering `refusal` (a fn of the request) when it does not.  A blank token means no
  wrapper at all.  `open` is the set of request URIs answered before the check.  The
  refusal does not distinguish a wrong token from a missing header, and the wrapper sits
  outside the `Host` allowlist and the origin check (docs/operations.md)."
  [handler token open refusal]
  (if (str/blank? token)
    handler
    (fn [req]
      (if (or (contains? open (:uri req))
              (when-let [presented (presented-bearer-token req)]
                (bearer-matches? token presented)))
        (handler req)
        (refusal req)))))

(defn table-grant
  "The grant `table` holds for the token `req` presents, or nil.  Every token is compared
  (`bearer-matches?`), so the time the lookup takes does not depend on which entry matched."
  [table req]
  (when-let [presented (presented-bearer-token req)]
    (reduce (fn [hit [token grant]] (if (bearer-matches? token presented) grant hit))
            nil table)))

(defn wrap-token-table
  "Wrap `handler` so every request presents a token `table` holds, answering `refusal`
  (a fn of the request) when it does not, and handing the request on with the token's
  grant under `::grant`.  `open` is `wrap-bearer`'s, and the refusal is as uninformative
  as `wrap-bearer`'s: an unknown token and a missing header take one branch."
  [handler table open refusal]
  (fn [req]
    (if (contains? open (:uri req))
      (handler req)
      (if-let [grant (table-grant table req)]
        (handler (assoc req ::grant grant))
        (refusal req)))))

;; ---- the request-body ceiling -------------------------------------------

(defn- body-ceiling
  "`raw`, the value of `VAELII_MAX_BODY_BYTES`, as the byte cap it names: 16 MiB when it
  is unset or blank, since an exported-but-empty variable is the shell's way of saying
  nothing (docs/operations.md).  Anything else that is not a positive whole number is
  refused, naming the switch."
  [raw]
  (if-let [raw (some-> raw str/trim not-empty)]
    (let [refuse (fn [msg] (ex-info msg {:type :unknown-option :mismatch :bad-value
                                         :switch "VAELII_MAX_BODY_BYTES" :value raw}))
          n      (try (Long/parseLong raw)
                      (catch NumberFormatException _
                        (throw (refuse (str "VAELII_MAX_BODY_BYTES is not a number: "
                                            (pr-str raw) " — want a byte count")))))]
      (when-not (pos? n)
        (throw (refuse (str "VAELII_MAX_BODY_BYTES must be positive, got " n
                            " — a zero or negative ceiling refuses every request"))))
      n)
    (* 16 1024 1024)))

(def max-body-bytes
  "The cap on a request body, `VAELII_MAX_BODY_BYTES` or 16 MiB.  **One constant and one
  variable for both servers**, since an operator who lowers the limit means the machine
  rather than a route (docs/operations.md).  A value that is not a positive integer is
  **refused at load**, naming itself: a silent fallback would leave an operator who meant
  `16m` believing a cap they never set."
  (body-ceiling (System/getenv "VAELII_MAX_BODY_BYTES")))

(defn- too-large!
  "The one refusal both servers' 413s are built from, so the wire `:type` is the same
  whichever answered."
  []
  (throw (ex-info (str "request body exceeds " max-body-bytes
                       " bytes — send less, or raise VAELII_MAX_BODY_BYTES")
                  {:type :body-too-large :limit max-body-bytes})))

(defn read-capped-body-bytes
  "`req`'s body as a byte array, refusing past `max-body-bytes`.  `slurp` — and ring's
  own params middleware — read an unbounded body into the heap before anything gets to
  look at it, which is the whole of what this replaces."
  ^bytes [req]
  (if-let [^java.io.InputStream in (:body req)]
    (let [out   (java.io.ByteArrayOutputStream.)
          chunk (byte-array 8192)]
      (loop []
        (let [n (.read in chunk)]
          (when (pos? n)
            (when (> (+ (.size out) n) max-body-bytes) (too-large!))
            (.write out chunk 0 n)
            (recur))))
      (.toByteArray out))
    (byte-array 0)))

(defn read-capped-body
  "`req`'s body as a UTF-8 string, refusing past `max-body-bytes`."
  ^String [req]
  (String. (read-capped-body-bytes req) java.nio.charset.StandardCharsets/UTF_8))

(defn edn-str
  "`x` printed as an EDN body for the other end to read: `pr-str` with `*print-length*`
  and `*print-level*` released and `*print-meta*` off, so a caller's print bound elides no
  sentence (docs/operations.md)."
  ^String [x]
  (binding [*print-length* nil *print-level* nil *print-meta* false]
    (pr-str x)))

(defn wrap-body-limit
  "Wrap `handler` so a request body past `max-body-bytes` gets `refusal` (a fn of the
  request) instead — the 413.  For a server that does **not** read its own bodies: the
  browser reads its forms through ring's params middleware, which slurps the body itself
  and has no ceiling, so the cap has to be applied outside it and the buffered copy this
  leaves on `:body` is what that middleware then reads.  The daemon reads its own body and
  calls `read-capped-body` directly."
  [handler refusal]
  (fn [req]
    (let [body (try (read-capped-body-bytes req)
                    (catch clojure.lang.ExceptionInfo e
                      (if (= :body-too-large (:type (ex-data e)))
                        ::over
                        (throw e))))]
      (if (= ::over body)
        (refusal req)
        (handler (assoc req :body (java.io.ByteArrayInputStream. ^bytes body)))))))
