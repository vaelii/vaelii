;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.web-test
  "Exercises the web handlers as pure request -> response (no live server)."
  (:require [cheshire.core :as json]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [taoensso.trove :as trove]
            [vaelii.browser.access :as acc]
            [vaelii.browser.catalog :as cat]
            [vaelii.browser.jobs :as jobs]
            [vaelii.browser.removed :as removed]
            [vaelii.browser.sandbox :as sandbox]
            [vaelii.browser.svg :as svg]
            [vaelii.browser.web :as web]
            [vaelii.core :as v]
            [vaelii.host.guard :as guard]
            [vaelii.host.serve :as serve]
            [vaelii.impl.config :as config]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]
            [vaelii.world :as world]))

(def ^:dynamic *app* nil)

(use-fixtures :once
  (fn [f]
    (let [kb (tu/empty-kb)]
      ;; The world is loaded under the shipped cost RANKING whatever the run installed:
      ;; incremental forward chaining over a growing prover extent is complete only because the
      ;; ranking re-drives the join, so an unranked load leaves two `responsibleFor` conclusions
      ;; to be derived mid-test, which the neutrality fixture reports as a leak
      ;; (`order_independence_test/a-rule-over-a-growing-prover-extent-is-order-independent`).
      ;; It forces the load and not the test because `/chain` runs on a job thread a `binding`
      ;; does not reach.
      (-> kb tu/load-starter! world/load-into)
      (binding [tu/*kb* kb, *app* (web/app kb)] (f))
      (tu/clear-kb! kb))))

(defn- drained
  "An `:each` fixture that leaves no job running against the shared `:once` KB.  A chaining
  run is a job that holds this process's one writer, and `/chain`'s only bounded promise is
  the fast path plus whatever the test itself waits — so a run that outlasts that wait under
  load stays running into the next test, where `write-blocked?` reads it as the writer and
  refuses every write with \"Nothing was written\", one leaked job cascading down the rest of
  the namespace.  `jobs/reset-registry!` cancels each running job and waits for it to stop
  before the registry is cleared and the next test reuses the KB — the writer released, not
  merely forgotten, since two writers on one store are the thing the single-writer contract
  forbids.

  Inner to `neutral` below, so this `finally` runs first: the run must be settled before
  `assert-neutral!`'s retraction touches the KB, or the drain and the neutrality sweep are
  themselves two writers."
  [f]
  (try (f)
       (finally (jobs/reset-registry!))))

(use-fixtures :each (tu/neutral) drained)

(defn- GET [uri & [qs headers]]
  (*app* (cond-> {:request-method :get :uri uri}
           qs      (assoc :query-string qs)
           headers (assoc :headers headers))))

(def ^:private htmx {"hx-request" "true"})

(deftest the-render-env-holds-the-type-set-by-reference-and-reads-it-only-when-a-page-asks
  ;; `render-env` is built for every route.  The type set colours a term and counts the types,
  ;; so a page that does neither — the jobs screen, a fragment continuation — must not
  ;; pay for it, and a page that does must not copy it: on an imported ontology the copy
  ;; was ~125k `conj`s per request, and over `--attach` a 125k-symbol transfer per page.
  (let [env (web/render-env tu/*kb* {})]
    (is (not (realized? (:types env))) "nothing is read until a page asks")
    (is (identical? (v/types tu/*kb*) @(:types env)) "and what is read is the taxonomy's own set"))
  (with-redefs [acc/types (fn [& _] (throw (ex-info "the type set was read" {})))]
    (is (= 200 (:status (GET "/jobs"))) "a page that colours no term never reads it")))

(deftest the-header-names-the-running-version
  (let [[_ declared] (re-find #"defproject com\.vaelii/vaelii \"([^\"]+)\"" (slurp "project.clj"))
        label        #(re-find #"<span class=\"version\"[^>]*>[^<]*</span>" (:body (GET "/")))]
    (is (str/includes? (label) (str ">" declared "<")) "the version project.clj declares")
    (with-redefs [web/build {:version "1.2.3" :revision "abc123"}]
      (is (= "<span class=\"version\" title=\"revision abc123\">1.2.3</span>" (label))))
    (with-redefs [web/build {:version "1.2.3" :revision nil}]
      (is (= "<span class=\"version\">1.2.3</span>" (label)) "no revision renders no tooltip"))
    (with-redefs [web/build nil]
      (is (nil? (label)) "no descriptor on the classpath renders no label"))))

(deftest the-header-groups-the-kb-link-and-colour-dots-outside-the-menubar
  (let [body (:body (GET "/"))]
    (is (re-find #"(?s)<div class=\"header-end\">.*class=\"kb-active\".*id=\"palette-dot\"" body))
    (is (not (re-find #"(?s)<nav class=\"menubar\">((?!</nav>).)*kb-active" body)))))

(deftest a-page-source-breaks-lines-at-block-elements-only
  (doseq [[html broken]
          [["<ul><li><a>x</a> <b>y</b></li><li>z</li></ul>"
            "<ul>\n<li><a>x</a> <b>y</b></li>\n<li>z</li>\n</ul>"]
           ["<div><span>a</span><span>b</span></div>" "<div><span>a</span><span>b</span></div>"]
           ["<pre><code>a\n  b</code></pre><div>c</div>" "<pre><code>a\n  b</code></pre>\n<div>c</div>"]
           ["<p>x</p><path d=\"M0\"></path>" "<p>x</p>\n<path d=\"M0\"></path>"]]]
    (is (= broken (str/replace html @#'web/line-break-at "\n"))))
  (let [body (:body (GET "/"))]
    (is (re-find #"(?m)^<main id=\"main\"" body))
    (is (not (re-find #"</li><li|</div><div" body)))
    (is (not (str/includes? (:body (GET "/" nil htmx)) "\n<main")) "a fragment takes no newline")))

(deftest default-page-shows-upper-ontology
  (let [r (GET "/")]
    (is (= 200 (:status r)))
    (testing "the type tree, contexts, predicates, and disjointness render"
      (is (re-find #"thing" (:body r)))
      (is (re-find #"animal" (:body r)))
      (is (re-find #"CxUniverse" (:body r)))
      (is (re-find #"Core predicates" (:body r)))
      (is (or (re-find #"⊥" (:body r))
              (re-find #"disjoint from" (:body r)))
          "disjointness renders — as pairs (⊥) when ≤ front-cap, as type summaries above it"))
    (testing "the header carries a menubar to the top-level tools"
      (is (re-find #"class=\"menubar\"" (:body r)))
      (is (re-find #">Ontology<" (:body r)))
      (is (re-find #">Query<" (:body r)))
      (is (re-find #"href=\"/stats\"" (:body r))))))

;; ---- the front page is bounded ------------------------------------------
;;
;; It is the first page anyone opens against a KB whose size they did not choose, and the
;; catalog will load an ontology with hundreds of thousands of genl edges. The trees open a
;; level at a time and every list is paged, and each is a claim a test holds, since a page
;; that renders everything looks identical on the shipped schema.

(defn- section
  "One `<h2>` section of a page, so an assertion about the type tree is not satisfied by
  a term that happens to appear in the disjointness list below it.  The opening tag is
  matched without its attributes: a framed region titles itself with an
  `<h2 class=\"panel-title\">`, and a slice that stopped only at a bare `<h2>` would run
  to the end of the document."
  [body heading]
  (let [i (str/index-of body heading)
        j (when i (str/index-of body "<h2" (+ i (count heading))))]
    (when i (subs body i (or j (count body))))))

(deftest the-type-tree-opens-one-level-at-a-time
  (let [body (section (:body (GET "/")) "Types <span")]
    (testing "the stated root is on the page, its caret open and the term a plain link"
      ;; a `<summary>` swallowed the click on the term inside it, so the caret is a
      ;; checkbox and the term beside it is an ordinary link to the term's page
      (is (re-find #"<input checked=\"checked\"[^>]*class=\"tree-tog\"" body))
      (is (re-find #"<a[^>]*href=\"/term\?q=thing\"" body)))
    (testing "a node with subtypes is a disclosure that fetches its own children"
      ;; `acausal` is a direct subtype of `thing`, so it is on the first level, and it has
      ;; `time` under it, so it is a node with children rather than a leaf.  It
      ;; also sorts early: the first level is paged at 50, and a node late in the
      ;; alphabet falls off that page whenever the vocabulary grows a direct subtype —
      ;; which `VAELII_ASSERTIVE_ARG_TYPES=1` does by minting one per declared type
      (is (re-find #"<input[^>]*hx-get=\"/tree/rows\?rel=genl&amp;node=acausal&amp;" body)))
    (testing "and it selects nothing out of what it fetches"
      ;; `hx-select="#main"` is on the body and inherited; against a fragment of bare
      ;; rows it selects nothing, so an open would swap in nothing.  This is invisible
      ;; to a handler test — the swap is the client's — so the attribute is the assertion
      (is (re-find #"<input[^>]*hx-select=\"unset\"[^>]*hx-get=\"/tree/rows|<input[^>]*hx-get=\"/tree/rows[^>]*hx-select=\"unset\"" body)))
    (testing "and what is below it is not in the page until it is opened"
      ;; `animal` is under `tangible` and `bird` under that — the eager tree
      ;; rendered the whole hierarchy, this one renders one level and a placeholder
      (is (not (re-find #"href=\"/term\?q=bird\"" body)))
      (is (re-find #"tree-kids" body) "the placeholder a fetch will replace"))))

(deftest a-region-folds-by-its-caret
  ;; the disclosure caret beside a region's title is the control that hides the region's
  ;; contents, so the caret has to reach the region it folds
  (let [body (:body (GET "/"))]
    (is (re-find #"<section class=\"panel\" data-panel=\"1\"" body)
        "the region carries the key its folded state is stored under")
    (is (re-find #"<button aria-expanded=\"true\" class=\"panel-fold\"[^>]*></button>" body)
        "and the caret in its title is that control")))

(deftest tree-rows-answers-one-node-and-checks-its-relation
  (testing "a node's children come back as bare rows"
    (let [r (GET "/tree/rows" "rel=genl&node=vertebrate")]
      (is (= 200 (:status r)))
      (is (re-find #"href=\"/term\?q=bird\"" (:body r)) "a direct subtype is there")
      (is (not (re-find #"<html" (:body r))) "a fragment, not a document")))
  (testing "the fetch reaches only that node — a grandchild is behind its own request"
    (let [b (:body (GET "/tree/rows" "rel=genl&node=vertebrate"))]
      ;; `penguin` is under `bird`, which is under `vertebrate`
      (is (not (re-find #"href=\"/term\?q=penguin\"" b)))
      (is (re-find #"hx-get=\"/tree/rows\?rel=genl&amp;node=bird" b)
          "the child carries the request that would reach it")))
  (testing "the context lattice reads through the same route"
    (is (= 200 (:status (GET "/tree/rows" "rel=genlCx&node=CxUniverse")))))
  (testing "a relation that is not one of the two is refused, not looked up"
    ;; `rel` reaches the index as a functor, so it is checked rather than trusted
    (let [r (GET "/tree/rows" "rel=parentOf&node=Tom")]
      (is (= 200 (:status r)))
      (is (str/blank? (str/trim (:body r)))))))

(deftest a-capped-list-says-so-and-continues
  (let [body (:body (GET "/"))]
    (testing "the core-predicate list ends in a sentinel naming what is left"
      (is (re-find #"show \d+ more" body))
      (is (re-find #"/front/rows\?section=predicates&amp;offset=50" body)))
    (testing "the types heading reports the edge count it did not draw"
      (is (re-find #"\d+ genl edges" body))))
  (testing "the continuation returns the next page and nothing else"
    (let [r (GET "/front/rows" "section=predicates&offset=50")]
      (is (= 200 (:status r)))
      (is (not (re-find #"<html" (:body r))))
      ;; rows carry a `title` (the full comment) now, so the tag is `<li …>` not `<li>`
      (is (re-find #"<li[ >]" (:body r)))))
  (testing "an unknown section is empty rather than an error"
    (is (str/blank? (str/trim (:body (GET "/front/rows" "section=nonsense&offset=0")))))))

(deftest the-front-page-survives-a-type-disjoint-from-itself
  ;; `wff` refuses `(disjoint A A)`, so this KB's own assert path cannot store one. An import
  ;; can: it stores re-canonicalized records without those checks, and an imported ontology
  ;; says a type is disjoint from itself to say it has no instances. The browser reads what is
  ;; stored, so the front page has to render both sides and not 500.
  ;; Injected at the access facade, the var the browser calls and an import would have filled.
  (let [real acc/sentexes-with-functor
        self {:id -1 :sentence '(disjoint nothing nothing) :context 'CxUniverse
              :strength :monotonic}]
    (with-redefs [acc/sentexes-with-functor
                  (fn [target pred & args]
                    (cond-> (apply real target pred args)
                      (= 'disjoint pred) (conj self)))]
      (let [r (GET "/")]
        (is (= 200 (:status r)))
        ;; When pairs ≤ front-cap the front page renders `X ⊥ Y` rows.  When pairs
        ;; exceed it (as they do after the upper-ontology overhaul), it renders type
        ;; summaries and the individual pairs live on the continuation.
        (is (or (re-find #">nothing</a> ⊥ <a[^>]*>nothing</a>" (:body r))
                (re-find #"separated pairs" (:body r)))
            "the front page renders — either as pairs or as summary"))
      (testing "and so does the continuation that pages the same list"
        ;; Every page is walked rather than one fixed offset read: the list is in name
        ;; order, so which page the pair lands on moves whenever a pair that sorts before
        ;; `nothing` is stated or retired, and a fixed offset tested the KB's pair count
        ;; rather than the rendering.
        (let [pages (loop [offset 0, acc []]
                      (let [r   (GET "/front/rows" (str "section=disjoint&offset=" offset))
                            acc (conj acc r)
                            nxt (some->> (:body r)
                                         (re-find #"section=disjoint&(?:amp;)?offset=(\d+)")
                                         second parse-long)]
                        ;; an offset that does not advance ends the walk
                        (if (and nxt (> nxt offset))
                          (recur (long nxt) acc)
                          acc)))]
          (is (every? #(= 200 (:status %)) pages))
          (is (some #(re-find #">nothing</a> ⊥ <a[^>]*>nothing</a>" (:body %)) pages)
              "the self-disjoint pair renders on a page of the continuation"))))))

(deftest a-term-page-survives-a-compound-in-the-taxonomy
  ;; The second half of the same story: a type node need not be a symbol. An imported
  ;; ontology names a collection with a function term (a NAT), a `PersistentList`, which
  ;; `compare` throws on. So every list the browser sorts is sorted by name, the one ordering
  ;; that exists for every term a KB can hold. Injected at the taxonomy reads `describe` makes
  ;; (docs/web.md), in all four places that sort what they answer: the two direct edge reads,
  ;; the separation enumeration, and the spec closure `:disjoint` walks.
  (let [nat        '(QuantityFn 5 Meter)
        real-types v/types
        real-specs v/specs
        real-sep   tax/separating-partners
        real-dgls  tax/direct-genls]
    (with-redefs [v/types (fn [kb & args] (conj (set (apply real-types kb args)) nat))
                  v/specs (fn [kb t & args]
                            (cond-> (apply real-specs kb t args)
                              (= 'cat t) (conj nat)))
                  tax/separating-partners (fn [tx a ctx & more]
                                            (cond-> (apply real-sep tx a ctx more)
                                              (= 'dog a) (conj nat)))
                  tax/direct-genls (fn [tx t ctx]
                                     (cond-> (real-dgls tx t ctx) (= 'dog t) (conj nat)))]
      (let [r (GET "/term" "q=dog")]                        ; dog ⊥ cat, so cat's specs are read
        (is (= 200 (:status r)) "rendered rather than thrown on")
        (is (re-find #"Sentexes by index" (:body r))))
      (testing "and in every one of describe's readings, each of which sorts it"
        (let [d (v/describe tu/*kb* 'dog '?ctx)]
          (is (contains? (set (:terms (:genls-direct d))) nat))
          (is (contains? (set (:terms (:disjoint-maximal d))) nat))
          (is (contains? (set (:terms (:disjoint d))) nat)))))))

(tu/deftest-kb the-disjointness-list-holds-the-pairs-a-separating-declaration-separates
  ;; a `separating` declaration stores no `(disjoint …)` sentence for its parts, and separates
  ;; them as a disjoint_metatype separates its members — by being consulted — so the list
  ;; computes its pairs as it computes a metatype's
  (tu/with-terms [parts_whole parts_left parts_right]
    (v/assert kb (list 'separating parts_whole parts_left parts_right) 'CxUniverse
              {:chain? false})
    (let [pairs (set (#'web/disjoint-pairs kb))]
      (is (contains? pairs (#'web/disjoint-pair parts_left parts_right)))
      (is (not-any? #(some #{parts_whole} %) pairs) "the whole is separated from nothing"))))

(tu/deftest-kb a-term-past-the-probed-argument-positions-is-in-a-remainder-group
  ;; the page probes argument positions 1 to 12; a fact naming the term only at 13 has no
  ;; argument group, so the remainder groups hold it
  (tu/with-terms [spansMany Filler Deep]
    (let [s (concat [spansMany] (repeat 12 Filler) [Deep])
          h (v/assert kb s 'CxUniverse {:chain? false})
          groups (:groups (#'web/term-index-groups kb Deep))]
      (is (some #(= h (:id %)) (mapcat :sentexes groups))
          (str "the fact is in no group: " (pr-str (map :label groups)))))))

(tu/deftest-kb the-front-page-does-not-grow-with-the-taxonomy
  ;; the acceptance criterion, asserted rather than measured: adding a wide band of
  ;; types must not add rows to the page.  It is the whole point — an eager tree renders
  ;; every one of them.
  (tu/with-terms [wide_root]
    (let [before (count (:body (GET "/")))]
      (v/assert kb (list 'genl wide_root 'thing) 'CxUniverse {:chain? false})
      (doseq [i (range 120)]
        (v/assert kb (list 'genl (symbol (str (name wide_root) "_kid" i)) wide_root)
                  'CxUniverse {:chain? false}))
      (let [after (count (:body (GET "/")))]
        (is (< (- after before) 2000)
            (str "120 new types added " (- after before) " bytes to the page")))
      (testing "and the new node's children are one fetch away, capped, with a sentinel"
        (let [b (:body (GET "/tree/rows" (str "rel=genl&node=" (name wide_root))))]
          (is (= 50 (count (re-seq #"<li>" (str/replace b #"<li class" "<li-c class")))))
          (is (re-find #"show \d+ more" b)))))))

(deftest stats-page-reports-kb-wide-counts
  (let [r (GET "/stats")]
    (is (= 200 (:status r)))
    (testing "headline stat cards and the contexts-by-size table render"
      (is (re-find #"Statistics" (:body r)))
      (is (re-find #"Contexts" (:body r)))
      (is (re-find #"Types" (:body r)))
      (is (re-find #"Sentexes" (:body r)))
      (is (re-find #"Contexts by size" (:body r))))
    (testing "a context that actually holds facts shows up with a count"
      (is (re-find #"CxNaturalWorld" (:body r)))
      (is (re-find #"stat-n" (:body r))))))

(deftest a-term-page-opens-the-assert-form-on-each-missing-part-of-its-block
  (let [body (:body (GET "/term" "q=parentOf"))]
    (is (re-find #"<h3>Definition</h3>" body) "the block's section is headed Definition")
    (is (not (re-find #"Definitional block" body)))
    (is (re-find #"<dt>arg constraints</dt>" body))
    (is (re-find #"tag-missing\">missing</span> <a class=\"action\" href=\"/assert\?text=%28\+parentOf%29\">add</a>"
                 body)
        "parentOf carries no relation property, and the link seeds the form with one")))

(defn- block-line
  "The `<dd>` the Definition block of the term page `body` draws beside the label `dt`,
  or nil when the block draws no such line."
  [body dt]
  (let [block (second (re-find #"(?s)<div class=\"def-block\">(.*?)</dl>" body))]
    (second (re-find (re-pattern (str "(?s)<dt>" dt "</dt><dd>(.*?)</dd>")) block))))

(defn- linked-terms
  "The terms a block line links to, by their page links, in order."
  [line]
  (mapv #(symbol (java.net.URLDecoder/decode ^String (second %) "UTF-8"))
        (re-seq #"href=\"/term\?q=([^\"]+)\"" line)))

(deftest a-predicates-arity-line-stands-in-for-its-arity-class
  (let [body (:body (GET "/term" "q=parentOf"))]
    (is (= "2" (block-line body "arity")))
    (is (nil? (block-line body "arity class")) "the arity class has no line of its own")
    (is (not (some #{'binary_predicate} (linked-terms (or (block-line body "kind") ""))))
        "nor is it a kind")))

(tu/deftest-kb a-types-kind-line-lists-no-arity-class
  (tu/with-terms [kindT]
    (doseq [s [(list 'unary_predicate kindT) (list 'genl kindT 'thing) (list 'type kindT)]]
      (v/assert kb s 'CxUniverse))
    (let [body (:body (GET "/term" (str "q=" (name kindT))))]
      (is (= '[type] (linked-terms (block-line body "kind"))))
      (is (nil? (block-line body "arity class"))))))

(tu/deftest-kb a-predicates-arity-line-reads-the-length-that-binds-it
  (tu/with-terms [relP relQ relR relS relT relU]
    (doseq [s [(list 'ternary_predicate relP)
               (list 'binary_predicate relQ) (list 'genl relR relQ)
               (list 'unbounded_arity_predicate relS)
               (list 'arityMin relS 2)
               (list 'unbounded_arity_predicate relT)
               (list 'arityMin relT 1)
               (list 'unbounded_arity_predicate relU)]]
      (v/assert kb s 'CxUniverse))
    (let [line #(block-line (:body (GET "/term" (str "q=" (name %)))) "arity")]
      (is (= "3" (line relP)))
      (is (= "2" (line relR)) "a length a super-predicate binds")
      (is (= "≥2" (line relS)))
      (is (= "any" (line relT)) "a floor of one is no floor")
      (is (= "any" (line relU)) "an unbounded predicate no floor binds"))))

(tu/deftest-kb a-types-examples-are-one-comma-separated-line
  (tu/with-terms [kindT]
    (doseq [s [(list 'unary_predicate kindT) (list 'genl kindT 'thing)
               (list 'positiveExampleComment kindT "one made up")
               (list 'positiveExampleComment kindT "another made up")
               (list 'negativeExampleComment kindT "none made up")]]
      (v/assert kb s 'CxUniverse))
    (let [body (:body (GET "/term" (str "q=" (name kindT))))]
      (is (= "<q>another made up</q>, <q>one made up</q>" (block-line body "positive examples")))
      (is (= "<q>none made up</q>" (block-line body "negative examples"))))))

(tu/deftest-kb a-terms-see-also-line-lists-the-terms-it-is-linked-to
  (tu/with-terms [relP relQ relR relS kindT]
    (doseq [s (concat (for [r [relP relQ relR relS]] (list 'binary_predicate r))
                      [(list 'unary_predicate kindT)
                       (list 'seeAlso relP relS) (list 'termsRelated relP relR relQ)
                       (list 'termsRelated relS relP)])]
      (v/assert kb s 'CxUniverse))
    (let [line (block-line (:body (GET "/term" (str "q=" (name relP)))) "see also")]
      (is (= (vec (sort-by str [relQ relR relS])) (linked-terms line)))
      (is (not (re-find #"badge-link" line)) "the line draws no sentence"))))

(tu/deftest-kb a-unary-relation-property-is-drawn-as-the-property
  (tu/with-terms [relP kindT]
    (doseq [s [(list 'unary_predicate kindT) (list 'binary_predicate relP)
               (list 'arg relP 1 kindT) (list 'arg relP 2 kindT)
               (list 'irreflexive relP) (list 'functionalInArg relP 2)]]
      (v/assert kb s 'CxUniverse))
    (let [line (block-line (:body (GET "/term" (str "q=" (name relP)))) "relation properties")
          h    #(v/handle-of kb % 'CxUniverse)]
      (is (= 'irreflexive (first (linked-terms line))) "the unary property, as a term")
      (is (not (re-find (re-pattern (str "/sentex/" (h (list 'irreflexive relP)) "\"")) line))
          "and not as its sentence")
      (is (re-find (re-pattern (str "/sentex/" (h (list 'functionalInArg relP 2)) "\"")) line)
          "a sentence with more arguments is drawn whole"))))

(tu/deftest-kb an-unbounded-arity-predicates-arity-line-offers-no-arity
  (tu/with-terms [relP]
    (v/assert kb (list 'unbounded_arity_predicate relP) 'CxUniverse)
    (let [body (:body (GET "/term" (str "q=" (name relP))))]
      (is (re-find #"<h3>Definition</h3>" body))
      (is (= "any" (block-line body "arity")) "never missing")
      (is (not (str/includes? body (str "text=%28arity+" (name relP))))
          "and no link seeding an arity, which would be ill-formed"))))

(tu/deftest-kb an-unlisted-definitional-predicate-is-the-last-line-of-the-definition
  (tu/with-terms [relP kindT defRel]
    (doseq [s [(list 'unary_predicate kindT) (list 'binary_predicate relP)
               (list 'arg relP 1 kindT) (list 'arg relP 2 kindT)
               (list 'comment relP "a relation") (list 'transitive relP)
               (list 'irreflexive relP) (list 'seeAlso relP 'genl)
               (list 'binary_predicate defRel) (list 'definitional_predicate defRel)
               (list 'arg defRel 1 'predicate) (list 'arg defRel 2 'thing)
               (list defRel relP kindT)]]
      (v/assert kb s 'CxUniverse))
    (let [body  (:body (GET "/term" (str "q=" (name relP))))
          block (second (re-find #"(?s)<div class=\"def-block\">(.*?)</dl>" body))
          lines (re-seq #"(?s)<dt>([^<]*)</dt><dd>(.*?)</dd>" block)
          h     (v/handle-of kb (list defRel relP kindT) 'CxUniverse)
          shows (fn [[_ _ dd]] (re-find (re-pattern (str "/sentex/" h "\"")) dd))]
      (is (some shows lines) "a definitional predicate no predicateDisplayOrder fact names is shown")
      (is (shows (last lines)) "on the block's last line, after every listed one")
      (is (= '[transitive irreflexive]
             (filterv '#{transitive irreflexive}
                      (linked-terms (block-line body "relation properties"))))
          "and inside a line, an unlisted predicate follows the listed ones"))))

(defn- arg-table
  "The argument constraint table the Definition block of the term page `body` draws, as
  `[[header …] [cell …]]`, the cells as the terms each links; nil where it draws none."
  [body]
  (when-let [line (block-line body "arg constraints")]
    [(mapv second (re-seq #"<th>([^<]*)</th>" line))
     (mapv #(linked-terms (second %)) (re-seq #"(?s)<td>(.*?)</td>" line))]))

(tu/deftest-kb a-predicates-argument-types-are-one-table-with-a-column-per-position
  (tu/with-terms [relP kindT kindU]
    (doseq [s [(list 'unary_predicate kindT) (list 'unary_predicate kindU)
               (list 'binary_predicate relP)
               (list 'arg relP 1 kindT) (list 'arg relP 1 kindU) (list 'arg relP 2 kindT)
               (list 'quotedArg relP 2 'closed_expression)
               (list 'interArgEqual relP 2 7 1 kindT)]]
      (v/assert kb s 'CxUniverse))
    (let [body  (:body (GET "/term" (str "q=" (name relP))))
          block (second (re-find #"(?s)<div class=\"def-block\">(.*?)</dl>" body))
          other (block-line body "arg declarations")
          [heads cells] (arg-table body)]
      (is (= ["arg constraints"]
             (filter #(re-find #"constraints" %) (map second (re-seq #"<dt>([^<]*)</dt>" block))))
          "one line for every position")
      (is (= ["arg1" "arg2" "quoted arg2"] heads))
      (is (= [(vec (sort-by str [kindT kindU])) [kindT] '[closed_expression]] cells))
      (is (not (re-find #"badge-link" (block-line body "arg constraints"))) "types, not sentences")
      (is (re-find (re-pattern (str "/sentex/" (v/handle-of kb (list 'interArgEqual relP 2 7 1 kindT)
                                                            'CxUniverse) "\""))
                   (str other))
          "a declaration the table does not hold keeps its sentence"))))

(tu/deftest-kb a-five-place-predicates-table-has-a-cell-for-every-position
  (tu/with-terms [relP kindT]
    (doseq [s [(list 'unary_predicate kindT) (list 'genl kindT 'thing)
               (list 'quinary_predicate relP) (list 'arg relP 1 'relation)
               (list 'arg relP 2 'positive_integer) (list 'arg relP 4 'positive_integer)
               (list 'genlArg relP 5 kindT)]]
      (v/assert kb s 'CxUniverse))
    (let [body (:body (GET "/term" (str "q=" (name relP))))
          line (block-line body "arg constraints")]
      (is (= [["arg1" "arg2" "arg3" "arg4" "arg5"]
              ['[relation] '[positive_integer] [] '[positive_integer] [kindT]]]
             (arg-table body))
          "an unconstrained position is an empty cell")
      (is (re-find #"⊆ <a" line) "a genlArg type is marked as the genl it must specialize")
      (is (nil? (block-line body "arg declarations"))
          "every declaration is in the table, so the line is not drawn"))))

(tu/deftest-kb an-unbounded-arity-predicates-tail-column-says-where-it-starts
  (tu/with-terms [relP kindT kindU]
    (doseq [s [(list 'unary_predicate kindT) (list 'unary_predicate kindU)
               (list 'unbounded_arity_predicate relP)
               (list 'arg relP 1 kindT) (list 'argAndRest relP 2 kindU)]]
      (v/assert kb s 'CxUniverse))
    (is (= [["arg1" "arg2…"] [[kindT] [kindU]]]
           (arg-table (:body (GET "/term" (str "q=" (name relP)))))))))

(tu/deftest-kb a-predicate-with-no-argument-constraint-draws-no-table
  (tu/with-terms [relP]
    (v/assert kb (list 'unary_predicate relP) 'CxUniverse)
    (v/assert kb (list 'arity relP 1) 'CxUniverse)
    (is (nil? (arg-table (:body (GET "/term" (str "q=" (name relP)))))))))

(tu/deftest-kb a-types-siblings-line-shows-twelve-and-opens-the-rest-in-place
  (let [kids (vec (repeatedly 15 #(tu/tmp-type "sib")))
        root (tu/tmp-type "sibroot")]
    (doseq [s (cons (list 'genl root 'thing) (map #(list 'genl % root) kids))]
      (v/assert kb s 'CxUniverse))
    (let [line          (block-line (:body (GET "/term" (str "q=" (name (first kids))))) "siblings")
          [shown folded] (str/split line #"<details" 2)
          siblings      (vec (sort-by pr-str (rest kids)))]
      (is (= (subvec siblings 0 12) (linked-terms shown)) "the first twelve, in order")
      (is (re-find #"<summary>\+ 2 more</summary>" (str folded)))
      (is (= (subvec siblings 12) (linked-terms (str folded)))
          "and the other two on the page, behind the control"))))

(deftest ^:slow the-stats-page-tallies-the-definitional-blocks-as-a-read-job
  (is (re-find #"action=\"/stats/blocks\"" (:body (GET "/stats"))))
  (is (nil? (jobs/latest :blocks)) "a page load runs no tally")
  (*app* {:request-method :post :uri "/stats/blocks" :scheme :http :params {} :headers {}})
  (let [j    (jobs/wait (:id (jobs/latest :blocks)))
        body (:body (GET "/stats"))]
    (is (= :done (:status j)))
    (is (re-find #"Definitional blocks" body))
    (is (re-find #"<td>negative example</td><td class=\"num\">[1-9]" body))))

(deftest the-front-page-opens-with-what-the-kb-is
  ;; A reader landing on an unfamiliar corpus asks how big it is before they ask anything
  ;; about its contents, so the answer belongs here and not only on /stats.  Four O(1) reads.
  (let [body (:body (GET "/"))]
    (doseq [label ["Sentexes" "Types" "Contexts" "Terms"]]
      (is (re-find (re-pattern (str "stat-l\">" label "<")) body) label))
    (is (re-find #"class=\"stat-n\">\d" body) "with a number over each")))

;; ---- what a page shows when the list is too long to be a list -----------
;;
;; Fifty of 13,196 contexts alphabetically, or fifty of 27,196 separated pairs, is an
;; arbitrary sample of a long answer. Where a cheap ranking exists the page shows the top of
;; it; otherwise the list is capped and continues on scroll. These drive the large-KB
;; branches, which the shipped schema is too small to reach.

(defn- segment
  "The slice of `body` starting at `marker`, clipped to the body — a section, without a
  substring that runs off the end when the page ends fewer than `n` characters past `marker`."
  [body marker n]
  (when-let [i (str/index-of body marker)]
    (subs body i (min (count body) (+ i n)))))

(tu/deftest-kb the-contexts-section-ranks-by-size-when-it-cannot-draw-a-lattice
  ;; 28,998 genlCx edges is past `lattice-cap`, so there is no lattice to draw and the
  ;; question changes from "how do these nest" to "where is the knowledge".  Alphabetically
  ;; first-fifty answered neither.
  (tu/with-terms [heldBy CxBiggest]
    ;; a context is a node of the genlCx lattice, so an edge is what puts one in
    ;; `contexts` at all — a context nothing names holds sentexes but is not a node
    (v/assert kb (list 'genlCx CxBiggest 'CxUniverse) 'CxUniverse
              {:chain? false})
    ;; Sized off the largest context already loaded rather than off a constant: the
    ;; claim is that this context leads the ranking, and a fixed 400 makes that a bet
    ;; on the shipped ontology staying smaller than it — which CxUniverse, carrying an
    ;; argument declaration for every position of every predicate, does not.
    (let [n (+ 50 (apply max 0 (map #(v/count-in-context kb %) (v/contexts kb))))]
      (v/assert-many kb (for [i (range n)] (list heldBy (symbol (str "TmpBig" i))))
                     CxBiggest {:chain? false})
      ;; `web/commas` renders a count in the DEFAULT locale, and a thousands separator
      ;; is a comma, a period or a non-breaking space depending on which one that is.
      ;; The expectation is built with the same `format` call rather than by forcing
      ;; `Locale/US`, which would be a JVM-global write for the length of a render.
      (let [cap  (ns-resolve 'vaelii.browser.web 'lattice-cap)
            shown (format "%,d" (long n))
            body (with-redefs-fn {cap 0}               ; no lattice to draw, at any size
                   #(:body (GET "/")))
            seg  (segment body "holding the most" 4000)
            ns'  (mapv #(Long/parseLong (str/replace (second %) #"\D" ""))
                       (re-seq #" — (\d[\d,.\u00a0\u202f ]*) sentexes" seg))]
        (is (some? seg) "the fallback says what it is showing instead")
        (is (re-find (re-pattern (str ">" CxBiggest "</a><span class=\"muted\"> — "
                                      (java.util.regex.Pattern/quote shown)
                                      " sentexes"))
                     seg)
            "the biggest context, named with what it holds")
        (is (seq ns') "and it is a list of counts, not of names alone")
        (is (= ns' (vec (reverse (sort ns')))) (str "largest first: " ns'))
        (is (= n (first ns')) "the ranking is the point, not the cap")
        (is (re-find #"contexts hold something" seg) "and how many there are in all")))))

(tu/deftest-kb disjointness-too-wide-to-list-is-summarised-by-what-separates-most
  (tu/with-terms [hub_type]
    (v/assert kb (list 'genl hub_type 'thing) 'CxUniverse {:chain? false})
    (v/assert-many kb (for [i (range 60)]
                        (list 'disjoint hub_type (symbol (str (name hub_type) "_other" i))))
                   'CxUniverse {:chain? false})
    (let [body (:body (GET "/"))
          seg  (segment body "Disjointness" 3000)]
      (is (some? seg) "past the cap the section is a summary, not a page of pairs")
      (is (re-find #"separated pairs, declared and metatype-induced, over \d+ types" seg))
      (is (re-find (re-pattern (str ">" hub_type "</a><span class=\"muted\"> — disjoint from 60 types"))
                   seg)
          "the most-separated type, named with its count and linking to its own page")
      (is (not (re-find #" ⊥ " seg)) "and no pair list — sorting 27,196 of them cost 4.5s"))))

(tu/deftest-kb the-ledgers-are-capped-and-continue-on-scroll
  ;; A ledger row is not a name — it is one or two whole sentences with every subterm
  ;; linked — so fifty of them was 60 KB and the bulk of the stats page.  The count is on
  ;; the card above; the list is for seeing what one looks like.
  (tu/with-terms [wobbles CxDilemma]
    ;; two represented dilemmas: a default and its negation at the same strength, which
    ;; `settle` leaves both believed and reports as a pair rather than arbitrating
    (doseq [i (range 2) :let [x (symbol (str "TmpWob" i))]]
      (v/assert kb (list wobbles x) CxDilemma)
      (v/assert kb (list 'not (list wobbles x)) CxDilemma))
    (is (<= 2 (count (v/contradictions kb))) "the KB holds more dilemmas than the cap below")
    (let [cap  (ns-resolve 'vaelii.browser.web 'ledger-cap)
          body (with-redefs-fn {cap 1} #(:body (GET "/stats" "nogoods=1")))
          seg  (segment body "<h3>Contradictions" 2000)]
      (is (= 1 (count (re-seq #"⇄" seg))) "one row, not the whole disagreement")
      (is (re-find #"/stats/rows\?section=contradictions&amp;offset=1" seg)
          "and a sentinel htmx fires on scroll")
      (testing "the continuation is bare rows from the offset, re-read at the same order"
        (let [r (with-redefs-fn {cap 1} #(GET "/stats/rows" "section=contradictions&offset=1"))]
          (is (= 200 (:status r)))
          (is (not (re-find #"<html" (:body r))))
          (is (re-find #"⇄" (:body r))))))))

(tu/deftest-kb a-stats-page-load-reads-no-belief
  ;; A `(contradicts …)` is stored where the settle placed it, so the card counts them in
  ;; one index read.  Reading each one at its context is a belief read per placement,
  ;; so tens of thousands of them hold a page load for minutes, and every reload starts
  ;; another.  So the lists wait for the reader to ask.
  (tu/with-terms [wobbles CxDilemma]
    (v/assert kb (list wobbles 'TmpWobNg) CxDilemma)
    (v/assert kb (list 'not (list wobbles 'TmpWobNg)) CxDilemma)
    (let [placed (v/count-with-functor kb 'contradicts)
          read!  (fn [& _] (throw (ex-info "a page load read the clashes" {})))]
      (is (pos? placed) "the dilemma is placed")
      (testing "the card is the stored count, and the lists are an offer"
        (let [r (with-redefs [acc/contradictions read! acc/conflicts read!] (GET "/stats"))]
          (is (= 200 (:status r)))
          (is (re-find (re-pattern (str "stat-n\">" placed "<[^>]*><span class=\"stat-l\">Placed nogoods"))
                       (:body r)))
          (is (re-find #"href=\"/stats\?nogoods=1\"" (:body r)))
          (is (not (re-find #"<h3>Contradictions" (:body r))))))
      (testing "asking reads them and replaces the offer"
        (let [body (:body (GET "/stats" "nogoods=1"))]
          (is (re-find #"<h3>Contradictions" body))
          (is (re-find #"⇄" body))
          (is (not (re-find #"href=\"/stats\?nogoods=1\"" body))))))))

(tu/deftest-kb the-contexts-table-is-capped-and-continues-on-scroll
  (tu/with-terms [heldBy]
    ;; the cap cut to 3, and 4 contexts holding something past it.  Each needs a genlCx
    ;; edge to be a node of the lattice `contexts` enumerates
    (doseq [i (range 4)
            :let [c (symbol (str "CxTmpTable" i))]]
      (v/assert kb (list 'genlCx c 'CxUniverse) 'CxUniverse {:chain? false})
      (v/assert kb (list heldBy (symbol (str "TmpRow" i))) c {:chain? false}))
    (let [cap  {(ns-resolve 'vaelii.browser.web 'stats-table-cap) 3}
          body (with-redefs-fn cap #(:body (GET "/stats")))
          tbl  (subs body (str/index-of body "Contexts by size"))
          rows (count (re-seq #"<tr><td>" tbl))]
      (is (= 3 rows) "the table is one screen, not every context in the KB")
      (testing "and ends in a sentinel htmx fires on scroll, shaped as a table row"
        (is (re-find #"<tr class=\"more\"[^>]*hx-trigger=\"revealed" tbl))
        (is (re-find #"/stats/rows\?section=contexts&amp;offset=3" tbl))
        (is (re-find #"<td class=\"more-td\" colspan=\"2\"" tbl)
            "a tbody may hold nothing but rows, so the sentinel is one"))
      (testing "the continuation is bare rows, in the same order, from the offset"
        (let [r (with-redefs-fn cap #(GET "/stats/rows" "section=contexts&offset=3"))]
          (is (= 200 (:status r)))
          (is (not (re-find #"<html" (:body r))))
          (is (re-find #"<tr><td>" (:body r)))))
      (testing "an unknown section is empty rather than an error"
        (is (str/blank? (str/trim (:body (GET "/stats/rows" "section=nonsense&offset=0")))))))))

;; ---- the query plan ------------------------------------------------------
;;
;; `query-plan` had no screen at all: the join order `plan/order` picks and the reason
;; one prover displaces another were reachable only from a REPL.  For the reader
;; deciding whether this is a reasoner rather than a lookup table, that is the evidence.

(deftest a-single-goal-shows-every-prover-and-which-one-runs
  (let [r (GET "/levels" "q=%28flies%20%3Fx%29&ctx=CxBiology")]
    (is (= 200 (:status r)))
    (is (re-find #"How it would be answered" (:body r)))
    (testing "the provers bearing on the goal, with their estimates"
      (is (re-find #"FactProver" (:body r)))
      (is (re-find #"est. bindings" (:body r)))
      (is (re-find #"completeness" (:body r))))
    (testing "and the rule the engine actually follows, stated rather than implied"
      (is (re-find #"complete for the goal" (:body r))))))

(deftest a-complete-prover-shadows-the-rest-and-the-page-says-so
  ;; `genlCx` is answered from the closure, which is complete for it — so every other
  ;; applicable prover is shadowed, and "applicable" stops meaning "consulted".  No rule
  ;; concludes `genlCx`, so no shadowing channel bears on the goal.
  (let [body (:body (GET "/levels" "q=%28genlCx%20CxBiology%20CxUniverse%29&ctx=CxBiology"))]
    (is (re-find #"TransitivityProver" body))
    (is (re-find #"shadowed by" body))
    (is (re-find #"the sole complete method" body))))

(deftest a-complete-prover-a-rule-bears-on-runs-in-the-union-and-the-page-names-the-guard
  ;; The starter's `intersection` defining rules conclude `genl` backward, which opens
  ;; the `:rules` shadowing channel: the closure is complete for `(genl dog thing)` and
  ;; still runs beside `FactProver`, and the row says which channel keeps it from
  ;; running alone.
  (let [body (:body (GET "/levels" "q=%28genl%20dog%20thing%29"))]
    (is (re-find #"TransitivityProver" body))
    (is (re-find #"guarded by rules" body))
    (is (not (re-find #"shadowed by" body)))))

(deftest a-conjunction-shows-its-join-order-and-what-decided-it
  (let [r (GET "/levels" "q=%5B%28bird%20%3Fx%29%20%28flies%20%3Fx%29%5D&ctx=CxBiology")]
    (is (= 200 (:status r)))
    (is (re-find #"Conjunctive goal" (:body r)))
    (testing "the literals in the order they will run, with the fan-out each was picked on"
      (is (re-find #"est. matches" (:body r)))
      (is (re-find #"bound before" (:body r))))
    (testing "sideways information passing is visible — a later literal is bound already"
      (is (re-find #"\?x" (:body r))))
    (testing "the levels are not rendered for a conjunction, and the page says why"
      (is (re-find #"answer about a single literal" (:body r))))))

(deftest the-stats-violations-carry-the-run-that-dropped-them
  ;; the ledger accumulates across runs, so which run dropped a conclusion is part of
  ;; the entry — the world KB has a rule with no placement context, and loading it drops
  ;; one, so the section is on the page from the first test in the namespace onwards.
  ;; Asserted rather than guarded by a `when`: a guard made the claim disappear in
  ;; exactly the case worth knowing about — a ledger that stopped recording — and made
  ;; the namespace's assertion count depend on it.
  (let [body (:body (GET "/stats"))]
    (is (re-find #"Violations" body) "the ledger the world KB's dropped firing goes in")
    (is (re-find #"· run \d+" body) "each dropped conclusion names its run")))

(deftest a-violation-about-no-sentence-renders-without-a-nil-link
  ;; Three of the ledger's kinds are about a pair or a budget and not a dropped sentence, so
  ;; they carry a `:detail` and no `:sentence` or `:context`: the cross-context `:disjoint`
  ;; report and the sweep notices. The row printed the text "nil" beside a live link to
  ;; `/term?q=nil` when it rendered both fields unconditionally. The sweep notice is the one
  ;; written here: a `genlCx` edge joining two functional collisions under a budget of one.
  (let [kb tu/*kb*]
    (tu/with-terms [parentOf CxL CxR CxS Kid1 Kid2 MumA MumB MumC MumD]
      (v/assert kb (list 'functional parentOf) 'CxUniverse)
      (v/assert kb (list 'genlCx CxL 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxR 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxS CxL) 'CxUniverse)
      (doseq [[k a b] [[Kid1 MumA MumB] [Kid2 MumC MumD]]]
        (v/assert kb (list parentOf k a) CxL {:strength :monotonic})
        (v/assert kb (list parentOf k b) CxR {:strength :monotonic}))
      (binding [tax/*exposure-instance-budget* 1]
        (v/assert kb (list 'genlCx CxS CxR) 'CxUniverse))
      (is (some #(and (#{:context-edge-exposure-truncated} (:violation %))
                      (nil? (:sentence %)))
                (v/violations kb))
          "a sentence-less sweep notice is on the ledger")
      (let [body (:body (GET "/stats"))]
        (is (not (re-find #"q=nil" body)) "and the page links no term called nil")
        (is (not (re-find #"(?m)^\s*nil\s+@" body)) "nor prints one")))))

(deftest a-standing-clash-links-its-two-terms-and-not-the-pair-it-came-in
  ;; `:held` is a vector of `[type context]` pairs. Handed to `term-link` whole it took
  ;; the fallback arm, which links whatever it is given — so every reported clash offered
  ;; `/term?q=[dog CxA]`, a term no KB holds. Same failure as the `q=nil` row one
  ;; screen up, and the same cause: a renderer destructuring an entry shape it assumed.
  (let [kb tu/*kb*]
    (tu/with-terms [CxA CxB CxW left_t right_t Pip]
      (v/assert kb (list 'disjoint left_t right_t) 'CxUniverse)
      (v/assert kb (list 'genl left_t 'thing) 'CxUniverse)
      (v/assert kb (list 'genl right_t 'thing) 'CxUniverse)
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxW CxA) 'CxUniverse)
      (v/assert kb (list 'genlCx CxW CxB) 'CxUniverse)
      (v/assert kb (list left_t Pip) CxA)
      (v/assert kb (list right_t Pip) CxB)
      (is (seq (v/exposed-clashes kb)) "the standing question finds the pair")
      (let [body (:body (GET "/stats" "clashes=1"))]
        (is (not (re-find #"q=%5B|q=\[" body))
            "no link to a bracketed [type context] pair")
        (is (re-find (re-pattern (str "q=" (name left_t))) body)
            "the type itself is linked")
        (is (re-find (re-pattern (str "q=" (name CxA))) body)
            "and so is the context it was written in")))))

(deftest the-standing-disjointness-question-is-asked-not-assumed
  (testing "it is behind a control, because it is computed rather than filed"
    (let [body (:body (GET "/stats"))]
      (is (re-find #"Standing disjointness clashes" body))
      (is (re-find #"href=\"/stats\?clashes=1\"" body) "an offer, not an answer")
      (is (not (re-find #"Computed just now" body)))))
  (testing "asking runs the pass and says that is what happened"
    (let [r (GET "/stats" "clashes=1")]
      (is (= 200 (:status r)))
      (is (re-find #"Computed just now|holds" (:body r)))
      (is (not (re-find #"href=\"/stats\?clashes=1\"" (:body r)))
          "the offer is replaced by its answer"))))

(deftest find-does-regex-over-term-names
  (testing "a substring pattern lists the matching terms"
    (let [r (GET "/find" "q=parent")]
      (is (= 200 (:status r)))
      (is (re-find #"Find terms" (:body r)))
      (is (re-find #"parentOf" (:body r)))
      (is (re-find #"grandparentOf" (:body r)))))          ; both contain "parent"
  (testing "^ anchors — proof it is a real regex, not a literal substring"
    ;; a literal search for the string "^grandparent" would match nothing; finding
    ;; grandparentOf proves the ^ was applied as an anchor
    (is (re-find #"grandparentOf" (:body (GET "/find" "q=%5Egrandparent")))))
  (testing "an invalid regex is reported, not thrown"
    (is (re-find #"Not a valid regular expression" (:body (GET "/find" "q=%28")))))
  (testing "a pattern that matches nothing says so"
    (is (re-find #"No terms match" (:body (GET "/find" "q=zzzznope"))))))

(deftest find-is-case-insensitive-for-a-literal-query
  ;; #76: term-hits fixed :case-sensitive? true, so a lowercase query matched no
  ;; camelCase term even though find-terms defaults to case-insensitive.  A literal
  ;; query now matches a term of any case; a regex query still honours case in its
  ;; pattern unless it carries (?i).
  (testing "a lowercase query finds a camelCase term"
    (let [r (GET "/find" "q=parentof")]                    ; the terms are parentOf / grandparentOf
      (is (= 200 (:status r)))
      (is (re-find #"parentOf" (:body r)))
      (is (= "/term?q=parentOf" (get-in r [:headers "HX-Push-Url"])))))
  (testing "an uppercase query finds it too"
    (is (= "/term?q=parentOf"
           (get-in (GET "/find" "q=PARENTOF") [:headers "HX-Push-Url"]))))
  (testing "a regex query stays case-sensitive unless it carries (?i)"
    (is (not (re-find #"parentOf" (:body (GET "/find" "q=PARENT.F"))))
        "an uppercase regex does not match the lowercase spelling")
    (is (re-find #"parentOf"
                 (:body (GET "/find" (str "q=" (java.net.URLEncoder/encode "(?i)parent.f" "UTF-8")))))
        "(?i) restores insensitivity for a regex")))

(deftest a-pattern-that-blows-the-matcher-stack-reads-as-unusable
  ;; A catastrophic pattern can raise StackOverflowError out of the regex engine —
  ;; past Exception — and this handler stack has no exception middleware, so an
  ;; uncaught one is a bare 500 on a route the browser hits per keystroke.  The
  ;; matcher's failure, whatever its class, is `term-hits`' ordinary ::bad answer.
  (with-redefs [acc/find-terms (fn [& _] (throw (StackOverflowError.)))]
    (is (= :vaelii.browser.web/bad (#'web/term-hits tu/*kb* "a{2}" 10))
        "the sentinel, not a throw")
    (let [r (GET "/find" "q=a%7B2%7D")]
      (is (= 400 (:status r)) "the page for a value the route cannot read")
      (is (re-find #"Not a valid regular expression" (:body r))))))

(deftest a-search-that-fails-for-another-reason-says-so
  ;; a store fault or an unreachable daemon, on a literal and on a regex query
  (with-redefs [acc/find-terms (fn [& _] (throw (IllegalStateException. "store closed")))]
    (doseq [^String q ["Muff" "Muff.*"]]
      (is (= {:vaelii.browser.web/failed "store closed"} (#'web/term-hits tu/*kb* q 10)) q)
      (let [r (GET "/find" (str "q=" (java.net.URLEncoder/encode q "UTF-8")))]
        (is (= 200 (:status r)) q)
        (is (re-find #"Search failed: store closed" (:body r)) q)
        (is (not (re-find #"Not a valid regular expression" (:body r))) q)))))

(deftest find-jumps-straight-to-a-single-or-exact-term
  (testing "a single substring match still jumps without a whole-name match"
    (is (= "/term?q=grandparentOf"
           (get-in (GET "/find" "q=grandpar") [:headers "HX-Push-Url"]))))
  (testing "an exact term name jumps to its page — even though it is a substring of another"
    (let [r (GET "/find" "q=parentOf")]                    ; also a substring of grandparentOf
      (is (re-find #"Sentexes by index" (:body r)))        ; the term page, not the results list
      (is (not (re-find #"Find terms" (:body r))))
      (is (= "/term?q=parentOf" (get-in r [:headers "HX-Push-Url"])))))  ; url reflects the jump
  (testing "a broad pattern with several matches stays a list"
    (let [r (GET "/find" "q=parent")]
      (is (re-find #"Find terms" (:body r)))
      (is (nil? (get-in r [:headers "HX-Push-Url"])))
      (is (re-find #"grandparentOf" (:body r))))))

(tu/deftest-kb find-exact-names-are-independent-of-the-results-page
  (v/assert kb '(foo Foo) 'CxUniverse {:chain? false})
  (binding [*app* (web/app kb)]
    (doseq [q ["foo" "Foo" "FOO"]]
      (let [r (GET "/find" (str "q=" q))]
        (is (nil? (get-in r [:headers "HX-Push-Url"])))
        (is (re-find #"Find terms" (:body r)))
        (is (re-find #"/term\?q=foo" (:body r)))
        (is (re-find #"/term\?q=Foo" (:body r))))))
  (doseq [i (range 205)]
    (v/assert kb (list 'has_value (symbol (str "A" i "Needle"))) 'CxUniverse
              {:chain? false}))
  (v/assert kb '(has_value Needle) 'CxUniverse {:chain? false})
  (binding [*app* (web/app kb)]
    (let [r (GET "/find" "q=needle")]
      (is (= "/term?q=Needle" (get-in r [:headers "HX-Push-Url"])))
      (is (re-find #"Sentexes by index" (:body r)))))
  (v/assert kb '(needle Needle) 'CxUniverse {:chain? false})
  (binding [*app* (web/app kb)]
    (let [r (GET "/find" "q=needle")]
      (is (nil? (get-in r [:headers "HX-Push-Url"])))
      (is (re-find #"More than 200 matching terms" (:body r))))))

(deftest a-failed-exact-name-read-reports-the-search-failure
  (let [find-terms acc/find-terms]
    (with-redefs [acc/find-terms (fn [kb q opts]
                                   (if (= :regex (:match opts))
                                     (throw (IllegalStateException. "exact read failed"))
                                     (find-terms kb q opts)))]
      (let [r (GET "/find" "q=parentof")]
        (is (= 200 (:status r)))
        (is (nil? (get-in r [:headers "HX-Push-Url"])))
        (is (re-find #"Search failed: exact read failed" (:body r)))))))

(deftest term-page-lists-sentexes-and-taxonomy
  (let [r (GET "/term" "q=dog")]
    (is (= 200 (:status r)))
    (testing "the taxonomy is the picture, and the sentexes are the rows under it"
      (is (re-find #"<svg" (:body r)))                  ; dog is a type: it has a graph
      (is (re-find #"genl" (:body r)))                  ; (genl dog mammal)
      (is (re-find #"Muffet" (:body r)))))                ; (dog Muffet)
  (testing "an individual's sentexes are found by term"
    (is (re-find #"parentOf" (:body (GET "/term" "q=Bob"))))))

(deftest term-page-groups-sentexes-by-index
  (testing "a predicate's facts are grouped under its predicate extent, arguments under [:argument-root]"
    (let [r (GET "/term" "q=dog")]
      (is (= 200 (:status r)))
      (is (re-find #"Sentexes by index" (:body r)))
      (is (re-find #"Predicate extent" (:body r)))        ; (dog Muffet) is a predicate-extent fact
      (is (re-find #"\[:predicate-extent dog\]" (:body r)))
      (is (re-find #"stored" (:body r)))                  ; the O(1) stored count is shown
      (is (re-find #"Muffet" (:body r)))))                  ; still reachable, now under a group
  (testing "an individual is grouped by the argument position it fills"
    (let [r (GET "/term" "q=Bob")]
      (is (re-find #"Argument position" (:body r)))
      (is (re-find #"\[:argument-slot" (:body r)))
      (is (re-find #"parentOf" (:body r))))))

(defn- group-labels
  "The index-group headings of a term page, in the order the page renders them."
  [body]
  (mapv second (re-seq #"<button [^>]*class=\"panel-fold\"[^>]*></button>([^<]+?) <code>" body)))

(deftest a-term-page-reads-from-what-the-term-is-to-what-uses-it
  ;; The order is fixed and it is the claim: a reader arrives at `dog` for the sentences
  ;; that *declare* it, and `(dog Muffet)` — every instance ever asserted, millions of
  ;; them at `genl` on a large store — is the other direction.  Argument positions lead,
  ;; ascending; then what a rule concludes about the term; then what a rule requires of
  ;; it; then the deeper nestings; then the extents, however small they happen to be here.
  (let [labels (group-labels (:body (GET "/term" "q=dog")))]
    ;; `dog` is also mentioned inside a quoted example, (positiveExample folk_species
    ;; (Quote (folk_species dog))), which the page lists among the deeper nestings
    (is (= ["Argument position 1" "Argument position 2" "Nested elsewhere" "Predicate extent"]
           labels))
    (is (= (count labels) (count (distinct labels))) "one heading per group"))
  (testing "a rule's two halves are two groups, the conclusion first"
    ;; `birthYearOf` is concluded about by one rule and read by others — what a rule
    ;; *says* about a term outranks what it needs of it.  `(termsRelated birthDate
    ;; birthYearOf)` puts `birthYearOf` at argument position 2
    (is (= ["Argument position 1" "Argument position 2" "Rule conclusion" "Rule condition"
            "Nested elsewhere" "Predicate extent"]
           (group-labels (:body (GET "/term" "q=birthYearOf"))))))
  (testing "a term only ever read by a rule gets the condition group and not the other"
    (let [labels (group-labels (:body (GET "/term" "q=weightOf")))]
      (is (some #{"Rule condition"} labels))
      (is (not-any? #{"Rule conclusion"} labels))))
  (testing "a context lists what is in it last, under the same rule"
    (let [labels (group-labels (:body (GET "/term" "q=CxNaturalWorld")))]
      (is (seq labels))
      (is (= "Context extent" (last labels)))))
  (testing "and the editor opens on the group the page renders first"
    ;; `term-main-handles` is the head of the most direct group, which is now the
    ;; arg-1 declarations rather than the extent
    (let [hs (#'web/term-main-handles (web/render-env tu/*kb* {}) 'dog)]
      (is (seq hs))
      (is (= '(comment dog) (take 2 (:sentence (v/sentex tu/*kb* (first hs)))))))))

(deftest a-terms-own-comment-is-its-blocks-comment-line-and-the-first-row-of-its-group
  ;; `(comment dog "…")` is what the term says it is, so it sorts first in its group: part
  ;; of the sort key, never a row lifted out of the sequence, because paging re-slices
  ;; this sequence at an offset (docs/web.md).
  (let [body      (:body (GET "/term" "q=dog"))
        block     (second (re-find #"(?s)<div class=\"def-block\">(.*?)</dl>" body))
        grp       (second (re-find #"(?s)aria-label=\"Argument position 1\" class=\"sx-list\">(.*?)</ul>" body))
        first-row (second (re-find #"(?s)<li[^>]*>(.*?)</li>" grp))]
    (is (re-find #"<dt>comment</dt><dd><span class=\"sx t-str\">" block)
        "the comment is the block's comment line")
    (is (re-find #">comment</a>" first-row)
        "and it leads the group it lands in"))
  (testing "the key is total, so the order is one a continuation reproduces"
    (let [rows (fn [off] (re-seq #"data-h=\"(\d+)\""
                                 (:body (GET "/term/rows" (str "q=dog&g=0&offset=" off)))))
          a (rows 0)
          b (rows 0)]
      (is (= a b) "the same request twice is the same rows in the same order"))))

(deftest a-comment-marks-up-an-underscored-name-as-a-term
  (is (#'web/term-shaped? "Baby_Penguin"))
  (is (#'web/term-shaped? "CxStory_Time"))
  (is (#'web/term-shaped? "South-Pole"))
  (is (not (#'web/term-shaped? "Penguin")) "no interior capital, no underscore and no hyphen"))

;; ---- the concept graph at the top of a term page ------------------------
;;
;; It renders **live** — no route, no click, no state — so the claims to hold are that it
;; is correct (every arrow ends on a drawn node), bounded (the *read* is bounded, not only
;; the render), explicit about omissions (it says what it left out), and never the reason
;; a page fails.

(defn- svg-of
  "The concept graph's `<svg>` on a page, or nil.  Everything below reads the markup
  rather than the scene, because the markup is what a reader gets."
  [body]
  (re-find #"(?s)<svg[^>]*class=\"kb-graph\".*?</svg>" body))

(defn- drawn-terms
  "The terms the picture actually drew, from the node titles (which carry the whole term,
  not the cut label)."
  [svg]
  (set (map second (re-seq #"<title>([^<]*)</title>" (or svg "")))))

(defn- rects
  "Every node box, as `[x y w h]`."
  [svg]
  (for [[_ w h x y] (re-seq #"<rect class=\"g-box\" height=\"(\d+)\" rx=\"\d+\" width=\"(\d+)\" x=\"(-?\d+)\" y=\"(-?\d+)\"" (or svg ""))]
    (mapv #(Long/parseLong %) [x y h w])))

(defn- segments
  "Every edge, a `<line>` or a `<polyline>`, as `[x1 y1 x2 y2]` from its tail to its head."
  [svg]
  (concat
   (for [[_ x1 x2 y1 y2] (re-seq #"<line marker-end=\"[^\"]*\"(?: marker-start=\"[^\"]*\")? x1=\"(-?\d+)\" x2=\"(-?\d+)\" y1=\"(-?\d+)\" y2=\"(-?\d+)\"" (or svg ""))]
     (mapv #(Long/parseLong %) [x1 y1 x2 y2]))
   (for [[_ pts] (re-seq #"<polyline marker-end=\"[^\"]*\"(?: marker-start=\"[^\"]*\")? points=\"([^\"]*)\"" (or svg ""))
         :let [xy (mapv #(Long/parseLong %) (re-seq #"-?\d+" pts))]]
     [(xy 0) (xy 1) (xy (- (count xy) 2)) (peek xy)])))

(deftest the-taxonomy-graph-draws-where-a-term-sits
  (let [body (:body (GET "/term" "q=animal"))
        svg  (svg-of body)]
    (is (some? svg) "a term with subsumption structure gets a picture")
    (testing "the term itself is the centre and is never capped out of its own graph"
      (is (re-find #"class=\"g-node t-type g-centre\"" svg))
      (is (contains? (drawn-terms svg) "animal")))
    (testing "a supertype above it and a subtype below it are both drawn"
      ;; animal has more direct subtypes than the row cap, and past the cap the row is
      ;; read in index order, so which subtypes are drawn is not fixed: any one will do.
      (let [ts (drawn-terms svg)]
        (is (contains? ts "organism"))
        (is (some #(and (not= "animal" %) (true? (v/genl? tu/*kb* (symbol %) 'animal))) ts))))
    (testing "every node is a link to that term's page — the graph is navigation"
      (is (re-find #"<a href=\"/term\?q=organism\"><g class=\"g-node" svg))
      (let [targets (map (fn [[_ ^String encoded]]
                           (edn/read-string (java.net.URLDecoder/decode encoded "UTF-8")))
                         (re-seq #"<a href=\"/term\?q=([^\"]+)\"" svg))
            names   (map #(pr-str (if (v/reified-term? %) (v/term-expression tu/*kb* %) %)) targets)]
        (is (= (count (drawn-terms svg)) (count targets)))
        (is (= (drawn-terms svg) (set names)))))
    (testing "and it says which claim the vertical axis is"
      (is (re-find #"class=\"g-edge g-genl\"" svg))
      (is (re-find #"arrows point at the more general type" body)))
    (testing "and the rows the picture approximates are under it"
      (is (re-find #"Sentexes by index" body))
      (is (re-find #"Argument position 1" body)))))

(tu/deftest-kb the-taxonomy-picture-draws-a-genl-edge-a-cover-installs
  ;; `(separating whole a b)` states `(genl a whole)` and `(genl b whole)` as covering
  ;; does: the edges are in the closure, supported by the declaration's sentex, and no `genl`
  ;; sentence is stored for either.  A direct parent the declaration installs is a direct
  ;; parent, so the picture draws it in both directions as it draws a stated edge
  (tu/with-terms [parts_whole parts_left parts_right]
    (v/assert kb (list 'separating parts_whole parts_left parts_right) 'CxUniverse
              {:chain? false})
    (is (empty? (v/find-sentexes kb {:pattern (list 'genl parts_left parts_whole)}))
        "no genl sentence is stored for the part")
    (testing "a part's picture draws the whole above it"
      (let [svg (svg-of (:body (GET "/term" (str "q=" parts_left))))]
        (is (some? svg))
        (is (contains? (drawn-terms svg) (str parts_whole)))
        (is (re-find #"class=\"g-edge g-genl\"" svg))))
    (testing "and the whole's picture draws both parts below it"
      (let [ts (drawn-terms (svg-of (:body (GET "/term" (str "q=" parts_whole)))))]
        (is (contains? ts (str parts_left)))
        (is (contains? ts (str parts_right)))))))

(defn- frames
  "Every cover group frame, as `{:x :w :label}`, in drawing order: the frame boxes and
  their labels are drawn in one order.  A label's lines are joined with a space."
  [svg]
  (map (fn [[_ w x] [_ label]] {:x (Long/parseLong x) :w (Long/parseLong w)
                                :label (str/join " " (map second (re-seq #">([^<>]+)<" (str label "<"))))})
       (re-seq #"<rect class=\"g-frame\" height=\"\d+\" rx=\"\d+\" width=\"(\d+)\" x=\"(-?\d+)\"" (or svg ""))
       (re-seq #"<text class=\"g-frame-label\"[^>]*>(.*?)</text>" (or svg ""))))

(defn- node-xs
  "Each drawn term's box as `[left right]`, by the node's title."
  [svg]
  (into {}
        (map (fn [[_ w x t]] (let [x (Long/parseLong x)] [t [x (+ x (Long/parseLong w))]])))
        (re-seq #"<rect class=\"g-box\" height=\"\d+\" rx=\"\d+\" width=\"(\d+)\" x=\"(-?\d+)\" y=\"-?\d+\"></rect><text[^>]*>[^<]*</text><title>([^<]*)</title>"
                (or svg ""))))

(tu/deftest-kb the-taxonomy-picture-frames-a-type-s-subtypes-by-the-covers-over-it
  ;; two partitions sharing `grp_p`, a covering, and one subtype only a `genl` states
  (tu/with-terms [grp_whole grp_p grp_q grp_r grp_s grp_t grp_u]
    (v/assert kb (list 'partition grp_whole grp_p grp_q) 'CxUniverse {:chain? false})
    (v/assert kb (list 'partition grp_whole grp_p grp_r) 'CxUniverse {:chain? false})
    (v/assert kb (list 'covering grp_whole grp_s grp_t) 'CxUniverse {:chain? false})
    (v/assert kb (list 'genl grp_u grp_whole) 'CxUniverse {:chain? false})
    (let [body (:body (GET "/term" (str "q=" grp_whole)))
          svg  (svg-of body)
          fs   (vec (frames svg))
          xs   (node-xs svg)
          in?  (fn [{:keys [x w]} t] (let [[l r] (xs (str t))] (<= x l r (+ x w))))]
      (testing "three frames, each label naming its kind and what the kind claims"
        (is (= ["partition 1: covers, disjoint" "partition 2: covers, disjoint" "covering: covers"]
               (map :label fs))))
      (testing "a part two partitions name is drawn once, under the first, and the second says so"
        (is (= 1 (count (re-seq (re-pattern (str "<title>" grp_p "</title>")) svg))))
        (is (in? (fs 0) grp_p))
        (is (in? (fs 0) grp_q))
        (is (in? (fs 1) grp_r))
        (is (str/includes? body (str "partition 2 also names " grp_p " (drawn under partition 1)"))))
      (testing "the covering's parts sit in its frame"
        (is (in? (fs 2) grp_s))
        (is (in? (fs 2) grp_t)))
      (testing "a subtype no cover names is drawn in no frame"
        (is (contains? xs (str grp_u)))
        (is (not-any? #(in? % grp_u) fs))))))

(tu/deftest-kb the-taxonomy-graph-strokes-genl-and-disjoint-edges-apart
  (tu/with-terms [tone_a tone_b tone_c]
    (v/assert kb (list 'genl tone_a tone_b) 'CxUniverse {:chain? false})
    (v/assert kb (list 'disjoint tone_a tone_c) 'CxUniverse {:chain? false})
    (let [svg (svg-of (:body (GET "/term" (str "q=" tone_a))))]
      (is (re-find #"<g class=\"g-edge g-genl\"><(?:line|polyline) marker-end=\"url\(#g-arrow-sub\)\"" svg))
      (is (re-find #"<g class=\"g-edge g-rel g-rel-disjoint\"><(?:line|polyline) marker-end=\"url\(#g-arrow-disjoint\)\"" svg))
      (is (re-find #"class=\"g-edge-label\"[^>]*>disjoint<" svg) "the label stays"))))

(deftest a-term-s-disjoint-neighbours-share-a-flank
  (let [svg     (svg-of (:body (GET "/term" "q=construct")))
        xs      (node-xs svg)
        [cl cr] (xs "construct")
        left?   (fn [t] (let [[l r] (xs t)] (and l r (< r cl))))
        right?  (fn [t] (let [[l _] (xs t)] (and l (> l cr))))]
    (is (some? svg) "construct has subsumption structure, so it gets a picture")
    (testing "#298: every disjoint neighbour is on the right, whichever argument its sentence was stored in"
      (is (right? "organism"))
      (is (right? "organization"))
      (is (right? "running_software")))
    (testing "the left flank holds only the argument edges"
      (is (left? "hasSeat"))
      (is (left? "founderOf")))))

(deftest flank-items-sides-a-symmetric-neighbour-by-its-relation-not-its-stored-direction
  (let [env   (web/render-env tu/*kb* {})
        nbr   (fn ([term preds out?] {:term term :preds preds :out? out? :in? (not out?)})
                ([term preds out? in?] {:term term :preds preds :out? out? :in? in?}))
        sides (fn [ns] (into {} (map (juxt (comp :term :edge) :side))
                             (:items (#'web/flank-items env ns #{}))))]
    (testing "a disjoint neighbour is on the right whichever argument it was stored in"
      (is (= 1 (get (sides [(nbr 'TmpDisjOut ['disjoint] true)]) 'TmpDisjOut)))
      (is (= 1 (get (sides [(nbr 'TmpDisjIn ['disjoint] false)]) 'TmpDisjIn))))
    (testing "every shipped symmetric predicate sides its neighbour as disjoint does"
      (doseq [p '[orthogonal negates siblingOf]]
        (is (= 1 (get (sides [(nbr 'TmpSymIn [p] false)]) 'TmpSymIn)) (str p))))
    (testing "and reversing the storage order changes no side"
      (let [ns [(nbr 'TmpDisjOut ['disjoint] true)
                (nbr 'TmpDisjIn ['disjoint] false)
                (nbr 'TmpOut ['hasSeat] true)
                (nbr 'TmpIn ['founderOf] false)
                (nbr 'TmpBoth ['founderOf] true true)]]
        (is (= (sides ns) (sides (vec (reverse ns)))))))
    (testing "the direction rule stays for every neighbour without a symmetric predicate"
      (is (= 1 (get (sides [(nbr 'TmpOut ['hasSeat] true)]) 'TmpOut)))
      (is (= -1 (get (sides [(nbr 'TmpIn ['founderOf] false)]) 'TmpIn))))
    (testing "a neighbour reached both ways goes on the right"
      (is (= 1 (get (sides [(nbr 'TmpBoth ['founderOf] true true)]) 'TmpBoth))))
    (testing "a neighbour reached by a symmetric and a directional predicate follows the symmetric group"
      (is (= 1 (get (sides [(nbr 'TmpMixed ['disjoint 'founderOf] false)]) 'TmpMixed))))))

(tu/deftest-kb a-flank-side-follows-the-symmetry-the-kb-states
  (tu/with-terms [tiesTo Bob]
    (let [side #(get (into {} (map (juxt (comp :term :edge) :side))
                           (:items (#'web/flank-items (web/render-env kb {})
                                                      [{:term Bob :preds [tiesTo] :out? false :in? true}]
                                                      #{})))
                     Bob)]
      (is (= -1 (side)) "a predicate nothing states symmetric sides by direction")
      (v/assert kb (list 'symmetric tiesTo) 'CxUniverse)
      (is (= 1 (side)) "and goes right once the KB states it symmetric"))))

(deftest the-edge-stroke-colours-are-defined-in-both-modes
  (let [css    (slurp (io/resource web/stylesheet-resource))
        blocks (re-seq #"(?s):root(?:\[data-theme=\"light\"\]|:not\(\[data-theme\]\))?\s*\{[^}]*\}" css)
        has    (fn [token] (count (filter #(re-find (re-pattern (str token ":\\s*#[0-9a-f]{6}")) %) blocks)))]
    (testing "the dark base and the two light blocks each set both tokens"
      (is (= 3 (has "--g-sub")))
      (is (= 3 (has "--g-disjoint"))))
    (testing "and the edge rules read them"
      (is (re-find #"\.g-edge\.g-genl line, \.g-edge\.g-genlCx line \{ stroke: var\(--g-sub\)" css))
      (is (re-find #"\.g-edge\.g-rel-disjoint line \{ stroke: var\(--g-disjoint\)" css)))))

(deftest a-context-page-draws-the-relation-a-context-has
  ;; `genl` says nothing about contexts, so the picture is the only thing on the page that
  ;; shows the lattice at all
  (let [svg (svg-of (:body (GET "/term" "q=CxNaturalWorld")))]
    (is (some? svg))
    (is (re-find #"class=\"g-edge g-genlCx\"" svg)
        "drawn distinguishably: a context edge must not read as a type edge")
    (is (not (re-find #"class=\"g-edge g-genl\"" svg)))
    (is (contains? (drawn-terms svg) "CxWell"))))

(tu/deftest-kb the-radial-graph-is-for-a-term-with-relations-and-no-taxonomy
  (tu/with-terms [likesThing TmpA TmpB TmpC CxEgo]
    (v/assert kb (list likesThing TmpA TmpB) CxEgo {:chain? false})
    (v/assert kb (list likesThing TmpB TmpC) CxEgo {:chain? false})
    (let [body (:body (GET "/term" (str "q=" TmpA)))
          svg  (svg-of body)]
      (is (some? svg))
      (is (not (re-find #"g-genl" svg)) "no subsumption structure, so no rows")
      (is (contains? (drawn-terms svg) (str TmpA)))
      (is (contains? (drawn-terms svg) (str TmpB)) "the inner ring")
      (is (contains? (drawn-terms svg) (str TmpC)) "and the second hop, off TmpB")
      (is (re-find #"two hops out" body)))))

(deftest two-edge-labels-out-of-one-centre-do-not-overlap
  (let [scenes (atom [])]
    (with-redefs [svg/scene (fn [scene] (swap! scenes conj scene) nil)]
      (GET "/term" "q=comment"))
    (let [scene  (first @scenes)
          labels (set (map :label (:edges scene)))]
      (is (some? scene) "comment has relations and no taxonomy, so the radial graph draws")
      (is (every? labels ["predAllQuotedSpecified" "termsRelated"]) "both relations are drawn")
      (is (= [] (svg/faults scene)) "no label box meets another"))))

(tu/deftest-kb a-term-with-nothing-to-draw-gets-no-frame
  (tu/with-terms [lonely_type Lonely CxQuiet]
    ;; mentioned, and by exactly one unary fact: no subsumption, no binary relation
    (v/assert kb (list lonely_type Lonely) CxQuiet {:chain? false})
    (let [body (:body (GET "/term" (str "q=" Lonely)))]
      (is (= 200 (:status (GET "/term" (str "q=" Lonely)))))
      (is (nil? (svg-of body)) "no picture")
      (is (not (re-find #"kb-graph" body)) "and no empty frame or no-graph box either")
      (is (re-find #"Sentexes by index" body) "the page is otherwise exactly the page"))))

(deftest every-arrow-ends-on-a-node
  ;; A picture that draws an arrow into empty space is worse than one that draws less, so each
  ;; endpoint must land on some drawn box.
  ;;
  ;; Two assertions per query, whatever the picture holds: an `is` per arrow would make this
  ;; namespace's assertion count a function of how much the KB draws, which the matrix reads as
  ;; a skipped test (`config_expected_delta`, scripts/lib/suite-configs.sh). Collecting the
  ;; strays also names them all at once.
  (doseq [q ["animal" "dog" "Bob" "thing" "CxNaturalWorld"]]
    (let [svg   (svg-of (:body (GET "/term" (str "q=" q))))
          boxes (rects svg)
          on?   (fn [[x y]]
                  (some (fn [[bx by bw bh]]
                          (and (<= (- bx 2) x (+ bx bw 2)) (<= (- by 2) y (+ by bh 2))))
                        boxes))
          stray (into [] (for [[x1 y1 x2 y2] (segments svg)
                               [end p]       [["tail" [x1 y1]] ["head" [x2 y2]]]
                               :when         (not (on? p))]
                           (str end " " p)))]
      ;; a term with no taxonomy draws no picture at all, which is its own test above;
      ;; what is refused here is a picture with arrows and nothing to hang them on
      (is (or (nil? svg) (seq boxes)) (str q ": an <svg> with no nodes drawn in it"))
      (is (empty? stray)
          (str q ": " (count stray) " arrow end(s) not on a node — "
               (str/join ", " (take 8 stray)))))))

;; ---- what a term is, the page shows rather than restates ----------------
;;
;; A term page opens with no Supertypes, Subtypes or Disjoint-with prose lines: a supertype
;; line renders `genl` sentexes the argument groups already list, and the one reading a
;; reader cannot get from those rows is position, which is the picture. `describe` answers
;; all six readings for a caller that wants them (`describe_test`).

(deftest a-term-page-shows-its-taxonomy-rather-than-restating-it
  (let [body (:body (GET "/term" "q=dog"))]              ; dog is a mammal, and dog ⊥ cat
    (is (not (re-find #"Supertypes: " body)))
    (is (not (re-find #"Subtypes: " body)))
    (is (not (re-find #"Disjoint with" body)))
    (testing "the edge it was told is still on the page, as the sentex that says it"
      (is (re-find #"Argument position 1" body))
      (is (re-find #"mammal" body)))
    (testing "and where it sits is still drawn"
      (is (some? (svg-of body))))))

(defn- rule-lines
  "The `sx-rule` span of a rendered page as plain text lines — the layout a reader sees,
  read off the page rather than off the hiccup, since the newlines are what is being
  checked and only the rendered document has them."
  [body]
  ;; `(?s)` because the content is the newlines being checked, and `.` does not cross one
  (some-> (re-find #"(?s)<span class=\"sx-rule\">(.*?)<span class=\"cx-in\"> ∈ </span><a class=\"sx t-context\"" body)
          second
          (str/replace #"<[^>]+>" "")
          (str/replace #"&quot;" "\"")
          str/trimr
          str/split-lines))

(deftest a-rule-is-laid-out-one-antecedent-to-a-line
  ;; A rule read as one line is a rule read by counting parentheses: which literals are
  ;; the conditions and which one is the conclusion is what the line runs together.  So
  ;; the conjuncts go one to a line, each aligned under the first.  The indent is counted in
  ;; characters, which is exact because a sentence is set in the monospace face and the
  ;; span holding the newlines is `pre-wrap`.
  ;;
  ;;     (implies (and (weightOf ?x ?wx)
  ;;                   (weightOf ?y ?wy)
  ;;                   (quantityGreaterThan ?wx ?wy))
  ;;              (heavierThan ?x ?y))
  (let [rows (rule-lines (:body (GET "/term" "q=heavierThan")))
        ind  (fn [n] (apply str (repeat n \space)))]
    (is (= 4 (count rows)) "three conditions and the conclusion, one to a line")
    (is (str/starts-with? (first rows) "(implies (and ("))
    (testing "each later conjunct starts under the first, past `(implies (and `"
      (doseq [r (subvec (vec rows) 1 3)]
        (is (str/starts-with? r (str (ind 14) "(")))
        (is (not (str/starts-with? r (ind 15))))))
    (testing "and the conclusion under the antecedent, past `(implies `"
      (is (str/starts-with? (nth rows 3) (str (ind 9) "(")))
      (is (not (str/starts-with? (nth rows 3) (ind 10))))))
  (testing "a fact is one line — the layout separates an implication's two sides"
    (let [body (:body (GET "/term" "q=dog" htmx))] ; nine facts, no rule among them
      (is (not (str/includes? body "sx-rule")))
      (is (nil? (rule-lines body)))
      (is (not (re-find #"</a>\n" body)) "and no row carries a newline of its own"))))

(deftest a-comment-marks-up-its-formulas-variables-terms-and-doc-pages
  (let [body (:body (GET "/term" "q=measureInUnit"))
        text (re-find #"(?s)<span class=\"sx t-str\">&quot;.*?&quot;</span>" body)]
    (is (some? text) "the comment's text is one white literal")
    (testing "the text between the quotes is set in --prose, the quotes outside it"
      (is (str/starts-with? text "<span class=\"sx t-str\">&quot;<span class=\"str-text\">"))
      (is (str/ends-with? text "</span>&quot;</span>")))
    (testing "a formula renders as a sentence, its parens coloured by depth"
      (is (str/includes? text "<span class=\"rb1\">(</span><a class=\"sx t-pred t-pred-n\" href=\"/term?q=measureInUnit\">")))
    (testing "a variable takes the variable colour"
      (is (str/includes? text "<span class=\"t-var\">?magnitude</span>")))
    (testing "a word spelled as a stored term links as that term, and English stays text"
      (is (str/includes? text "href=\"/term?q=QuantityFn\""))
      (is (str/includes? text " holds of five kilograms. ")))
    (testing "a docs page links to the public repository"
      (is (str/includes? text "href=\"https://github.com/vaelii/vaelii/blob/develop/docs/quantity.md\""))))
  (testing "a parenthetical with commas, or headed by no stored term, stays text"
    (let [known? '#{dog}]
      (is (nil? (#'web/comment-formula known? "(dog, cat)")))
      (is (nil? (#'web/comment-formula known? "(the default)")))
      (is (= '(dog ?x) (#'web/comment-formula known? "(dog ?x)"))))))

(deftest a-row-is-a-badge-and-a-sentence
  ;; Every case the badge distinguishes is one shape and one colour, so a word beside it
  ;; says them twice.  `backward rule` next to the purple square adds nothing to a reader
  ;; who has the scale and is two words of noise to one reading the sentence.  The reading
  ;; stays in the `title`, where it costs the row nothing.
  (let [body (:body (GET "/term" "q=dog"))]
    (is (not (re-find #"badge-kind|badge-h" body)) "no words beside the badge")
    (is (re-find #"title=\"default premise · #\d+\"" body) "the reading is the title's")
    (is (re-find #"title=\"derived · #\d+\"" (:body (GET "/term" "q=Tweety")))))
  (testing "a rule's direction is the title's too, and the badge's colour"
    (let [body (:body (GET "/term" "q=heavierThan"))]
      (is (re-find #"title=\"backward rule · #\d+\"" body))
      (is (re-find #"badge badge-backward" body))))
  (testing "the belief state is state-tag's, which speaks only when a row is OUT"
    (let [body (:body (GET "/term" "q=dog"))]
      (is (not-any? #(str/includes? % "IN")
                    (map second (re-seq #"title=\"([^\"]*)\"><span class=\"badge" body)))))))

(tu/deftest-kb the-editor-lays-a-rule-out-the-way-the-page-does
  ;; A rule opened for editing arrived as one long line, where the row above it was laid
  ;; out.  The whitespace is not read back — `read-entries` reads EDN forms and the save
  ;; diffs by content — so this is for the reader and the sentence reaching the KB is the
  ;; one that was there.
  (tu/with-terms [pA pB pC pD CxEd]
    (let [h    (v/assert-rule kb [(list pA '?x) (list pB '?x) (list pC '?x)]
                              (list pD '?x) CxEd {:direction :backward})
          rows (str/split-lines (#'web/seed-text kb [h]))
          ind  (fn [n] (apply str (repeat n \space)))]
      (is (= CxEd (symbol (first rows))) "the context on a line of its own, as before")
      (is (= 5 (count rows))
          "then three conditions and the conclusion, one to a line, under it")
      (testing "aligned through the wrapper that carries the direction"
        ;; `(set/backwardRule ` is 18 wide, `(implies ` 9 more, `(and ` 5 more
        (is (str/starts-with? (second rows) "(set/backwardRule (implies (and ("))
        (doseq [r (subvec (vec rows) 2 4)]
          (is (str/starts-with? r (str (ind 32) "(")) "conjuncts under the first")
          (is (not (str/starts-with? r (ind 33)))))
        (is (str/starts-with? (nth rows 4) (str (ind 27) "("))
            "and the conclusion under the antecedent")
        (is (not (str/starts-with? (nth rows 4) (ind 28)))))
      (testing "and it reads back as the sentence it was"
        ;; the property the layout has to have: it is whitespace, so the form the save
        ;; reads is the form it would have read off one line
        (is (= (read-string (str/join "\n" (rest rows)))
               (read-string (str/replace (str/join " " (rest rows)) #"\s+" " ")))
            "one EDN form, and the same one with the layout collapsed")
        (is (= 'set/backwardRule (first (read-string (str/join "\n" (rest rows)))))
            "still inside the wrapper that carries the direction"))))
  (testing "a fact is one line, as it always was"
    (let [h (:id (first (v/find-sentexes tu/*kb* 'Muffet)))]
      (is (= 2 (count (str/split-lines (#'web/seed-text tu/*kb* [h]))))))))

(deftest the-larger-extent-goes-last-so-the-page-ends-in-the-list-that-continues
  ;; The one place size decides rather than directness.  The bottom of the page is where
  ;; a list goes on loading as a reader scrolls, so the bigger extent belongs there;
  ;; above a short one it is a wall to get past.
  ;;
  ;; A term is a context or a predicate by its spelling, so nothing this KB's own assert
  ;; path stores gives one term both extents.  An import is the other way in, and the
  ;; browser reads what is **stored** — injected at the access facade, as the front
  ;; page's self-disjoint test is, for the same reason.
  (let [row     {:id -3 :sentence '(CxSize Whatever) :context 'CxUniverse
                 :strength :monotonic}
        real-ss acc/sentexes-with-functor
        real-c  acc/count-with-functor]
    (with-redefs [acc/sentexes-with-functor (fn [t p & a]
                                              (if (= 'CxSize p) [row] (apply real-ss t p a)))
                  acc/count-with-functor    (fn [t p & a]
                                              (if (= 'CxSize p) 1 (apply real-c t p a)))]
      (let [labels (group-labels (:body (GET "/term" "q=CxSize")))
            tail   (drop-while #(not (#{"Predicate extent" "Context extent"} %)) labels)]
        (is (= ["Predicate extent" "Context extent"] tail)
            "one stored fact under it, many sentexes in it — the longer list ends the page")
        (is (= (count tail) (count (filter #{"Predicate extent" "Context extent"} labels)))
            "and the two extents are contiguous at the end, nothing between them")))))

(deftest parens-are-coloured-by-how-deep-they-are-nested
  ;; A sentence is a tree printed as a line, and the parens are the only thing saying
  ;; where a subterm ends.  Every subterm is already coloured by its role, so the
  ;; structure was the one thing on the page with no colour at all — and vaelii.com's
  ;; stylesheet has been drawing these nine for a page the engine did not emit.
  (let [out (str (#'web/render-form (web/render-env tu/*kb* {}) '(not (parentOf Ann Bob))))]
    (is (= 2 (count (re-seq #"\"rb1\"" out))) "the outer pair, both halves one colour")
    (is (= 2 (count (re-seq #"\"rb2\"" out))) "the nested pair, a colour along")
    (is (not (re-find #"\"rb3\"" out)) "and no third depth to colour"))
  (testing "the scale wraps rather than running out"
    (let [deep (reduce (fn [f _] (list 'f f)) 'x (range 10))
          out  (str (#'web/render-form (web/render-env tu/*kb* {}) deep))]
      (is (re-find #"\"rb9\"" out))
      (is (= 4 (count (re-seq #"\"rb1\"" out))) "depth 0 and depth 9 share a colour")))
  (testing "a rule's parens count along the same scale"
    (let [body (:body (GET "/term" "q=heavierThan"))]
      (is (re-find #"sx-rule\"><span class=\"sx\"><span class=\"rb1\">\(</span>" body)))))

(tu/deftest-kb a-quotation-dims-its-arguments-and-an-unquote-hole-restores-them
  (tu/with-terms [likes Ann]
    (let [html #(str (#'web/render-form (web/render-env kb {}) %))]
      (doseq [f sx/quoting-functors]
        (is (re-find #"\[:span\.(quasi)?quoted \(" (html (list likes Ann (list f '(dog Fido)))))
            (str f)))
      (is (str/includes? (html (list likes Ann '(Quasiquote (dog (Unquote ?x)))))
                         "[:span.unquoted (")))
    (testing "a reified quotation dims its arguments too"
      (v/assert kb '(reifiable_function Quote) 'CxUniverse {:chain? false})
      (v/assert kb (list likes Ann '(Quote (dog Fido))) 'CxUniverse {:chain? false})
      (let [body (:body (GET "/term" (str "q=" likes)))]
        (is (str/includes? body "nat-paren") "the quotation renders as a reified term")
        (is (re-find #"<span class=\"quoted\"><span class=\"sx\"><span class=\"rb1\">\(</span><a [^>]*>dog</a>"
                     body))))))

(deftest a-rest-marker-renders-as-text-not-a-term-link
  (let [out (str (#'web/render-form (web/render-env tu/*kb* {}) '(argN ?t 1 (?r . ?args))))]
    (is (not (re-find #"q=\." out)))
    (is (re-find #"\[:span.sx \"\.\"\]" out))))

(defn- set-cookies
  "The `Set-Cookie` values on a response, as a vector — Ring allows a header to carry a
  string or a collection of them, and this browser sets two."
  [r]
  (let [v (get-in r [:headers "Set-Cookie"])]
    (cond (nil? v) [] (string? v) [v] :else (vec v))))

(defn- derived-badges
  "How many rows of a body are derived — one badge class per row (`web/badge`)."
  [body]
  (count (re-seq #"badge-derived" body)))

(deftest a-reader-can-read-only-what-the-kb-was-told
  ;; `Ann`'s arg-1 sentexes include conclusions the engine drew from the others.  Hiding
  ;; those is a reading preference and nothing else: no belief moves, no count changes,
  ;; and the group still says how many sentexes are stored in it.  The count is read off
  ;; the shown page rather than written here: how many of them are conclusions depends on
  ;; whether the argument declarations entail (`VAELII_ASSERTIVE_ARG_TYPES`).
  (let [shown  (:body (GET "/term" "q=Ann"))
        hid    (GET "/term" "q=Ann&derived=hide")
        stored #(some->> % (re-find #"(?s)Argument position 1 .*?· (\d+) stored") second parse-long)]
    (is (pos? (derived-badges shown)) "the page shows them by default")
    (is (= (derived-badges shown)
           (- (count (re-seq #"data-h=" shown)) (count (re-seq #"data-h=" (:body hid)))))
        "and hiding drops exactly the rows badged derived")
    (is (zero? (derived-badges (:body hid))) "and leaves them out when asked")
    (is (re-find #"show derived" (:body hid)) "the control now offers the other direction")
    (is (= (stored shown) (stored (:body hid)))
        "the heading still counts what is stored, not what is rendered")
    (is (< (count (re-seq #"data-h=" (re-find #"(?s)Argument position 1 .*?</ul>" (:body hid))))
           (stored (:body hid)))
        "which is more than the hidden group lists")
    (let [grp  #"(?s)Argument position 1 .*?</ul>"
          note (some->> (re-find grp (:body hid))
                        (re-find #"(\d+) derived sentex(?:es)? not shown")
                        second parse-long)]
      (is (number? note) "the hidden group counts the rows the reading left out")
      (is (= note (derived-badges (re-find grp shown)))
          "and the count is the derived rows the shown page drew in that group")
      (is (not (re-find #"derived sentex(?:es)? not shown" shown))
          "and the shown reading leaves nothing out to count"))
    (testing "the choice is remembered, with an expiry, and does not clobber the session cookie"
      (let [cs (set-cookies hid)]
        (is (some #(re-find #"^vaelii-derived=hide;" %) cs))
        (is (some #(re-find #"Max-Age=\d+" %) cs) "persistent, unlike the sandbox cookie")
        (is (some #(re-find #"HttpOnly" %) cs))
        (is (some #(re-find #"^vaelii-sandbox=" %) cs)
            "and the token this request minted survived being set alongside it")))
    (testing "a later request carrying the cookie reads the same way, with no parameter"
      (let [again (GET "/term" "q=Ann" {"cookie" "vaelii-derived=hide"})]
        (is (zero? (derived-badges (:body again))))
        (is (not-any? #(re-find #"^vaelii-derived=" %) (set-cookies again))
            "nothing was chosen, so the preference is not re-set"))
      (testing "and so does a group's continuation, which pages the same sequence"
        (let [rows (GET "/term/rows" "q=Ann&g=0&offset=0" {"cookie" "vaelii-derived=hide"})]
          (is (zero? (derived-badges (:body rows)))))))
    (testing "asking to show them again clears it"
      (let [back (GET "/term" "q=Ann&derived=show" {"cookie" "vaelii-derived=hide"})]
        (is (= (derived-badges shown) (derived-badges (:body back))))
        (is (some #(re-find #"^vaelii-derived=show;" %) (set-cookies back)))))))

(deftest hiding-derived-rows-pages-the-same-sequence-it-would-have
  ;; The offset means the same thing under either setting — it indexes the group's
  ;; records, not the rows that survived the filter — so a reader who toggles part way
  ;; down a list neither sees a row twice nor steps over one.
  (let [page (fn [off cookie]
               (mapv second (re-seq #"data-h=\"(\d+)\""
                                    (:body (GET "/term/rows" (str "q=Ann&g=0&offset=" off)
                                             (when cookie {"cookie" cookie}))))))
        all  (page 0 nil)
        kept (page 0 "vaelii-derived=hide")]
    (is (seq kept))
    (is (< (count kept) (count all)) "fewer rows")
    (is (= kept (filterv (set kept) all))
        "and they are the rows the unfiltered page had, in the order it had them")))

(tu/deftest-kb a-handle-inside-a-sentence-renders-as-the-sentence-it-names
  ;; `(except (sentexHandle 41))` tells a reader that a sentex is hidden and not which
  ;; one, and the handle is the one thing on the page they cannot look up without leaving
  ;; it.  `render-form` expands it, so every surface that prints a meta-sentex is fixed at
  ;; once.
  (tu/with-terms [wingsOf Pip CxHide]
    (let [h    (v/assert kb (list wingsOf Pip) CxHide)
          _    (v/assert kb (list 'except (list 'sentexHandle h)) CxHide)
          env (web/render-env kb {})
          out  (str (#'web/render-form env (list 'except (list 'sentexHandle h))))]
      (is (re-find (re-pattern (name wingsOf)) out)
          "the sentence the handle names, not the integer")
      (is (re-find (re-pattern (str "/sentex/" h)) out) "linked to the sentex it names")
      (is (not (re-find (re-pattern (str ">" h "<")) out))
          "and the bare handle is not what is printed"))
    (testing "a handle whose record is gone still says so"
      (is (re-find #"gone" (str (#'web/render-form (web/render-env kb {}) '(except (sentexHandle 999999)))))))
    (testing "a sentence naming a handle that reaches back to it renders the back-edge"
      ;; nothing the assert path stores can be one — a handle predates the sentex naming
      ;; it — so the cycle is injected at the read the expansion makes
      (let [self {:id 7 :sentence '(except (sentexHandle 7)) :context 'CxUniverse
                  :strength :monotonic}]
        (with-redefs [acc/sentex (fn [& _] self)]
          (is (re-find #"\(above\)" (str (#'web/render-form (web/render-env kb {}) '(except (sentexHandle 7)))))))))))

(tu/deftest-kb a-compound-type-node-colours-as-a-type-not-a-number
  ;; An imported ontology names a type it has no atomic name for with a function term, so a
  ;; type node need not be a symbol — and the non-symbol fallback is the *number* colour.
  ;; 17,211 of the types in the OpenCyc import `docs/kbs.md` measures are compounds, so
  ;; getting this order wrong is a page of red.
  (tu/with-terms [CollectionFn base_type member_type]
    (let [nat (list CollectionFn base_type)]
      (v/assert kb (list 'genl nat 'thing) 'CxUniverse {:chain? false})
      (v/assert kb (list 'genl member_type nat) 'CxUniverse {:chain? false})
      (let [body (:body (GET "/term" (str "q=" (java.net.URLEncoder/encode (pr-str nat) "UTF-8"))))]
        (is (re-find #"<h2>Term <a class=\"sx t-type\"" body))
        (is (not (re-find #"<h2>Term <a class=\"sx t-num\"" body)))))))

(tu/deftest-kb a-relation-that-is-a-genl-node-colours-as-a-predicate
  ;; `(genl performedBy doneBy)` makes both nodes of the genl hierarchy; the stored
  ;; arity of two colours each, and the snake_case temporary shows the spelling decides
  ;; nothing.
  (is (re-find #"<h2>Term <a class=\"sx t-pred\"" (:body (GET "/term" "q=performedBy"))))
  (tu/with-terms [near_rel close_rel]
    (v/assert kb (list 'symmetric near_rel) 'CxUniverse {:chain? false})
    (v/assert kb (list 'symmetric close_rel) 'CxUniverse {:chain? false})
    (v/assert kb (list 'genl near_rel close_rel) 'CxUniverse {:chain? false})
    (is (re-find #"<h2>Term <a class=\"sx t-pred\"" (:body (GET "/term" (str "q=" near_rel)))))))

(tu/deftest-kb a-predicate-of-three-or-more-places-takes-the-wider-predicate-colour
  (tu/with-terms [pairOf tripleOf]
    (v/assert kb (list 'arity pairOf 2) 'CxUniverse)
    (v/assert kb (list 'arity tripleOf 3) 'CxUniverse)
    (is (re-find #"<h2>Term <a class=\"sx t-pred\"" (:body (GET "/term" (str "q=" pairOf)))))
    (is (re-find #"<h2>Term <a class=\"sx t-pred t-pred-n\"" (:body (GET "/term" (str "q=" tripleOf)))))))

(deftest a-logical-connective-takes-the-connective-colour
  (doseq [c '[and or not implies]]
    (is (re-find #"<h2>Term <a class=\"sx t-conn\"" (:body (GET "/term" (str "q=" c)))) (str c))))

(tu/deftest-kb a-hub-draws-its-cap-and-says-what-it-left-out
  (tu/with-terms [hub_type]
    (v/assert kb (list 'genl hub_type 'thing) 'CxUniverse {:chain? false})
    (v/assert-many kb (for [i (range 400)]
                        (list 'genl (symbol (str (name hub_type) "_kid" i)) hub_type))
                   'CxUniverse {:chain? false})
    (let [body (:body (GET "/term" (str "q=" hub_type)))
          svg  (svg-of body)]
      (testing "the row is capped — 400 subtypes are not 400 nodes"
        (is (= 8 (count (filter #(str/includes? % "_kid") (drawn-terms svg))))))
      (testing "and the caption says so, with the count it read"
        (is (re-find #"showing 8 of 400 direct subtypes" body)))
      (testing "the centre is still in its own graph"
        (is (contains? (drawn-terms svg) (str hub_type)))))))

(def ^:private capped-kids
  "Twelve subtype names, more than `graph-row-cap`, whose sort order is their alphabet
  order: the eight a capped row draws are `kid_a` through `kid_h`."
  (mapv #(str "kid_" %) "abcdefghijkl"))

(deftest a-capped-row-draws-the-same-terms-whatever-order-they-were-asserted-in
  (let [hub   'cap_hub
        drawn (fn [kids]
                (tu/with-cleared-kb [kb tu/isolated-fresh]
                  (v/assert-many kb (for [k kids] (list 'genl (symbol k) hub))
                                 'CxRowOrder {:chain? false})
                  (let [body (:body ((web/app kb) {:request-method :get :uri "/term"
                                                   :query-string (str "q=" hub)}))]
                    {:kids (set (filter #(str/starts-with? % "kid_")
                                        (drawn-terms (svg-of body))))
                     :body body})))
        fwd   (drawn capped-kids)
        bwd   (drawn (rseq capped-kids))]
    (is (= (set (take 8 capped-kids)) (:kids fwd)) "the first eight in sort order")
    (is (= (:kids fwd) (:kids bwd)) "the same eight, asserted in the other order")
    (testing "and the caption counts the twelve it read"
      (is (re-find #"showing 8 of 12 direct subtypes" (:body fwd)))
      (is (re-find #"showing 8 of 12 direct subtypes" (:body bwd))))))

(deftest mammal-s-subtype-row-is-its-first-eight-children-in-sort-order
  ;; `mammal` has twelve direct `genl` children in the shipped ontology, so its row is
  ;; capped.  The row is asserted exactly: the first eight in sort order, not whichever
  ;; eight the index returned first.
  (let [grow (ns-resolve 'vaelii.browser.web 'grow)
        {:keys [rows direct]} (grow tu/*kb* 'genl :down 1 'mammal 1 nil)]
    (is (= '#{cat cow dog fox hare horse human lion}
           (set (map :term (first rows)))))
    (is (= {:shown 8 :total 12 :exact? true :more? false} direct))))

(deftest a-node-past-the-row-limit-draws-no-sample-whatever-the-assertion-order
  ;; Past `graph-row-limit` the read does not hold every neighbour, so any eight of it
  ;; would be eight of the index's order.  The node draws none, the same in both KBs, and
  ;; the caption says why.
  (let [hub   'wide_hub
        kids  (mapv #(format "wkid_%04d" %) (range 520))
        drawn (fn [kids]
                (tu/with-cleared-kb [kb tu/isolated-fresh]
                  (v/assert-many kb (for [k kids] (list 'genl (symbol k) hub))
                                 'CxRowOrder {:chain? false})
                  (let [body (:body ((web/app kb) {:request-method :get :uri "/term"
                                                   :query-string (str "q=" hub)}))]
                    {:kids (set (filter #(str/starts-with? % "wkid_")
                                        (drawn-terms (svg-of body))))
                     :body body})))
        fwd   (drawn kids)
        bwd   (drawn (rseq kids))]
    (is (= #{} (:kids fwd) (:kids bwd)) "no sample of an order the reader cannot name")
    (is (re-find #"more than 500 direct subtypes, too many to draw" (:body fwd)))
    (is (re-find #"more than 500 direct subtypes, too many to draw" (:body bwd)))))

;; ---- the read is bounded, not just the render ---------------------------

(def ^:private facade-read-ops
  "Every read op the browser can reach, taken from the daemon's own allowlist rather than
  listed here — so an op added to the surface is counted by this the day it exists.  These
  are exactly the calls that are an HTTP round-trip under `--attach`."
  (into [] (filter #(ns-resolve 'vaelii.browser.access %)) (map symbol (keys @(resolve 'vaelii.host.serve/ops)))))

(defn- read-counts
  "Run `f` with every facade read counted, and answer `{op n}`."
  [f]
  (let [counts (atom {})
        vars   (mapv (fn [op] [op (ns-resolve 'vaelii.browser.access op)]) facade-read-ops)
        orig   (into {} (map (fn [[_ vr]] [vr @vr])) vars)]
    (try
      (doseq [[op vr] vars]
        (let [g (orig vr)]
          (alter-var-root vr (constantly (fn [& args]
                                           (swap! counts update op (fnil inc 0))
                                           (apply g args))))))
      (f)
      (finally (doseq [[_ vr] vars] (alter-var-root vr (constantly (orig vr))))))
    @counts))

(def ^:private graph-read-budget
  "What the picture may cost one of the hub pages below, in facade reads: the 24 its twelve
  row expansions, six a side, may spend.  A hub's subtypes are leaves one read names
  together, so the page spends nothing on edges (`graph-edge-budget`).  Stated here and
  asserted below, because a graph that renders without a click may never be the reason a
  term page is slow."
  24)

(tu/deftest-kb the-graph-costs-a-bounded-number-of-reads-whatever-the-fan-out
  ;; The defect this exists to catch is the one a render cap hides: capping what is *drawn*
  ;; is not capping what is *read*, and a page that draws eight of forty thousand subtypes
  ;; by reading forty thousand looks identical on the shipped schema.
  (tu/with-terms [tiny_type mid_type big_type]
    (doseq [[t n] [[tiny_type 3] [mid_type 40] [big_type 400]]]
      (v/assert kb (list 'genl t 'thing) 'CxUniverse {:chain? false})
      (v/assert-many kb (for [i (range n)] (list 'genl (symbol (str (name t) "_kid" i)) t))
                     'CxUniverse {:chain? false}))
    (let [gvar  (ns-resolve 'vaelii.browser.web 'term-graph)
          drawn (fn [t] (read-counts #(GET "/term" (str "q=" t))))
          plain (fn [t] (with-redefs-fn {gvar (fn [& _] nil)}
                          #(read-counts (fn [] (GET "/term" (str "q=" t))))))
          added (fn [t] (- (reduce + (vals (drawn t))) (reduce + (vals (plain t)))))
          [tiny mid big] (map added [tiny_type mid_type big_type])]
      (testing "the graph stays inside its stated budget at every width"
        (doseq [[label n] [["tiny" tiny] ["mid" mid] ["big" big]]]
          (is (<= 0 n graph-read-budget) (str label " hub added " n))))
      (testing "and does not grow with the fan-out — 400 subtypes cost exactly what 40 do"
        (is (= mid big) (str mid " vs " big)))
      (testing "the wide ones pay for their caption, the narrow one has nothing to caption"
        (is (re-find #"showing 8 of 400" (:body (GET "/term" (str "q=" big_type)))))
        (is (not (re-find #"showing " (:body (GET "/term" (str "q=" tiny_type)))))))
      (testing "and the belief it needs rides the page's one batched read, not a read a node"
        (is (= 1 (get (drawn big_type) 'believed))))
      (testing "every read it makes is one the daemon serves, so --attach renders the same"
        (is (every? (set facade-read-ops) (keys (drawn big_type))))))))

(deftest the-term-graph-samples-a-wide-term-the-same-way-whatever-was-asserted-first
  ;; The picture draws eight of a wide term's neighbours, and which eight is a question the
  ;; page has to answer the same way twice.  The groups it reads them off come from a *set*
  ;; of handles, so a prefix taken as they arrive is a sample by hash of the handle values —
  ;; the same knowledge, asserted after a different amount of other knowledge, then draws a
  ;; different picture and captions it identically.  Ordered by handle it is the term's
  ;; earliest mentions, which is the same prefix either way.
  (let [n     60                                    ; wider than graph-flank-scan, so it cuts
        hub   'HubTerm
        build (fn [kb pad]
                ;; the padding shifts every later handle; the hub's own facts still land in
                ;; the same order relative to one another, which is what the prefix reads
                (when (pos? pad)
                  (v/assert-many kb (for [i (range pad)]
                                      (list 'padOf (symbol (str "Pad" i))
                                            (symbol (str "Pad" (inc i)))))
                                 'CxGraphOrder {:chain? false}))
                (v/assert-many kb (for [i (range n)]
                                    (list 'nearOf hub (symbol (str "Near" i))))
                               'CxGraphOrder {:chain? false}))
        drawn (fn [pad]
                (tu/with-cleared-kb [kb tu/isolated-fresh]
                  (build kb pad)
                  (drawn-terms (svg-of (:body ((web/app kb)
                                               {:request-method :get :uri "/term"
                                                :query-string (str "q=" hub)}))))))
        a     (drawn 0)
        b     (drawn 137)]
    (is (contains? a (str hub)) "the wide term got a picture")
    (is (< 1 (count a) n) "and it really is a sample — the prefix cut")
    (is (= a b) "the same neighbours drawn, whatever else was asserted first")
    (testing "and the caption says what the sample is rather than only how big it is"
      (tu/with-cleared-kb [kb tu/isolated-fresh]
        (build kb 0)
        (let [body (:body ((web/app kb) {:request-method :get :uri "/term"
                                         :query-string (str "q=" hub)}))]
          (is (str/includes? body "earliest mentions")))))))

;; ---- belief, and failure ------------------------------------------------

(tu/deftest-kb a-defeated-edge-leaves-the-graph-and-stays-in-the-list
  (tu/with-terms [worksWith TmpX TmpY CxDefeat]
    (let [h (v/assert kb (list worksWith TmpX TmpY) CxDefeat)]
      (is (some? (svg-of (:body (GET "/term" (str "q=" TmpX))))) "drawn while believed")
      (v/assert kb (list 'not (list worksWith TmpX TmpY)) CxDefeat {:strength :monotonic})
      (is (false? (v/believed? kb h)) "the default is defeated by the known-true negation")
      (let [body (:body (GET "/term" (str "q=" TmpX)))]
        (is (nil? (svg-of body))
            "the only edge is gone, so the node it reached is gone, so there is nothing to draw")
        (is (re-find #"badge-out" body)
            "and the row is still listed, dimmed — the page does not disagree with itself")))))

;; ---- the nearest neighbours in the subsumption order ---------------------

(defn- node-ys
  "Each drawn term's box `y`, by the node's title.  A smaller `y` is a higher row."
  [svg]
  (into {}
        (map (fn [[_ y t]] [t (Long/parseLong y)]))
        (re-seq #"y=\"(-?\d+)\"\s*/?>(?:</rect>)?<text[^>]*>[^<]*</text><title>([^<]*)</title>"
                (or svg ""))))

(defn- grown
  "One side of the taxonomy graph of `term`, as `[term from]` pairs per row."
  [dir hops term]
  (let [grow (ns-resolve 'vaelii.browser.web 'grow)]
    (mapv (fn [row] (into #{} (map (juxt :term :from)) row))
          (:rows (grow tu/*kb* 'genl dir hops term 6 nil)))))

(tu/deftest-kb a-stated-genl-to-a-farther-supertype-is-not-drawn-as-a-direct-neighbour
  ;; `near_sub ⊂ near_mid ⊂ near_top`, and `(genl near_sub near_top)` is stated beside them
  (tu/with-terms [near_sub near_mid near_top]
    (v/assert kb (list 'genl near_mid near_top) 'CxUniverse)
    (v/assert kb (list 'genl near_sub near_mid) 'CxUniverse)
    (v/assert kb (list 'genl near_sub near_top) 'CxUniverse)
    (testing "above the subtype: the middle type, and the top type above the middle type"
      (let [[row1 row2] (grown :up 2 near_sub)]
        (is (= #{[near_mid near_sub]} row1))
        (is (contains? row2 [near_top near_mid])))
      (doseq [qs ["&derived=show" "&derived=hide"]]
        (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" near_sub qs)))))]
          (is (< (ys (str near_top)) (ys (str near_mid)) (ys (str near_sub))) qs))))
    (testing "below the top type: the middle type, and the subtype below the middle type"
      (let [[row1 row2] (grown :down 2 near_top)]
        (is (= #{[near_mid near_top]} row1))
        (is (= #{[near_sub near_mid]} row2)))
      (doseq [qs ["&derived=show" "&derived=hide"]]
        (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" near_top qs)))))]
          (is (< (ys (str near_top)) (ys (str near_mid)) (ys (str near_sub))) qs))))))

(tu/deftest-kb a-type-an-intersection-places-draws-the-intersected-types-directly-above
  ;; no `genl` sentence is stated for `met_both`: the `intersection` rules derive both
  (tu/with-terms [met_both met_left met_right]
    (v/assert kb (list 'intersection met_both met_left met_right) 'CxUniverse)
    (is (= #{[met_left met_both] [met_right met_both]} (first (grown :up 1 met_both))))
    (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" met_both "&derived=show")))))]
      (is (< (ys (str met_left)) (ys (str met_both))))
      (is (= (ys (str met_left)) (ys (str met_right)))))
    (is (= #{[met_both met_left]} (first (grown :down 1 met_left))))))

(tu/deftest-kb an-edge-an-intersection-derives-puts-a-stated-farther-supertype-above-it
  ;; `met_both ⊂ met_left` is derived, `met_left ⊂ met_far` is stated, and
  ;; `(genl met_both met_far)` is stated beside them
  (tu/with-terms [met_both met_left met_right met_far]
    (v/assert kb (list 'genl met_left met_far) 'CxUniverse)
    (v/assert kb (list 'intersection met_both met_left met_right) 'CxUniverse)
    (v/assert kb (list 'genl met_both met_far) 'CxUniverse)
    (let [[row1 row2] (grown :up 2 met_both)]
      (is (= #{[met_left met_both] [met_right met_both]} row1))
      (is (contains? row2 [met_far met_left])))
    (let [[row1 row2] (grown :down 2 met_far)]
      (is (= #{[met_left met_far]} row1))
      (is (= #{[met_both met_left]} row2)))))

(tu/deftest-kb one-side-of-the-taxonomy-graph-gives-the-subsumption-edges-it-drew-as-pairs
  (tu/with-terms [near_sub near_mid near_top]
    (v/assert kb (list 'genl near_mid near_top) 'CxUniverse)
    (v/assert kb (list 'genl near_sub near_mid) 'CxUniverse)
    (v/assert kb (list 'genl near_sub near_top) 'CxUniverse)
    (let [grow  (ns-resolve 'vaelii.browser.web 'grow)
          up    (:edges (grow kb 'genl :up 2 near_sub 6 nil))
          down  (:edges (grow kb 'genl :down 2 near_top 6 nil))]
      (is (contains? up [near_sub near_mid]))
      (is (contains? up [near_mid near_top]))
      (is (not (contains? up [near_sub near_top])))
      (is (= #{[near_mid near_top] [near_sub near_mid]} down)))))

(defn- grown-contexts
  "One side of the taxonomy graph of context `c`, as `[context from]` pairs per row."
  [dir hops c]
  (let [grow (ns-resolve 'vaelii.browser.web 'grow)]
    (mapv (fn [row] (into #{} (map (juxt :term :from)) row))
          (:rows (grow tu/*kb* 'genlCx dir hops c 6 nil)))))

(tu/deftest-kb a-stated-genlCx-to-a-farther-context-is-not-drawn-as-a-direct-neighbour
  ;; `CxNearLeaf → CxNearMid → CxNearTop`, and `(genlCx CxNearLeaf CxNearTop)` is stated
  ;; beside them
  (tu/with-terms [CxNearLeaf CxNearMid CxNearTop]
    (v/assert kb (list 'genlCx CxNearMid CxNearTop) 'CxUniverse)
    (v/assert kb (list 'genlCx CxNearLeaf CxNearMid) 'CxUniverse)
    (v/assert kb (list 'genlCx CxNearLeaf CxNearTop) 'CxUniverse)
    (testing "above the lowest context: the middle context, and the top context above the middle one"
      (let [[row1 row2] (grown-contexts :up 2 CxNearLeaf)]
        (is (= #{[CxNearMid CxNearLeaf]} row1))
        (is (= #{[CxNearTop CxNearMid]} row2)))
      (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" CxNearLeaf)))))]
        (is (< (ys (str CxNearTop)) (ys (str CxNearMid)) (ys (str CxNearLeaf))))))
    (testing "below the top context: the middle context, and the lowest context below the middle one"
      (let [[row1 row2] (grown-contexts :down 2 CxNearTop)]
        (is (= #{[CxNearMid CxNearTop]} row1))
        (is (= #{[CxNearLeaf CxNearMid]} row2)))
      (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" CxNearTop)))))]
        (is (< (ys (str CxNearTop)) (ys (str CxNearMid)) (ys (str CxNearLeaf))))))))

(tu/deftest-kb a-context-page-draws-both-sides-of-a-genlCx-diamond
  ;; `CxDiaLeaf` reaches `CxDiaTop` through `CxDiaLeft` and through `CxDiaRight`, and
  ;; `(genlCx CxDiaLeaf CxDiaTop)` is stated beside them
  (tu/with-terms [CxDiaLeaf CxDiaLeft CxDiaRight CxDiaTop]
    (v/assert kb (list 'genlCx CxDiaLeft CxDiaTop) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDiaRight CxDiaTop) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDiaLeaf CxDiaLeft) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDiaLeaf CxDiaRight) 'CxUniverse)
    (v/assert kb (list 'genlCx CxDiaLeaf CxDiaTop) 'CxUniverse)
    (is (= #{[CxDiaLeft CxDiaLeaf] [CxDiaRight CxDiaLeaf]} (first (grown-contexts :up 1 CxDiaLeaf))))
    (is (= #{[CxDiaLeft CxDiaTop] [CxDiaRight CxDiaTop]} (first (grown-contexts :down 1 CxDiaTop))))
    (let [ys (node-ys (svg-of (:body (GET "/term" (str "q=" CxDiaLeaf)))))]
      (is (= (ys (str CxDiaLeft)) (ys (str CxDiaRight))))
      (is (< (ys (str CxDiaTop)) (ys (str CxDiaLeft)) (ys (str CxDiaLeaf)))))))

(defn- scenes-of
  "The scenes `svg/scene` drew while the browser answered `uri` with query `qs`."
  [uri qs]
  (let [seen (atom [])
        orig svg/scene]
    (with-redefs [svg/scene (fn [s] (swap! seen conj s) (orig s))]
      (GET uri qs))
    @seen))

(tu/deftest-kb no-picture-on-the-named-pages-has-an-overlap-or-a-crossing
  (tu/with-terms [lay_top lay_mid lay_left lay_right lay_low lay_leaf]
    (v/assert-many kb [(list 'genl lay_mid lay_top) (list 'genl lay_left lay_mid)
                       (list 'genl lay_right lay_top) (list 'genl lay_low lay_left)
                       (list 'genl lay_low lay_right) (list 'genl lay_leaf lay_low)]
                   'CxUniverse {:chain? false})
    (doseq [[uri qs] [["/term" "q=thing"] ["/term" "q=animal"] ["/term" "q=organism"]
                      ["/term" "q=parentOf"] ["/term" "q=CxWell"]
                      ["/closure" (str "dir=genls&q=" lay_leaf)] ["/closure" "dir=specs&q=animal"]
                      ["/closure" "dir=genls&q=CxWell"]]]
      (is (= [] (mapcat svg/faults (scenes-of uri qs))) (str uri "?" qs)))))

(tu/deftest-kb the-layered-drawings-run-left-to-right-when-asked
  (let [td   (GET "/term" "q=animal")
        lr   (GET "/term" "q=animal&orient=lr")
        xs   (node-xs (svg-of (:body lr)))
        ys   (node-ys (svg-of (:body td)))
        sub? (fn [t] (and (not= "animal" t) (v/genl? kb (symbol t) 'animal)))
        subx (first (filter sub? (keys xs)))
        suby (first (filter sub? (keys ys)))]
    (is (some? subx))
    (is (some? suby))
    (is (< (ys "organism") (ys "animal") (ys suby))
        "top-down puts the supertype above the term and the subtype below it")
    (is (< (second (xs "organism")) (first (xs "animal")))
        "left-right puts the supertype left of the term")
    (is (< (second (xs "animal")) (first (xs subx)))
        "and the subtype right of it")
    (testing "the switch is a query parameter and a cookie"
      (is (re-find #"orient=lr" (:body td)))
      (is (re-find #"aria-label=\"draw the layered graphs left to right\"" (:body td)))
      (is (re-find #"orient=td" (:body lr)))
      (is (re-find #"aria-label=\"draw the layered graphs top-down\"" (:body lr)))
      (is (re-find #"<a [^>]*class=\"kb-graph-orient\"[^>]*><svg[^>]*class=\"kb-graph-orient-icon\""
                   (:body td))
          "the control is a picture, not a word")
      (is (re-find #"class=\"kb-graph-orient-icon\"[^>]*>.*?M8 10V6" (:body td))
          "the icon shows the top-down orientation with the arrow pointing up")
      (is (re-find #"class=\"kb-graph-orient-icon\"[^>]*>.*?M10 8H6" (:body lr))
          "and the left-right orientation with the arrow pointing left")
      (is (some #(re-find #"^vaelii-orient=lr;" %) (set-cookies lr)))
      (is (some #(re-find #"Max-Age=\d+" %) (set-cookies lr)))
      (is (some #(re-find #"HttpOnly" %) (set-cookies lr)))
      (is (not-any? #(re-find #"^vaelii-orient=" %) (set-cookies td))
          "nothing was chosen, so the preference is not re-set"))
    (testing "the switch draws inside the figure, over the picture"
      (is (re-find #"<figure class=\"kb-graph-fig\"><a [^>]*class=\"kb-graph-orient\"" (:body td))
          "the figure's first child is the switch, and the picture follows it"))
    (testing "a later request carrying the cookie reads left to right with no parameter"
      (let [again (GET "/term" "q=animal" {"cookie" "vaelii-orient=lr"})]
        (is (= (node-xs (svg-of (:body again))) xs))
        (is (not-any? #(re-find #"^vaelii-orient=" %) (set-cookies again)))))
    (testing "asking for top-down again clears it"
      (let [back (GET "/term" "q=animal&orient=td" {"cookie" "vaelii-orient=lr"})]
        (is (= (node-ys (svg-of (:body back))) ys))
        (is (some #(re-find #"^vaelii-orient=td;" %) (set-cookies back)))))))

(tu/deftest-kb no-left-right-drawing-on-the-named-pages-has-an-overlap-or-a-crossing
  (tu/with-terms [lay_top lay_mid lay_left lay_right lay_low lay_leaf]
    (v/assert-many kb [(list 'genl lay_mid lay_top) (list 'genl lay_left lay_mid)
                       (list 'genl lay_right lay_top) (list 'genl lay_low lay_left)
                       (list 'genl lay_low lay_right) (list 'genl lay_leaf lay_low)]
                   'CxUniverse {:chain? false})
    (doseq [[uri qs] [["/term" "q=thing&orient=lr"] ["/term" "q=animal&orient=lr"]
                      ["/term" "q=organism&orient=lr"] ["/term" "q=parentOf&orient=lr"]
                      ["/term" "q=CxWell&orient=lr"]
                      ["/closure" (str "dir=genls&q=" lay_leaf "&orient=lr")]
                      ["/closure" "dir=specs&q=animal&orient=lr"]
                      ["/closure" "dir=genls&q=CxWell&orient=lr"]]]
      (is (= [] (mapcat svg/faults (scenes-of uri qs))) (str uri "?" qs)))))

(tu/deftest-kb every-edge-between-two-drawn-nodes-is-drawn
  (testing "a diamond draws both edges into its top"
    (tu/with-terms [dia_leaf dia_left dia_right dia_top]
      (v/assert-many kb [(list 'genl dia_left dia_top) (list 'genl dia_right dia_top)
                         (list 'genl dia_leaf dia_left) (list 'genl dia_leaf dia_right)]
                     'CxUniverse {:chain? false})
      (is (= 4 (count (re-seq #"class=\"g-edge g-genl\""
                              (svg-of (:body (GET "/term" (str "q=" dia_leaf))))))))))
  (testing "seven parent contexts each draw an edge into the context all seven see"
    (tu/with-terms [CxWide CxOne CxTwo CxThree CxFour CxFive CxSix CxSeven CxAbove]
      (let [ps [CxOne CxTwo CxThree CxFour CxFive CxSix CxSeven]]
        (v/assert-many kb (concat (for [p ps] (list 'genlCx CxWide p))
                                  (for [p ps] (list 'genlCx p CxAbove)))
                       'CxUniverse {:chain? false})
        (is (= 14 (count (re-seq #"class=\"g-edge g-genlCx\""
                                 (svg-of (:body (GET "/term" (str "q=" CxWide))))))))))))

(tu/deftest-kb a-second-row-whose-nodes-hang-off-different-parents-is-drawn
  (tu/with-terms [dep_top dep_left dep_right dep_l1 dep_l2 dep_r1 dep_r2]
    (v/assert-many kb [(list 'genl dep_left dep_top) (list 'genl dep_right dep_top)
                       (list 'genl dep_l1 dep_left) (list 'genl dep_l2 dep_left)
                       (list 'genl dep_r1 dep_right) (list 'genl dep_r2 dep_right)
                       (list 'genl dep_r1 dep_l1)]
                   'CxUniverse {:chain? false})
    (let [svg (svg-of (:body (GET "/term" (str "q=" dep_top))))]
      (is (= (set (map str [dep_top dep_left dep_right dep_l1 dep_l2 dep_r1 dep_r2]))
             (drawn-terms svg)))
      (is (= 7 (count (re-seq #"class=\"g-edge g-genl\"" svg)))
          "dep_r1 ⊂ dep_l1 joins two second-row nodes found from different parents"))))

(deftest a-node-an-unread-edge-could-join-is-not-drawn
  (let [drop-unread (ns-resolve 'vaelii.browser.web 'drop-unread)
        depth       '{c 0 a 1 b 1 x 2}]
    (is (= '#{c a b} (drop-unread '#{c a b x} 'c :down depth {} '{c #{a b} a #{x}})))
    (is (= '#{c a b x} (drop-unread '#{c a b x} 'c :down depth '{x #{a}} '{c #{a b} a #{x} x #{}})))))

(tu/deftest-kb a-context-page-says-how-many-contexts-that-see-it-it-did-not-draw
  (tu/with-terms [CxHigh CxMiddle CxLow CxDeep]
    (v/assert-many kb [(list 'genlCx CxMiddle CxHigh) (list 'genlCx CxLow CxMiddle)
                       (list 'genlCx CxDeep CxLow)]
                   'CxUniverse {:chain? false})
    (let [body (:body (GET "/term" (str "q=" CxHigh)))]
      (is (not (contains? (drawn-terms (svg-of body)) (str CxDeep)))
          "three rows down is past the picture's two")
      (is (str/includes? body "showing 2 of 3 contexts that see it")))))

(tu/deftest-kb a-related-term-the-rows-draw-is-drawn-once
  (tu/with-terms [dup_top dup_sub namesKind]
    (v/assert-many kb [(list 'genl dup_sub dup_top) (list namesKind dup_top dup_sub)]
                   'CxUniverse {:chain? false})
    (let [body (:body (GET "/term" (str "q=" dup_top)))]
      (is (= 1 (count (re-seq (re-pattern (str "<title>" dup_sub "</title>")) (svg-of body)))))
      (is (str/includes? body (str dup_sub ", drawn in the rows, is also related by " namesKind))))))

(tu/deftest-kb a-picture-read-at-a-context-draws-only-what-that-context-sees
  (tu/with-terms [CxSeen CxSibling CxReader seen_top seen_kind seen_part far_top relatesTo
                  Ann Bob Carl]
    (v/assert-many kb [(list 'genlCx CxReader CxSeen) (list 'genlCx CxSibling CxSeen)]
                   'CxUniverse {:chain? false})
    (v/assert-many kb [(list 'genl seen_kind seen_top) (list 'genl seen_part seen_top)
                       (list relatesTo Ann Bob)]
                   CxSeen {:chain? false})
    (v/assert-many kb [(list 'genl seen_kind far_top) (list relatesTo seen_part seen_kind)
                       (list 'partition seen_top seen_kind seen_part) (list relatesTo Ann Carl)]
                   CxSibling {:chain? false})
    (let [svg   (fn [q ctx] (svg-of (:body (GET "/term" (str "q=" q (when ctx (str "&ctx=" ctx)))))))
          says? (fn [q ctx & words] (mapv #(str/includes? (svg q ctx) (str %)) words))]
      (testing "a supertype, a related term and a cover stated in a sibling context"
        (is (= [true false false] (says? seen_kind CxReader seen_top far_top relatesTo)))
        (is (= [true true true] (says? seen_kind nil seen_top far_top relatesTo)))
        (is (= [false true] [(first (says? seen_top CxReader "partition:"))
                             (first (says? seen_top nil "partition:"))])))
      (testing "an individual's relation stated in a sibling context"
        (is (= [true false] (says? Ann CxReader Bob Carl)))
        (is (= [true true] (says? Ann nil Bob Carl)))))))

(tu/deftest-kb a-context-closure-draws-its-ancestor-and-descendant-sets
  (tu/with-terms [CxTop CxMid CxLeaf CxSide]
    (v/assert-many kb [(list 'genlCx CxMid CxTop) (list 'genlCx CxLeaf CxMid)
                       (list 'genlCx CxLeaf CxSide) (list 'genlCx CxSide CxTop)]
                   'CxUniverse {:chain? false})
    (let [up   (:body (GET "/closure" (str "dir=genls&q=" CxLeaf)))
          down (:body (GET "/closure" (str "dir=specs&q=" CxTop)))]
      (is (every? (drawn-terms (svg-of up)) (map str [CxLeaf CxMid CxSide CxTop])))
      (is (= 4 (count (re-seq #"class=\"g-edge g-genlCx\"" (svg-of down)))))
      (is (str/includes? up "All descendant contexts"))
      (is (str/includes? (:body (GET "/term" (str "q=" CxMid))) "All ancestor contexts")))))

(tu/deftest-kb an-undeclared-functor-used-with-two-arguments-is-coloured-as-a-relation
  (tu/with-terms [dislikes sneersAt Ann Bob]
    (v/assert-many kb [(list dislikes Ann Bob) (list sneersAt Ann Bob) (list 'genl sneersAt dislikes)]
                   'CxUniverse {:chain? false})
    (is (= [false false] (mapv #(v/relation? kb %) [dislikes sneersAt])))
    (is (= #{"g-node t-pred g-centre" "g-node t-pred"}
           (set (map second (re-seq #"<g class=\"(g-node[^\"]*)\""
                                    (svg-of (:body (GET "/term" (str "q=" dislikes)))))))))))

(tu/deftest-kb an-out-conclusion-draws-its-justifications-and-what-holds-it-out
  (tu/with-terms [bird penguin flies Opus Tweety CxFly]
    (let [rule (list 'set/defaultRule (list 'set/forwardRule (list 'implies (list bird '?x) (list flies '?x))))]
      (v/assert kb rule CxFly)
      (v/assert kb (list 'exceptWhen (list penguin '?x) rule) CxFly)
      (doseq [s [(list bird Opus) (list penguin Opus) (list bird Tweety)]] (v/assert kb s CxFly))
      (v/assert kb (list 'not (list flies Tweety)) CxFly {:strength :monotonic})
      (doseq [[ind says] [[Opus (str "excepted, since (" penguin " " Opus ") holds")]
                          [Tweety (str "defeated by (not (" flies " " Tweety "))")]]]
        (let [h    (v/handle-of kb (list flies ind) CxFly)
              body (:body (GET (str "/why/" h)))
              svg  (svg-of body)]
          (testing (str ind)
            (is (false? (v/believed? kb h)))
            (is (str/includes? body "This sentex is not believed"))
            (is (= 3 (count (re-seq #"<g class=\"g-node" svg))))
            (is (str/includes? svg "g-rule g-blocked"))
            (is (str/includes? svg (str "(" bird " " ind ")")))
            (is (str/includes? body says))))))))

;; ---- hide derived, and the picture ---------------------------------------

(tu/deftest-kb hiding-derived-rows-leaves-the-concept-graph-as-drawn
  ;; `pic_sub` has a stated parent and a parent a forward rule concluded, and a stated
  ;; relation to `pic_mate` beside one a forward rule concluded.  "hide derived" selects
  ;; the rows the page lists and the picture is the same markup either way.
  (tu/with-terms [marksKind toldRel concludedRel pic_sub pic_told pic_concluded pic_mate
                  CxHidePic]
    (v/assert-rule kb [(list marksKind '?t)] (list 'genl '?t pic_concluded) CxHidePic
                   {:direction :forward})
    (v/assert-rule kb [(list toldRel '?x '?y)] (list concludedRel '?x '?y) CxHidePic
                   {:direction :forward})
    (v/assert kb (list 'genl pic_sub pic_told) CxHidePic)
    (v/assert kb (list marksKind pic_sub) CxHidePic)
    (v/assert kb (list toldRel pic_sub pic_mate) CxHidePic)
    (let [genls  (v/sentexes-matching kb (list 'genl pic_sub pic_concluded) '?ctx)
          rels   (v/sentexes-matching kb (list concludedRel pic_sub pic_mate) '?ctx)
          shown  (:body (GET "/term" (str "q=" pic_sub "&derived=show")))
          hid    (:body (GET "/term" (str "q=" pic_sub "&derived=hide")))
          labels (map second (re-seq #"class=\"g-edge-label\"[^>]*>([^<]*)<" (svg-of hid)))]
      (is (= 1 (count genls)) "the genl rule fired once")
      (is (nil? (:strength (first genls))) "and its conclusion is a derived record")
      (is (= 1 (count rels)) "the relation rule fired once")
      (is (nil? (:strength (first rels))) "and its conclusion is a derived record")
      (testing "the switch hides the derived rows"
        (is (pos? (derived-badges shown)))
        (is (zero? (derived-badges hid))))
      (testing "and the picture is the same with the switch on or off"
        (is (some? (svg-of hid)))
        (is (= (svg-of shown) (svg-of hid))))
      (testing "with the derived parent and the derived relation edge drawn"
        (is (contains? (drawn-terms (svg-of hid)) (str pic_concluded)))
        (is (= 1 (count labels)))
        (is (str/includes? (first labels) (str concludedRel)))))))

(tu/deftest-kb a-sentex-circle-is-coloured-by-what-the-sentex-is
  ;; the class that carries the colour is the assertion; the glyph class beside it is
  ;; `the-badge-class-names-the-family-the-fill-and-the-mark`'s.  Negation outranks
  ;; strength: a reader who misses a `not` has the sentex backwards
  (tu/with-terms [likes TmpL TmpM CxCircle]
    (v/assert kb (list likes TmpL TmpM) CxCircle {:strength :monotonic})
    (v/assert kb (list likes TmpM TmpL) CxCircle)
    (v/assert kb (list 'not (list likes TmpL TmpL)) CxCircle {:strength :monotonic})
    (let [body (:body (GET "/term" (str "q=" TmpL)))]
      (is (re-find #"class=\"badge badge-monotonic\b" body) "known true is white")
      (is (re-find #"class=\"badge badge-default\b" body) "a default is yellow")
      (is (re-find #"class=\"badge badge-neg\b" body)
          "and a negation is red whatever its strength")
      (is (not (re-find #"badge-fact|badge-rule" body))
          "the kind/origin classes the glyph needed are gone"))))

(tu/deftest-kb a-derived-fact-is-a-green-ring-and-an-inert-rule-is-unlit
  (tu/with-terms [aR cR TmpR CxRing]
    (v/assert-rule kb [(list aR '?x)] (list cR '?x) CxRing {:direction :forward})
    (v/assert kb (list aR TmpR) CxRing)
    (let [body (:body (GET "/term" (str "q=" TmpR)))]
      (is (re-find #"class=\"badge badge-derived [^\"]*badge-open\"" body)
          "what the engine worked out is green, and a ring rather than a fill"))
    (let [h (v/assert-rule kb [(list cR '?x)] (list aR '?x) CxRing {:direction :inert})]
      (is (re-find #"class=\"badge badge-inert\b" (:body (GET (str "/sentex/" h))))
          "a rule that chains in neither direction carries the one circle with no hue"))))

(tu/deftest-kb a-rule-circle-is-coloured-by-the-direction-it-runs
  (tu/with-terms [aQ cQ CxDir]
    (let [fwd (v/assert-rule kb [(list aQ '?x)] (list cQ '?x) CxDir
                             {:direction :forward-only})
          bwd (v/assert-rule kb [(list cQ '?x)] (list aQ '?x) CxDir
                             {:direction :backward})]
      (is (re-find #"class=\"badge badge-forward\b" (:body (GET (str "/sentex/" fwd))))
          "forward is blue")
      (is (re-find #"class=\"badge badge-backward\b" (:body (GET (str "/sentex/" bwd))))
          "backward is purple"))))

(deftest a-picture-that-cannot-be-drawn-costs-only-the-picture
  ;; this is the one part of the page that does arithmetic on KB-derived numbers, so it is
  ;; wrapped — a term page that 500s because its graph could not be drawn would be strictly
  ;; worse than the page without one
  (with-redefs [svg/scene (fn [& _] (throw (ex-info "boom" {})))]
    (let [r (GET "/term" "q=animal")]
      (is (= 200 (:status r)))
      (is (nil? (svg-of (:body r))))
      (is (re-find #"Sentexes by index" (:body r)))
      (is (re-find #"Argument position 1" (:body r))))))

;; ---- reified terms: the constant is never what a reader sees ------------
;;
;; A ground `(F a…)` under a `reifiable_function` is stored as an opaque `nat/` constant
;; (docs/nat.md).  It is term *identity*, not a name anybody wrote, so no page shows one:
;; every rendering is the expression it was minted from, with bold parens and the opening
;; one linking to the constant's page.  These drive real minting through `assert` rather
;; than hand-writing a `nat/` symbol, so what is asserted is what the engine stores.

(defn- with-nat-kb
  "Run `f` with a reifiable function declared and `body` asserted, and answer what it
  returns.  Everything minted is a premise the neutral fixture retracts."
  [kb f]
  (tu/with-terms [FruitFn BestTreeIn AppleTree Orchard1 fruit colorOf CxNat]
    (v/assert kb (list 'reifiable_function FruitFn) 'CxUniverse {:chain? false})
    (v/assert kb (list 'reifiable_function BestTreeIn) 'CxUniverse {:chain? false})
    (v/assert kb (list 'result FruitFn fruit) 'CxUniverse {:chain? false})
    (let [h (v/assert kb (list colorOf (list FruitFn AppleTree) 'Red) CxNat {:chain? false})
          n (v/assert kb (list colorOf (list FruitFn (list BestTreeIn Orchard1)) 'Green)
                      CxNat {:chain? false})]
      (f {:k (second (:sentence (v/sentex kb h)))
          :outer (second (:sentence (v/sentex kb n)))
          :handle h :nested n
          :FruitFn FruitFn :BestTreeIn BestTreeIn :AppleTree AppleTree
          :Orchard1 Orchard1 :fruit fruit :colorOf colorOf :ctx CxNat}))))

(defn- visible-nats
  "Every reified constant a reader can actually *see* in `body` — the raw text with the
  attributes a machine reads back stripped out.  A constant legitimately appears in the
  `href` of the link to its own page and in a hidden form value a page posts back;
  anywhere else is the leak these tests exist to catch.

  The pattern is the scheme-tagged shape the mint names by content (`nat/a` + a base62
  payload; `nat/nat-scheme-tag`), not a bare `nat/`, which a search page's own
  `matching /nat/` heading would answer to."
  [body]
  (re-seq #"nat/a[0-9A-Za-z]" (str/replace body #"(href|value)=\"[^\"]*\"" "")))

(defn- linked-nats
  "The distinct reified constants `body` links to — how many the page actually rendered,
  as against how many times it rendered one."
  [body]
  (set (map second (re-seq #"/term\?q=nat%2F(a[0-9A-Za-z]+)" body))))

(tu/deftest-kb a-reified-term-reads-as-the-expression-it-denotes
  (with-nat-kb kb
    (fn [{:keys [k colorOf FruitFn AppleTree]}]
      (let [body (:body (GET "/term" (str "q=" colorOf)))]
        (testing "the expression is what the sentence says, and the constant is nowhere in it"
          (is (re-find (re-pattern (str ">" FruitFn "</a> <a[^>]*>" AppleTree "</a>")) body))
          (is (empty? (visible-nats body))))
        (testing "bold parens are the notation, and the first one links to the reified term"
          (is (re-find (re-pattern (str "<a class=\"nat-paren\" href=\"/term\\?q=nat%2F"
                                        (name k) "\"[^>]*>\\(</a>"))
                       body))
          (is (re-find #"<span class=\"nat-paren\">\)</span>" body)))
        (testing "each term inside it is separately linked, so the expression is navigable"
          (is (re-find (re-pattern (str "href=\"/term\\?q=" FruitFn "\"")) body))
          (is (re-find (re-pattern (str "href=\"/term\\?q=" AppleTree "\"")) body)))))))

(tu/deftest-kb a-nested-reified-term-nests-and-every-level-is-addressable
  (with-nat-kb kb
    (fn [{:keys [outer colorOf BestTreeIn Orchard1]}]
      (let [body  (:body (GET "/term" (str "q=" colorOf)))
            inner (second (v/term-expression kb outer))]
        (is (v/reified-term? inner) "the outer expression holds the inner constant, one hop")
        (testing "the inner NAT is drawn inside the outer one, not flattened away"
          (is (re-find (re-pattern (str "nat-paren\" href=\"/term\\?q=nat%2F" (name outer)
                                        "\"[^>]*>\\(</a>[^!]{0,200}nat-paren\" href=\"/term\\?q=nat%2F"
                                        (name inner) "\""))
                       body)))
        (testing "and both levels are links, so either reified term can be opened"
          (is (re-find (re-pattern (str "q=" BestTreeIn "\"")) body))
          (is (re-find (re-pattern (str "q=" Orchard1 "\"")) body)))
        (is (empty? (visible-nats body)))))))

(tu/deftest-kb the-reified-terms-own-page-is-about-the-expression
  (with-nat-kb kb
    (fn [{:keys [k FruitFn AppleTree]}]
      (let [body (:body (GET "/term" (str "q=" (java.net.URLEncoder/encode (str k) "UTF-8"))))
            expr (str "(" FruitFn " " AppleTree ")")]
        (is (= 200 (:status (GET "/term" (str "q=" (java.net.URLEncoder/encode (str k) "UTF-8"))))))
        (testing "the tab, the heading and the index keys all name the expression"
          (is (str/includes? body (str "<title>vaelii · term " expr "</title>")))
          (is (str/includes? body (str "[:argument-slot 1 " expr "]"))))
        (testing "so does the picture — its label and the description a screen reader gets"
          (is (str/includes? (svg-of body) (str "<title>" expr "</title>")))
          (is (str/includes? body (str "concept graph for " expr))))
        (testing "and the assert form opens on the expression, which is what re-reifies"
          ;; a textarea is content on its way *back in*: `assert` resolves the ground NAT to
          ;; the constant already minted, where a hand-typed constant would be a reader
          ;; writing about an opaque identity
          (is (str/includes? (:body (GET "/assert" (str "q=" (java.net.URLEncoder/encode (str k) "UTF-8"))))
                             (str "( " expr ")"))))
        (is (empty? (visible-nats body)))))))

(tu/deftest-kb no-page-shows-a-reified-constant
  (with-nat-kb kb
    (fn [{:keys [k handle colorOf fruit ctx]}]
      (let [enc (java.net.URLEncoder/encode (str k) "UTF-8")]
        (doseq [[uri qs] [["/" nil] ["/stats" nil] ["/find" "q=nat"]
                          ["/term" (str "q=" enc)] ["/term" (str "q=" colorOf)]
                          ["/term" (str "q=" fruit)] ["/term" (str "q=" ctx)]
                          [(str "/sentex/" handle) nil] [(str "/why/" handle) nil]
                          ["/assert" (str "q=" enc)]
                          ["/levels" (str "q=" (java.net.URLEncoder/encode
                                                (str "(" colorOf " ?x Red)") "UTF-8")
                                          "&ctx=" ctx)]]]
          (let [r (GET uri qs)]
            (is (= 200 (:status r)) uri)
            (is (empty? (visible-nats (:body r))) (str uri " leaked a reified constant"))))))))

(tu/deftest-kb one-read-per-reified-term-however-often-it-is-rendered
  ;; The map is `(natFormula K ?e)`, one probe per constant — there is no batched read for
  ;; it — so the per-request cache is the whole budget.  A page listing a reified NAT in a dozen
  ;; rows must not be a dozen round-trips under `--attach`.
  (with-nat-kb kb
    (fn [{:keys [k colorOf ctx]}]
      (dotimes [i 12] (v/assert kb (list colorOf k (symbol (str "Shade" i))) ctx {:chain? false}))
      (let [counts (read-counts #(GET "/term" (str "q=" colorOf)))
            body   (:body (GET "/term" (str "q=" colorOf)))]
        (is (< 12 (count (re-seq #"class=\"nat\"" body))) "the constant is rendered many times")
        (is (= (count (linked-nats body)) (get counts 'term-expression))
            "and read once per *distinct* constant on the page, not once per render")
        (is (every? (set facade-read-ops) (keys counts))
            "through the daemon's own allowlist, so --attach renders the same")))))

;; What is stored need not be what `assert` would admit (docs/web.md): a dump restores
;; whatever it holds, so the display cannot assume a constant has a believed expression
;; or that the map is acyclic.  Both are injected at the access facade, since by
;; construction no `assert` produces them.

(tu/deftest-kb a-constant-with-no-believed-expression-still-is-not-spelled-out
  (with-nat-kb kb
    (fn [{:keys [colorOf]}]
      (with-redefs [acc/term-expression (fn [& _] nil)]
        (let [body (:body (GET "/term" (str "q=" colorOf)))]
          (is (= 200 (:status (GET "/term" (str "q=" colorOf)))))
          (is (re-find #"<span class=\"muted\" title=\"no believed expression[^\"]*\">…</span>" body)
              "it says it cannot say, rather than falling back to the raw symbol")
          (is (empty? (visible-nats body))))))))

(tu/deftest-kb a-self-referential-map-costs-the-expansion-and-not-the-page
  (with-nat-kb kb
    (fn [{:keys [k colorOf FruitFn]}]
      ;; `(natFormula K (FruitFn K))` — the write path cannot build it (inner NATs mint
      ;; first), a restored dump can, and an unguarded walk over it is a stack overflow
      (with-redefs [acc/term-expression (fn [_ t] (when (= t k) (list FruitFn k)))]
        (let [r (GET "/term" (str "q=" colorOf))]
          (is (= 200 (:status r)))
          (is (re-find #"class=\"nat\"" (:body r)) "the expansion is drawn as far as it goes")
          (is (empty? (visible-nats (:body r)))))))))

(tu/deftest-kb sentex-page-shows-a-believed-sentex-as-in
  (let [bob (v/handle-of kb '(parentOf Tom Bob) 'CxNaturalWorld)
        r   (GET (str "/sentex/" bob))]
    (is (re-find #"tag-in" (:body r)))))                  ; the IN belief pill

(tu/deftest-kb sentex-page-lists-the-metas-naming-it-and-its-provenance
  (tu/with-terms [sourcedFrom Wiki Fido dog CxMeta]
    (let [h    (v/assert kb (list dog Fido) CxMeta)
          mh   (v/assert kb (list sourcedFrom (v/sentex-handle h) Wiki) CxMeta)]
      (v/add-provenance kb h {:source "imported-feed"})
      (let [body (:body (GET (str "/sentex/" h)))]
        (is (re-find (re-pattern (str "(?s)Metas naming it.*?data-h=\"" mh "\".*?Provenance")) body))
        (is (re-find #"(?s)<dt>:source</dt><dd>&quot;imported-feed&quot;</dd>" body))
        (is (re-find #"<dt>:created</dt><dd>\d{4}-\d\d-\d\d \d\d:\d\d</dd>" body)))
      (testing "a sentex nothing names and nothing annotates says so"
        (is (re-find #"(?s)Metas naming it.*?none.*?Provenance"
                     (:body (GET (str "/sentex/" mh)))))))))

(tu/deftest-kb sentex-page-shows-a-superseded-spelling
  (tu/with-terms [bornIn Chicago CxName]
    (tu/with-terms [Pref Dep]
      (let [h (v/assert kb (list bornIn Dep Chicago) CxName)]
        (v/assert kb (list 'rewriteOf Pref Dep) CxName)
        (is (false? (v/believed? kb h)) "the deprecated spelling is stored but not believed")
        (let [r (GET (str "/sentex/" h))]
          (is (= 200 (:status r)))
          (is (re-find #"tag-superseded" (:body r)))      ; the belief pill
          (is (re-find #"Superseded" (:body r)))          ; the why-not detail block
          (is (re-find #"restated under its class representative" (:body r))))))))

(tu/deftest-kb the-sentex-page-reads-a-rule-circle-by-how-the-rule-runs
  (doseq [[wrap hue word]
          [[#(list 'set/forwardRule %)                     "badge-both"       "Rule, both ways"]
           [#(list 'set/forwardOnlyRule %)                 "badge-forward"    "Forward rule"]
           [#(list 'set/backwardRule %)                    "badge-backward"   "Backward rule"]
           [#(list 'set/assumptionRule %)                  "badge-choice"     "Choice rule"]
           [#(list 'set/hardConstraint %)                  "badge-constraint" "Constraint rule"]
           [#(list 'set/inertRule (list 'set/solveRule %)) "badge-solve"      "Solve rule"]
           [#(list 'set/inertRule %)                       "badge-inert"      "Inert rule"]]]
    (tu/with-terms [cand pick]
      (let [h    (v/assert kb (wrap (list 'implies (list cand '?s) (list pick '?s))) 'CxUniverse)
            body (:body (GET (str "/sentex/" h)))]
        (is (re-find (re-pattern (str "class=\"badge " hue)) body) word)
        (is (re-find (re-pattern (str "<b>" word "</b>")) body))))))

(tu/deftest-kb the-sentex-page-reads-a-fact-circle
  (tu/with-terms [flies airborne Tweety Polly]
    (v/assert-rule kb [(list flies '?x)] (list airborne '?x) 'CxUniverse {:direction :forward})
    (let [default  (v/assert kb (list flies Tweety) 'CxUniverse {:strength :default})
          known    (v/assert kb (list flies Polly) 'CxUniverse {:strength :monotonic})
          derived  (v/handle-of kb (list airborne Tweety) 'CxUniverse)
          negative (v/assert kb (list 'not (list airborne Polly)) 'CxUniverse {:strength :default})
          page     #(:body (GET (str "/sentex/" %)))]
      (is (re-find #"<b>Default premise</b>" (page default)))
      (is (re-find #"Filled: asserted, at strength default" (page default)))
      (is (re-find #"Full colour: believed" (page default)))
      (is (re-find #"<b>Monotonic premise</b>" (page known)))
      (is (re-find #"<b>Derived</b>" (page derived)))
      (is (re-find #"Ring: derived" (page derived)))
      (is (re-find #"<b>Negative default premise</b>" (page negative))))))

(tu/deftest-kb an-out-sentex-is-dimmed-and-offers-no-proof-of-belief
  (tu/with-terms [flies Tweety CxNest]
    (let [h (v/assert kb (list flies Tweety) CxNest {:strength :default})]
      (v/assert kb (list 'not (list flies Tweety)) CxNest {:strength :monotonic})
      (let [body (:body (GET (str "/sentex/" h)))]
        (is (re-find #"Dimmed: stored and not believed" body))
        (is (not (re-find #"Why is this believed" body)))))))

(tu/deftest-kb the-sentex-page-says-why-an-inert-rule-is-inert
  (let [rules (filterv #(and (:antecedent %) (empty? (:engines %)))
                       (v/sentexes-in-context kb 'CxUniverse))
        page  #(:body (GET (str "/sentex/" (:id %))))]
    (testing "a mint rule names the declarations the engine computes"
      (let [s (first (filter v/mint-rule-kind rules))]
        (is (re-find (re-pattern (str "<code>" (v/mint-rule-kind s) "</code> declarations"))
                     (page s)))))
    (testing "a derived one names its generator and the note on the generator's mapping"
      (let [body (page (first (remove :strength rules)))]
        (is (re-find #"concluded it inside" body))
        (is (re-find #"The rule each fact generates is inert" body)))))
  (tu/with-terms [cand pick]
    (let [h (v/assert kb (list 'set/inertRule (list 'implies (list cand '?s) (list pick '?s)))
                      'CxUniverse)]
      (is (re-find #"written inside" (:body (GET (str "/sentex/" h)))))
      (is (re-find #"says why\." (:body (GET (str "/sentex/" h)))))
      (v/assert kb (list 'implementationNote pick "Kept for readers.") 'CxUniverse)
      (is (re-find #"Kept for readers" (:body (GET (str "/sentex/" h)))))
      (is (not (re-find #"says why\." (:body (GET (str "/sentex/" h)))))))))

(defn- shipped-inert-rules
  [kb]
  (filterv #(and (:antecedent %) (empty? (:engines %))) (v/sentexes-in-context kb 'CxUniverse)))

(tu/deftest-kb ^:red the-sentex-page-gives-every-shipped-inert-rule-its-reason
  (is (= [] (filterv #(re-find #"says why\." (:body (GET (str "/sentex/" (:id %)))))
                     (shipped-inert-rules kb)))
      "red until the page reads a note on an antecedent's functor too: vaelii#376"))

(tu/deftest-kb every-shipped-inert-rule-has-an-implementation-note-on-a-functor-it-names
  (let [gens   (fn [s] (keep #(when (integer? (:informant %)) (v/sentex kb (:informant %)))
                             (v/supporting-justifications kb (:id s))))
        noted? (fn [s] (some #(seq (v/sentexes-matching kb (list 'implementationNote % '?text) '?ctx))
                             (distinct (filter #(and (symbol? %) (not= :variable (v/term-role %)))
                                               (cons (first (:consequent s))
                                                     (map first (mapcat :antecedent (cons s (gens s)))))))))]
    (is (< 10 (count (shipped-inert-rules kb))) "the starter ships inert rules")
    (is (= [] (mapv (juxt :antecedent :consequent)
                    (remove #(or (v/mint-rule-kind %) (noted? %)) (shipped-inert-rules kb)))))))

(tu/deftest-kb the-sentex-page-names-what-withdrew-a-conclusion
  (tu/with-terms [flies airborne Tweety CxBird]
    (v/assert kb (list flies Tweety) CxBird {:strength :default})
    (v/assert-rule kb [(list flies '?x)] (list airborne '?x) CxBird {:direction :forward})
    (let [concluded (v/handle-of kb (list airborne Tweety) CxBird)
          fact      (v/handle-of kb (list flies Tweety) CxBird)]
      (v/assert kb (list 'not (list flies Tweety)) CxBird {:strength :monotonic})
      (let [body (:body (GET (str "/sentex/" concluded)))]
        (is (re-find #"<b>Withdrawn</b>" body))
        (is (re-find (re-pattern (str "hidden: .{0,60}badge-link\" href=\"/sentex/" fact "\""))
                     body))))))

(tu/deftest-kb the-sentex-page-names-the-firing-a-forced-conclusion-rests-on
  (tu/with-terms [trigger_kind madeRel speciesRel]
    (v/assert kb (list 'set/forwardRule
                       (list 'implies (list trigger_kind '?s) (list 'negates '?s madeRel)))
              'CxUniverse)
    (v/assert kb (list trigger_kind speciesRel) 'CxUniverse)
    (let [h    (v/handle-of kb (list 'negates speciesRel madeRel) 'CxUniverse)
          body (:body (GET (str "/sentex/" h)))]
      (is (re-find #"<b>Forced conclusion</b>" body))
      (is (re-find #"forced_monotonic_predicate" body))
      (is (re-find (re-pattern (str trigger_kind)) body)))))

(tu/deftest-kb the-sentex-page-says-a-held-rule-reaches-no-respelling
  (tu/with-terms [FruitFn fruitOf ripe Ann favoriteFood CxSide]
    (v/assert kb (list 'genlCx CxSide 'CxUniverse) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'reifiable_function FruitFn) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'functionCorrespondingPredicate FruitFn fruitOf 2) CxSide)
    (let [h (v/assert kb (list 'set/forwardRule
                               (list 'implies (list favoriteFood Ann (list FruitFn '?t))
                                     (list ripe '?t)))
                      'CxUniverse)]
      (is (= :inert (:reason (v/why-not kb h))))
      (is (re-find #"respells in no context it reaches" (:body (GET (str "/sentex/" h))))))))

(tu/deftest-kb sentex-page-shows-a-defeated-default
  (tu/with-terms [flies Tweety CxNest]
    (let [pos (v/assert kb (list flies Tweety) CxNest {:strength :default})]
      (v/assert kb (list 'not (list flies Tweety)) CxNest {:strength :monotonic})
      (is (false? (v/believed? kb pos)) "the default loses to the monotonic negation")
      (let [r (GET (str "/sentex/" pos))]
        (is (re-find #"tag-defeated" (:body r)))
        (is (re-find #"Defeated" (:body r)))
        (is (re-find #"contradicted by" (:body r)))))))

(tu/deftest-kb a-sentence-dims-by-its-own-belief-in-a-row-and-inside-a-meta-sentex
  (tu/with-terms [flies Tweety Polly CxNest]
    (let [out  (v/assert kb (list flies Tweety) CxNest {:strength :default})
          in   (v/assert kb (list flies Polly) CxNest)
          _    (v/assert kb (list 'not (list flies Tweety)) CxNest {:strength :monotonic})
          body (:body (GET "/term" (str "q=" flies)))
          row  #(re-find (re-pattern (str "(?s)<li[^>]*data-h=\"" % "\"[^>]*>.*?</li>")) body)
          meta #(str (#'web/render-form (web/render-env kb {}) (list 'except (list 'sentexHandle %))))]
      (is (re-find #"class=\"sx-out\"" (str (row out))))
      (is (re-find #"class=\"sx-in\"" (str (row in))))
      (is (not (re-find #"sx-out" (str (row in)))))
      (testing "a nested sentence carries its own class, which resets the outer one's --lit"
        (is (re-find #"\"sx-out\"" (meta out)))
        (is (re-find #"\"sx-in\"" (meta in)))))))

(tu/deftest-kb the-sentex-page-of-a-defeated-denial-of-a-forced-monotonic-literal-names-the-literal
  (tu/with-terms [likesRel scornsRel]
    (let [s    (list 'negates likesRel scornsRel)
          h    (v/assert kb s 'CxUniverse)
          d    (v/assert kb (list 'not s) 'CxUniverse {:strength :monotonic})
          body (:body (GET (str "/sentex/" d)))]
      (is (re-find (re-pattern (str "(?s)Defeated.*?contradicted by .*?/sentex/" h "\"")) body))
      (testing "the badge stands before the sentence, not in the heading"
        (is (re-find #"<h2[^>]*>Sentex <span class=\"muted\">#" body))
        (is (re-find (re-pattern (str "(?s)<p class=\"sx-item\"><a class=\"badge-link\" href=\"/sentex/" d "\""))
                     body))))))

(tu/deftest-kb a-ground-compound-term-opens-with-a-link-to-its-term-page
  (tu/with-terms [likes Ann]
    (let [env (web/render-env kb {})
          html #(str (#'web/render-form env %))]
      (is (str/includes? (html (list likes Ann '(FruitFn Apple)))
                         (str "[:a {:class \"struct-paren\", :href \"/term?q="
                              (#'web/url-enc (pr-str '(FruitFn Apple))) "\"")))
      (is (str/includes? (html (list likes Ann '(FruitFn Apple)))
                         "[:span {:class \"struct-paren\"} \")\"]")
          "both parens take the structural NAT's colour, not a depth colour")
      (is (not (re-find #":href \"/term\?q=%28FruitFn" (html (list likes Ann '(FruitFn ?x)))))
          "an open compound is not a term with a page")
      (is (not (re-find #"\[:a \{:class \"rb1\"" (html (list likes Ann '(FruitFn Apple)))))
          "a literal's own paren is not a link"))))

(tu/deftest-kb the-history-draws-each-literal-by-handle-in-the-order-given
  (tu/with-terms [likes Ann Bob]
    (let [a    (v/assert kb (list likes Ann Bob) 'CxUniverse)
          b    (v/assert kb (list likes Bob Ann) 'CxUniverse)
          body (:body (GET "/history/sentexes" (str "handles=" b "," a)))]
      (is (re-find (re-pattern (str "(?s)badge-link\" href=\"/sentex/" b "\".*badge-link\" href=\"/sentex/" a "\""))
                   body))
      (is (re-find (re-pattern (str "data-href=\"/sentex/" a "\"")) body) "with its remove button")
      (is (= "" (:body (GET "/history/sentexes" "handles=12,x"))) "a list that does not read"))))

(tu/deftest-kb the-history-draws-a-rule-as-a-row-of-the-rule-kind
  (tu/with-terms [likes trusts Ann Bob]
    (let [l    (v/assert kb (list likes Ann Bob) 'CxUniverse)
          r    (v/assert kb (list 'set/forwardRule
                                  (list 'implies (list likes '?a '?b) (list trusts '?a '?b)))
                         'CxUniverse)
          body (:body (GET "/history/sentexes" (str "handles=" l "," r)))]
      (is (= 2 (count (re-seq #"sx-item sx-clip history-item" body))))
      (is (re-find (re-pattern (str "data-href=\"/sentex/" l "\" data-kind=\"literal\"")) body))
      (is (re-find (re-pattern (str "data-href=\"/sentex/" r "\" data-kind=\"rule\"")) body)))))

(deftest the-core-predicate-rows-are-sentex-rows-with-the-whole-comment-as-a-title
  (let [body (:body (GET "/front/rows" "section=predicates&offset=0"))]
    (is (= 50
           (count (re-seq #"<li class=\"sx-item sx-clip\" data-h=\"\d+\" title=\"" body))
           (count (re-seq #"class=\"badge-link\"" body))))))

(deftest the-legend-orders-the-terms-and-names-every-badge
  (let [body  (:body (GET "/"))
        terms (re-find #"(?s)<p class=\"legend\">Terms:.*?</p>" body)]
    (is (= ["unary predicate" "binary predicate" "ternary+ predicate" "connective" "context"
            "individual" "literal" "?variable"]
           (mapv second (re-seq #"<(?:a|span) class=\"[^\"]+\">([^<]+)<" terms))))
    (doseq [hue ["forward" "backward" "both" "inert" "choice" "constraint" "solve"]]
      (is (re-find (re-pattern (str "class=\"badge badge-" hue "\\b")) body) hue))))

(tu/deftest-kb a-justification-draws-its-rule-and-conclusion-with-their-circles
  (tu/with-terms [flies airborne Tweety]
    (let [r    (v/assert-rule kb [(list flies '?x)] (list airborne '?x) 'CxUniverse
                              {:direction :forward})
          _    (v/assert kb (list flies Tweety) 'CxUniverse)
          h    (v/handle-of kb (list airborne Tweety) 'CxUniverse)
          j    (:id (first (v/supporting-justifications kb h)))
          link #(re-pattern (str "badge-link\" href=\"/sentex/" % "\""))]
      (is (re-find (link r) (:body (GET (str "/sentex/" h)))) "the sentex page's via")
      (is (re-find #"via <span class=\"muted\">this sentex</span>" (:body (GET (str "/sentex/" r))))
          "a rule's own page names itself in words on each dependent")
      (is (re-find (link h) (:body (GET (str "/justification/" j)))) "its conclusion")
      (is (re-find (link r) (:body (GET (str "/why/" h)))) "the why tree's via"))))

(tu/deftest-kb the-badge-class-names-the-family-the-fill-and-the-mark
  (tu/with-terms [flies airborne Tweety Polly Robin CxNest]
    (let [badge (fn [h]
                  (some->> (GET (str "/sentex/" h))
                           :body
                           (re-find #"<a class=\"badge-link\"[^>]*><span class=\"([^\"]*)\"")
                           second))
          fact    (v/assert kb (list flies Tweety) CxNest {:strength :default})
          rule    (v/assert-rule kb [(list flies '?x)] (list airborne '?x) 'CxUniverse
                                 {:direction :both})
          meta    (v/assert kb (list 'except (list 'sentexHandle fact)) CxNest)
          neg     (v/assert kb (list 'not (list flies Polly)) CxNest {:strength :monotonic})
          _       (v/assert kb (list flies Robin) CxNest {:strength :monotonic})
          derived (v/handle-of kb (list airborne Robin) CxNest)]
      (is (str/includes? (badge fact) "badge-g-e100") "a fact is a solid circle")
      (is (str/includes? (badge derived) "badge-g-e101") "a derived fact is a ring circle")
      (is (str/includes? (badge neg) "badge-g-e106") "a negation is a barred circle")
      (is (str/includes? (badge rule) "badge-g-e10c") "a both-ways rule is a split square")
      (is (str/includes? (badge rule) "badge-split"))
      (is (str/includes? (badge meta) "badge-g-e104") "a meta-sentex is a solid diamond")
      (is (= "badge-g-e10f"
             (:class (#'web/badge-glyph {:antecedent 'a :engines #{:forward :backward}
                                         :effect :derive :defeasible true :strength nil})))
          "a derived defeasible both-ways rule is the ring split + dot"))))

(deftest the-document-carries-the-font-switch
  (is (re-find #"<html[^>]*data-font=\"vaelii\"" (:body (GET "/"))))
  (with-redefs [config/web-font (constantly :system)]
    (is (re-find #"<html[^>]*data-font=\"system\"" (:body (GET "/"))))))

(tu/deftest-kb the-history-keeps-only-what-the-active-kb-holds
  (tu/with-terms [likes Ann Bob]
    (let [a     (v/assert kb (list likes Ann Bob) 'CxUniverse)
          gone  999999999
          r     (GET "/history/known"
                  (str "t=" Ann "&t=NoSuchTermAnywhere&t=%28&handles=" a "," gone))
          known (json/parse-string (:body r))]
      (is (= "application/json" (get-in r [:headers "content-type"])))
      (is (true? (get known "complete")))
      (is (= [(str Ann)] (get known "terms"))
          "a term no stored sentex mentions, and a q that does not read, are left out")
      (is (= [a] (get known "handles")) "a handle naming no stored sentex is left out")
      (is (= {"complete" true "terms" [] "handles" []}
             (json/parse-string (:body (GET "/history/known" "handles=x"))))
          "nothing the request carries reads, so nothing is kept"))))

(tu/deftest-kb the-history-is-not-judged-against-a-kb-still-loading
  ;; a KB part-way through a load holds a prefix, so an entry it lacks may simply not
  ;; have arrived yet; one that has finished storing and lacks only belief holds them all
  (tu/with-terms [likes Ann Bob]
    (v/assert kb (list likes Ann Bob) 'CxUniverse)
    (let [ask #(json/parse-string (:body (GET "/history/known" "t=NoSuchTermAnywhere")))]
      (with-redefs [cat/active-caveat (constantly {:status :loading :belief? false})]
        (is (= {"complete" false} (ask)) "a load still running is not judged"))
      (with-redefs [cat/active-caveat (constantly {:status :stopped :belief? false})]
        (is (= {"complete" false} (ask)) "nor is one stopped part-way"))
      (with-redefs [cat/active-caveat (constantly {:status :done :belief? false})]
        (is (= {"complete" true "terms" [] "handles" []} (ask))
            "a KB that has stored everything is judged, belief or not")))))

(tu/deftest-kb an-inert-tuple-a-separation-caused-names-the-separation-on-the-sentex-and-term-pages
  ;; `(disjoint gladdenOf saddenOf)` mints `(genl gladdenOf feeling)` through
  ;; `(genlArg disjoint 1 feeling)`, which also entails `(unary_predicate feeling)`, and
  ;; that length then holds the tuple inert.  The mint is the entailing reading's, so the
  ;; test forces it: under the constraint-only reading the tuple stays believed and no
  ;; page names the separation.
  (tu/with-entailing
    (tu/with-terms [gladdenOf saddenOf feeling Cal Dee]
      (v/assert kb (list 'genlArg 'disjoint 1 feeling) 'CxUniverse)
      (let [fact (v/assert kb (list gladdenOf Cal Dee) 'CxUniverse)
            sep  (v/assert kb (list 'disjoint gladdenOf saddenOf) 'CxUniverse)
            ref  (re-pattern (str "through .*?/sentex/" sep "\\b"))]
        (is (false? (v/believed? kb fact)))
        (is (re-find #"bound through" (:body (GET (str "/sentex/" fact)))))
        (is (re-find ref (:body (GET (str "/sentex/" fact)))))
        (is (re-find ref (:body (GET "/term" (str "q=" gladdenOf)))))))))

(deftest levels-page-without-a-goal-documents-the-stack
  (let [r (GET "/levels")]
    (is (= 200 (:status r)))
    (testing "every level is named, with what it adds"
      (doseq [nm ["raw" "extent" "local" "visible" "typed" "closed" "solved" "proved"]]
        (is (re-find (re-pattern nm) (:body r)))))
    (testing "and there is a box to enter a goal"
      (is (re-find #"<form" (:body r))))))

(deftest levels-page-traces-a-goal-through-the-stack
  (let [r (GET "/levels" "q=(animal%20%3Fx)&ctx=CxNaturalWorld")]
    (is (= 200 (:status r)))
    (testing "the goal and the level that answers it are reported"
      (is (re-find #"Answered at level" (:body r)))
      (is (re-find #"typed" (:body r))))                ; the genl spec walk answers it
    (testing "an answer from the starter's animals is listed"
      (is (re-find #"Sam" (:body r))))                  ; (eagle Sam), reached via genl
    (testing "the levels below it report nothing"
      (is (re-find #"nothing" (:body r))))))

(deftest levels-page-survives-a-malformed-goal
  (testing "an unparseable goal is a 400 naming the parameter, not a 500 and not the
            empty form"
    (let [r (GET "/levels" "q=%28%28%28")]
      (is (= 400 (:status r)))
      (is (re-find #"The <code>q</code> parameter is not readable" (:body r)))))
  (testing "a goal that is a bare term is not run as a sentence"
    (let [r (GET "/levels" "q=dog")]
      (is (= 200 (:status r)))
      (is (re-find #"A goal is a sentence" (:body r))))))

(deftest a-query-context-on-the-levels-page-is-a-400-and-not-a-500
  ;; the page's own context box will send this: the levels read through entry points that do not
  ;; resolve a query context, so the engine refuses with `:unsupported-context` and nothing
  ;; below Jetty would make a page of it
  (doseq [ctx ["CxEverything" "CxInference" "CxNothing"]]
    (let [r (GET "/levels" (str "q=(animal%20%3Fx)&ctx=" ctx))]
      (is (= 400 (:status r)) (str ctx " is refused"))
      (testing "and the refusal names what was asked and the three that are not places"
        (is (str/includes? (:body r) ctx))
        (doseq [named ["CxEverything" "CxInference" "CxNothing"]]
          (is (str/includes? (:body r) named) (str ctx "'s page names " named))))))
  (testing "the continuation route refuses the same way, since it reads the same entry points"
    (is (= 400 (:status (GET "/levels/rows" "q=(animal%20%3Fx)&ctx=CxEverything&level=4")))))
  (testing "and a level the stack does not have is an empty page of rows, as an unreadable
            one is — the engine's `:bad-level` reached Jetty as a 500"
    (doseq [lvl ["8" "99" "-1"]]
      (let [r (GET "/levels/rows" (str "q=(animal%20%3Fx)&ctx=CxNaturalWorld&level=" lvl))]
        (is (= 200 (:status r)) lvl)
        (is (str/blank? (:body r)) lvl))))
  (testing "and a real context still renders"
    (let [r (GET "/levels" "q=(animal%20%3Fx)&ctx=CxNaturalWorld")]
      (is (= 200 (:status r)))
      (is (re-find #"Lookup-to-query stack" (:body r))))))

(tu/deftest-kb sentex-page-links-into-the-stack
  (let [bob (v/handle-of kb '(parentOf Tom Bob) 'CxNaturalWorld)
        r   (GET (str "/sentex/" bob))]
    (is (= 200 (:status r)))
    (is (re-find #"Trace through the stack" (:body r)))
    (is (re-find #"/levels\?q=" (:body r)))))

(tu/deftest-kb sentex-page-shows-supports-and-dependents
  (let [gp (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld)
        r  (GET (str "/sentex/" gp))]
    (is (= 200 (:status r)))
    (is (re-find #"grandparentOf" (:body r)))
    (is (re-find #"Supported by" (:body r)))
    (is (re-find #"justification #" (:body r))))            ; it was derived
  (testing "a premise fact shows its dependents"
    (let [bob (v/handle-of kb '(parentOf Tom Bob) 'CxNaturalWorld)
          r   (GET (str "/sentex/" bob))]
      (is (re-find #"premise" (:body r)))
      (is (re-find #"Dependents" (:body r))))))

(tu/deftest-kb a-rule-renders-with-the-authors-variable-names
  ;; rules are stored with canonical variables (?var0, …); the page restores the
  ;; author's names from the sentex :varmap so it reads as it was written.
  (let [[rule & more] (filter #(and (:antecedent %) (= 'CxKinship (:context %))
                                    (= 'grandparentOf (first (:consequent %))))
                              (v/find-sentexes kb 'grandparentOf))
        r             (GET (str "/sentex/" (:id rule)))]
    (is (nil? more) "one grandparentOf rule, so reading it is not a choice between several")
    (is (some? rule) "the starter's grandparentOf rule is stored")
    (is (= 200 (:status r)))
    (testing "the canonical names are not what the reader sees"
      (is (not (re-find #"\?var0" (:body r)))))
    (testing "the author's names are"
      (is (re-find #"\?x" (:body r))))))

(tu/deftest-kb justification-page-shows-supports-and-conclusion
  (let [gp  (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld)
        ded (first (v/supporting-justifications kb gp))
        r   (GET (str "/justification/" (:id ded)))]
    (is (= 200 (:status r)))
    (is (re-find #"Supports" (:body r)))
    (is (re-find #"parentOf" (:body r)))                ; its arguments
    (is (re-find #"grandparentOf" (:body r)))))         ; its conclusion

;; ---- reading a KB that is not finished ----------------------------------
;;
;; The banner is the only element that tells a reader the KB is unfinished, so what is
;; under test is that it reaches *every* page — it rides `#main`, which is what both a
;; document and a navigation fragment carry — and that it stays away when there is
;; nothing to say.

(deftest a-provisional-kb-says-so-at-the-top-of-every-page
  ;; a KB reopened over stores it already filled: every record and index entry present,
  ;; a fresh and empty TMS.  What a `:store` opened without `:recover?` is, and the
  ;; dangerous shape — `:ready`, so nothing about its status hints that every query
  ;; comes back empty.
  (let [spaces {:backend :memory :space 62 :recover? false}
        built  (v/open-kb spaces)]
    (try
      (v/assert built '(dog Muffet) 'CxUniverse {})
      (let [reopened (v/open-kb spaces)]
        (cat/register! "wt-beliefless" "Reopened without recover" reopened)
        (is (cat/activate "wt-beliefless"))
        (let [app  (web/app (cat/holder reopened))
              body (:body (app {:request-method :get :uri "/stats"}))]
          (is (str/includes? body "kb-caveat-"))
          (is (str/includes? body "Belief and the taxonomy are not built"))
          (testing "a navigation fragment carries it too — it rides #main, not the chrome"
            (is (str/includes? (:body (app {:request-method :get :uri "/term"
                                            :query-string "q=dog" :headers htmx}))
                               "kb-caveat-")))
          (testing "and it has its own endpoint, which is how the strip refreshes itself"
            (is (str/includes? (:body (app {:request-method :get :uri "/kbs/banner"}))
                               "Belief and the taxonomy are not built")))))
      (finally
        (cat/reset-registry!)
        (v/clear! built)))))

(deftest a-kb-still-loading-can-be-read-but-not-written
  ;; the load is far too big to finish and is cancelled the moment the assertions are
  ;; made — the unfinished state is the whole point, so waiting for it would be waiting
  ;; for the one thing that must not happen
  (let [key (cat/load-source "generated"
                             {:types 500 :individuals 20000 :facts 500000 :rules 200})
        got (loop [n 0]
              (cond (:kb (cat/entry key)) (:kb (cat/entry key))
                    (> n 3000)            nil
                    :else                 (do (Thread/sleep 10) (recur (inc n)))))]
    (try
      (is (some? got))
      (is (cat/activate key))
      (let [app  (web/app (cat/holder got))
            post (fn [uri params]
                   (app {:request-method :post :uri uri :scheme :http :params params
                         :headers {"host" "x" "origin" "http://x"}}))]
        (testing "reads are open — that is the point of activating it"
          (is (= 200 (:status (app {:request-method :get :uri "/stats"})))))
        (testing "and the banner says both what it is and what it costs"
          (let [body (:body (app {:request-method :get :uri "/stats"}))]
            (is (str/includes? body "kb-caveat-running"))
            (is (str/includes? body "Writing is on hold"))))
        (testing "but a write is refused — a loader is already this process's one writer"
          (doseq [[uri params] [["/assert"  {"text" "(dog Rex)" "ctx" "CxUniverse"}]
                                ["/chain"   {}]
                                ["/retract" {"handles" "1"}]]]
            (let [r (post uri params)]
              (is (= 200 (:status r)) (str uri " answers a page, not a silent error status"))
              (is (str/includes? (:body r) "Nothing was written") (str uri " says so")))))
        (testing "cancelling stays reachable — it is the way out"
          (is (= 200 (:status (post "/kbs/unload" {"key" key}))))))
      (finally
        (cat/cancel! key)
        (let [deadline (+ (System/currentTimeMillis) (tu/load-budget-ms))]
          (while (and (cat/loading?) (< (System/currentTimeMillis) deadline))
            (Thread/sleep 20)))
        (cat/reset-registry!)))))

(tu/deftest-kb a-finished-kb-carries-no-banner-at-all [kb]
  (try
    (cat/register! "wt-ready" "Loaded and believed" kb)
    (is (cat/activate "wt-ready"))
    (let [body (:body ((web/app (cat/holder kb)) {:request-method :get :uri "/stats"}))]
      (is (not (str/includes? body "kb-caveat-")))
      (is (not (str/includes? body "Belief and the taxonomy are not built"))))
    (finally (cat/reset-registry!))))

(deftest the-stylesheet-is-a-real-file-served-from-resources
  (let [r (GET "/vaelii.css")]
    (is (= 200 (:status r)))
    (is (= "text/css; charset=utf-8" (get-in r [:headers "Content-Type"])))
    (testing "it is the file on the classpath, not a string in the namespace"
      (is (re-find #"t-context" (:body r)))
      (is (= (slurp (io/resource web/stylesheet-resource)) (:body r)))))
  (testing "pages link it instead of inlining a <style> block"
    (let [body (:body (GET "/"))]
      (is (re-find #"<link[^>]*vaelii\.css" body))
      (is (not (re-find #"<style" body))))))

(deftest a-wheel-over-the-concept-graph-scrolls-the-page
  ;; `overscroll-behavior: contain` on the graph's scroll box keeps every wheel turn inside
  ;; the box, so a pointer resting on the picture left the page standing still.  The
  ;; browser hands a wheel the box cannot use to the page only when the box leaves
  ;; `overscroll-behavior` at its default.
  (let [css  (slurp (io/resource web/stylesheet-resource))
        rule (re-find #"\.kb-graph-box\s*\{[^}]*\}" css)]
    (is rule "the stylesheet still styles the graph's box")
    (is (str/includes? rule "overflow: auto") "a wide graph still scrolls inside its box")
    (is (not (str/includes? rule "overscroll-behavior")))))

(deftest a-tall-graph-box-opens-at-the-viewport-height
  (let [css  (slurp (io/resource web/stylesheet-resource))
        rule (re-find #"\.kb-graph-box\s*\{[^}]*\}" css)]
    (is (str/includes? rule "max-height: calc(100vh - 7rem)")
        "the box opens at the viewport height below the sticky header")
    (is (not (str/includes? rule "28rem")))))

(deftest the-term-heading-sits-under-the-header-without-a-second-gap
  (let [css (slurp (io/resource web/stylesheet-resource))]
    (is (re-find #"\.term-head h2\s*\{[^}]*margin-top: 0" css))))

(deftest a-graph-node-shows-the-pointer-and-the-box-the-pan-hand
  (let [css (slurp (io/resource web/stylesheet-resource))
        box (re-find #"\.kb-graph-box\s*\{[^}]*\}" css)
        node (re-find #"(?m)^\.g-draggable\s*\{[^}]*\}" css)]
    (is (str/includes? box "cursor: grab")
        "the box shows the pan hand over the background")
    (is (str/includes? node "cursor: pointer")
        "a node shows the link pointer because a click opens its term")
    (is (re-find #"\.g-draggable\.g-dragging\s*\{[^}]*cursor: grabbing" css))
    (is (re-find #"\.kb-graph-box\.g-panning \.g-draggable\s*\{[^}]*cursor: grabbing" css))))

(deftest unknown-ids-render-not-found
  (is (re-find #"No sentex" (:body (GET "/sentex/999999"))))
  (is (re-find #"No justification" (:body (GET "/justification/999999")))))

;; ---- multi-sentex editing (drag-select → textarea → one settle) -------
;; Selection is client-side; these exercise the server side — GET /edit seeds the
;; textarea for a set of handles, POST /edit applies the save through `core/edit!`.

(defn- POST
  ;; wrap-params only fills :params from a real body/query-string, so hand it :params
  ;; directly (it merge-preserves an existing one) — the values a form POST would carry
  ([uri params] (POST uri params nil))
  ([uri params headers]
   (*app* (cond-> {:request-method :post :uri uri :scheme :http :params params}
            headers (assoc :headers headers)))))

(defn- edit-text
  "The editor's text for a context and its sentences: the context on a line of its own,
  then one sentence per line — the shape `read-entries` reads.  A sentence is *not*
  wrapped in a vector with its context any more; the context is the line above it."
  ^String [ctx & sentences]
  (str/join "\n" (cons (pr-str ctx) (map pr-str sentences))))

(tu/deftest-kb edit-form-seeds-a-textarea-for-the-selected-handles
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h1 (v/assert kb (list likesOf Alice Bob) CxEdit)
          h2 (v/assert kb (list likesOf Bob Alice) CxEdit)
          r  (GET "/edit" (str "handles=" h1 "," h2))]
      (is (= 200 (:status r)))
      (is (re-find #"<textarea" (:body r)))
      (is (re-find (re-pattern (name Alice)) (:body r)))     ; the sentences are seeded
      (is (re-find (re-pattern (name Bob)) (:body r)))
      (is (re-find (re-pattern (str "value=\"" h1 "," h2)) (:body r))))))  ; hidden handles

(tu/deftest-kb editing-retracts-changed-lines-and-asserts-new-ones
  (tu/with-terms [likesOf Alice Bob Carol CxEdit]
    (let [h1   (v/assert kb (list likesOf Alice Bob) CxEdit)
          h2   (v/assert kb (list likesOf Bob Alice) CxEdit)
          ;; keep line 1 verbatim, rewrite line 2's object Alice -> Carol
          text (edit-text CxEdit (list likesOf Alice Bob) (list likesOf Bob Carol))
          r    (POST "/edit" {"handles" (str h1 "," h2) "text" text})]
      (testing "it re-renders the changed row in place instead of reloading the page"
        (is (nil? (get-in r [:headers "HX-Refresh"])))
        (is (re-find (re-pattern (str "outerHTML:\\[data-h=&apos;" h2 "&apos;\\]")) (:body r)))
        (is (re-find (re-pattern (name Carol)) (:body r))))
      (testing "and the replacement really is an out-of-band swap"
        (is (re-find #"hx-swap-oob=" (:body r))))
      (testing "the unchanged line keeps its handle — no churn"
        (is (v/believed? kb h1)))
      (testing "the changed line's old sentex is retracted"
        (is (nil? (v/sentex kb h2))))
      (testing "and the edited sentence is asserted"
        (is (seq (v/sentexes-matching kb (list likesOf Bob Carol) CxEdit)))
        (is (empty? (v/sentexes-matching kb (list likesOf Bob Alice) CxEdit)))))))

(tu/deftest-kb a-shape-error-blocks-the-save-and-leaves-the-kb-intact
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h1 (v/assert kb (list likesOf Alice Bob) CxEdit)]
      (testing "a sentence with no context above it"
        (let [r (POST "/edit" {"handles" (str h1) "text" "(this has no context)"})]
          (is (= 200 (:status r)))
          (is (nil? (get-in r [:headers "HX-Refresh"])) "no refresh on a shape error")
          (is (re-find #"no context yet" (:body r)))))
      (testing "and a form that is neither a sentence, a context nor an options map"
        (let [r (POST "/edit" {"handles" (str h1) "text" (str CxEdit "\n[1 2 3]")})]
          (is (= 200 (:status r)))
          (is (re-find #"expected a sentence, a context term or an options map"
                       (:body r)))))
      (is (v/believed? kb h1) "nothing was written"))))

(tu/deftest-kb a-line-that-does-not-read-at-all-is-an-unreadable-row-on-every-write-form
  ;; `(this is not a vector)` above reads as EDN and is graded on its shape.  A line that
  ;; does not *read* is the other failure, and it is answered before any grading: the
  ;; reader's own message is handed back beside the line the caller typed.  All three
  ;; textareas that take EDN say it with the same word, because a reader who learns it on
  ;; one form has learned it on the others.
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h1     (v/assert kb (list likesOf Alice Bob) CxEdit)
          unread (str "(" likesOf " " Alice)]              ; no closing paren: EOF
      (testing "the edit form answers the row rather than saving"
        (let [r (POST "/edit" {"handles" (str h1) "text" unread})]
          (is (= 200 (:status r)))
          (is (str/includes? (:body r) "<span class=\"tag\">unreadable</span>"))
          (is (v/believed? kb h1) "and the selected sentex is untouched")))
      (testing "the assert form answers it too, with the reader's own complaint"
        (let [r (POST "/assert" {"text" unread "ctx" (str CxEdit)})]
          (is (= 200 (:status r)))
          (is (str/includes? (:body r) "<span class=\"tag\">unreadable</span>"))
          (is (empty? (v/sentexes-matching kb (list likesOf '?x) CxEdit))
              "one bad line stores none of the form")))
      (testing "and the rows themselves carry the type, which is what a caller reading
                the problems apart from the page has to triage on"
        (is (= [:unreadable] (mapv :type (:problems (#'web/assert-lines unread CxEdit nil))))
            "the assert form's reader")))))

;; ---- the one control that destroys knowledge says what it took ----------

(tu/deftest-kb a-sandbox-reset-answers-with-a-row-of-its-own
  ;; A teardown is worth reporting even when it is exactly what was asked for: the number
  ;; is the only evidence the sweep reached the conclusions as well as the premises.  The
  ;; report rides the same list a refusal does, and the `:type` is what tells the reader
  ;; the two apart — nothing here went wrong.
  (tu/with-terms [Rufus]
    (let [sbx (sandbox/context-for (sandbox/mint-token))]
      (sandbox/open kb sbx)
      (v/assert kb (list 'organism Rufus) sbx)
      (is (v/ask? kb (list 'mortal Rufus) sbx) "so there is a conclusion to sweep too")
      (let [rows (#'web/sandbox-note (sandbox/reset! kb sbx))]
        (is (= [:reset] (mapv :type rows)))
        (is (re-find #"sandbox reset — \d+ sentex.* and \d+ justification"
                     (:message (first rows)))
            "with what it discarded, premises and conclusions both"))
      (testing "and a reset with nothing to discard is no row at all, rather than a
                report of a teardown that took nothing"
        (is (nil? (#'web/sandbox-note (sandbox/reset! kb sbx))))))
    (testing "the row reaches the page the reset answers with"
      (let [opened (*app* {:request-method :get :uri "/assert" :headers {}})
            cookie (some-> (get-in opened [:headers "Set-Cookie"]) (str/split #";") first)
            sbx    (second (re-find #"value=\"(CxSandbox[0-9a-f]+)\"" (:body opened)))
            hdrs   {"cookie" cookie "host" "localhost:3000"}]
        (*app* {:request-method :post :uri "/assert" :scheme :http :headers hdrs
                :params {"text" (str "(organism " Rufus ")") "ctx" sbx}})
        (let [r (*app* {:request-method :post :uri "/sandbox/reset" :scheme :http
                        :params {} :headers hdrs})]
          (is (= 200 (:status r)))
          (is (str/includes? (:body r) "<span class=\"tag\">reset</span>")))))))

;; ---- htmx asks for a fragment, a browser asks for a page ---------------
;; The client swaps #main and discards the rest, so an htmx request is answered with
;; #main alone.  Without htmx (or restoring a history entry) the whole document is
;; still what comes back, which is what keeps the browser working with no JavaScript.

(deftest an-htmx-request-is-answered-with-the-main-fragment
  (let [full (:body (GET "/term" "q=dog"))
        part (:body (GET "/term" "q=dog" htmx))]
    (testing "the fragment is the #main element and its title, nothing else"
      (is (re-find #"<main id=\"main\"" part))
      (is (re-find #"<title>vaelii · term dog</title>" part))
      (is (not (re-find #"(?i)<!DOCTYPE" part)))
      (is (not (re-find #"<header" part)))
      (is (not (re-find #"htmx.min.js" part))))
    (testing "the page it replaces has all of that"
      (is (re-find #"(?i)<!DOCTYPE" full))
      (is (re-find #"<header" full))
      (is (re-find #"<main id=\"main\"" full)))
    (testing "and the content that actually lands is the same"
      (is (re-find #"Sentexes by index" part))
      (is (< (count part) (count full))))))

(deftest every-page-answers-a-fragment-and-a-document
  (doseq [[uri qs] [["/" nil] ["/stats" nil] ["/find" "q=parent"] ["/levels" nil]
                    ["/term" "q=dog"]]]
    (let [part (GET uri qs htmx)]
      (is (= 200 (:status part)) uri)
      (is (re-find #"<main id=\"main\"" (:body part)) uri)
      (is (not (re-find #"(?i)<!DOCTYPE" (:body part))) uri))))

(deftest a-boosted-navigation-lands-at-the-top-of-the-document
  ;; A boosted swap whose target is not the body scrolls that target into the viewport, and the
  ;; target here is `#main` — so without a landing point every navigation would arrive
  ;; with the header scrolled off the top of a page nobody had scrolled.
  (let [body (:body (GET "/term" "q=dog"))]
    (is (re-find #"<body[^>]*hx-swap=\"outerHTML show:window:top\"" body)
        "the boosted swap says where to land: the top of the document")
    (testing "a continuation replaces itself in place and moves the page not at all"
      (let [cap (ns-resolve 'vaelii.browser.web 'group-cap)
            row (-> (with-redefs-fn {cap 1} #(:body (GET "/term" "q=dog")))
                    (->> (re-find #"<li class=\"more\"[^>]*>")))]
        (is row "a capped index group ends in a sentinel")
        (is (re-find #"hx-swap=\"outerHTML\"" row))
        (is (not (re-find #"show:" row)))))))

(deftest a-history-restore-gets-the-whole-document-back
  ;; htmx repopulating a history entry replaces the whole history element, so the
  ;; fragment it would otherwise get would be missing the chrome
  (let [r (GET "/term" "q=dog" (assoc htmx "hx-history-restore-request" "true"))]
    (is (re-find #"(?i)<!DOCTYPE" (:body r)))
    (is (re-find #"<header" (:body r)))))

(deftest the-single-match-jump-answers-in-the-shape-it-was-asked-in
  (let [r (GET "/find" "q=parentOf" htmx)]
    (is (= "/term?q=parentOf" (get-in r [:headers "HX-Push-Url"])))
    (is (re-find #"Sentexes by index" (:body r)))
    (is (not (re-find #"(?i)<!DOCTYPE" (:body r))))))

;; ---- continuation: a capped list is walkable, not truncated -------------

(tu/deftest-kb a-capped-group-ends-in-a-sentinel-that-fetches-the-rest
  (tu/with-terms [many_of CxMany]
    ;; one more than a group renders at a time, so the group is capped and continues
    (doseq [i (range 61)]
      (v/assert kb (list many_of (symbol (str "Thing" i))) CxMany {:chain? false}))
    (let [r (GET "/term" (str "q=" (name many_of)))]
      (is (= 200 (:status r)))
      (is (re-find #"61 stored" (:body r)))
      (testing "the list ends in a continuation row rather than a dead count"
        (is (re-find #"class=\"more\"" (:body r)))
        (is (re-find #"hx-trigger=\"revealed, click" (:body r)))
        (is (re-find #"/term/rows\?q=" (:body r))))
      (testing "and it is reachable and firable by keyboard"
        (is (re-find #"keyup\[key==&apos;Enter&apos;\]" (:body r)))
        (is (re-find #"class=\"more-cell\"[^>]*tabindex=\"0\"" (:body r))))
      (testing "the first page is the cap, and Thing9 (last by context+handle) is not on it"
        (is (= 60 (count (re-seq #"class=\"sx-item\"" (:body r)))))))
    (testing "the sentinel's target answers the tail as bare rows"
      (let [r (GET "/term/rows" (str "q=" (name many_of) "&g=0&offset=60"))]
        (is (= 200 (:status r)))
        (is (= 1 (count (re-seq #"class=\"sx-item\"" (:body r)))))
        (is (not (re-find #"<main" (:body r))))
        (testing "and stops — a tail with nothing after it carries no sentinel"
          (is (not (re-find #"class=\"more\"" (:body r)))))))
    (testing "a group index that names no group answers empty, not a 500"
      (is (= "" (:body (GET "/term/rows" (str "q=" (name many_of) "&g=99&offset=0"))))))))

(tu/deftest-kb a-large-extent-renders-its-count-and-fetches-its-rows-on-reveal
  ;; The one read a term page makes that is not bounded by its answer is a root extent:
  ;; the handle set is built whole before a record can be taken off it — millions of
  ;; handles for `genl` on a large store — and the page shows sixty.  So past
  ;; `extent-defer-cap` the group renders its O(1) count and nothing else, and the rows
  ;; arrive on the reveal every later page of the group already used.
  (tu/with-terms [many_of Thing]
    (v/assert-many kb (for [i (range 8)] (list many_of (symbol (str (name Thing) i))))
                   'CxUniverse {:chain? false})
    (testing "under the cap the extent is read with the page, as every other group is"
      (let [body (:body (GET "/term" (str "q=" many_of)))]
        (is (re-find #"Predicate extent" body))
        (is (= 8 (count (re-seq #"class=\"sx-item\"" body))))))
    (with-redefs-fn {(ns-resolve 'vaelii.browser.web 'extent-defer-cap) 3}
      #(let [body (:body (GET "/term" (str "q=" many_of)))]
         (testing "past it the count is still exact — it is O(1), and never the reason to wait"
           (is (re-find #"Predicate extent" body))
           (is (re-find #"8 stored" body)))
         (testing "and no row of it was read"
           (is (zero? (count (re-seq #"class=\"sx-item\"" body))))
           (is (re-find #"hx-get=\"[^\"]*/term/rows[^\"]*offset=0" body)
               "the group is its own sentinel, at the offset a first page starts from"))
         (testing "which the sentinel's own route then answers in full"
           (let [r (GET "/term/rows" (str "q=" many_of "&g=0&offset=0"))]
             (is (= 200 (:status r)))
             (is (= 8 (count (re-seq #"class=\"sx-item\"" (:body r)))))))))))

(deftest a-context-bounds-its-remainder-walk-on-the-extent-it-already-counted
  ;; The remainder walk exists because no count says what a root did *not* claim, so it
  ;; is guarded by a lower bound on the term index built from counts already in hand.  A
  ;; context belongs in that bound: the term index is keyed on `kv/sentex-terms`, which is
  ;; a sentex's indexable terms **plus its context**, so a context's own extent bounds its
  ;; term index below.  Left out, a large context's page walked 50,000 records of its term
  ;; index and discarded the result as truncated, on every request.
  ;;
  ;; The walk is made to throw, so a page that renders is a page that did not take it.
  (tu/with-cleared-kb [kb tu/isolated-fresh]
    (let [app (web/app kb)]
      (v/assert-many kb (for [i (range 6)] (list 'probes_p (symbol (str "Thing" i))))
                     'CxProbe {:chain? false})
      (with-redefs-fn {(ns-resolve 'vaelii.browser.web 'remainder-scan) 2}
        #(with-redefs [acc/find-sentexes (fn [& _] (throw (ex-info "the walk ran" {})))]
           (let [r (app {:request-method :get :uri "/term" :query-string "q=CxProbe"})]
             (is (= 200 (:status r)))
             (is (re-find #"Context extent" (:body r))
                 "the extent is still the group, and its count is still O(1)")
             (is (re-find #"6 stored" (:body r)))
             (is (re-find #"did not walk the term index" (:body r))
                 "and the page says it did not look, rather than showing an empty group")))))))

(deftest a-term-with-thousands-of-sentexes-is-walkable-to-the-end
  ;; The term page caps a group at 60 rows and ends it with a continuation sentinel;
  ;; there is no other pagination.  So the claim to check at scale is that following
  ;; the sentinel repeatedly reaches **every** row and then stops — no page is skipped,
  ;; none is served twice, and the walk terminates.  The handles are collected rather than
  ;; counted, because a count alone cannot tell a skipped page from a repeated one: what a
  ;; listing ordered by handle promises is that the *set* of rows the walk yields is the
  ;; group's whole extent, allocation order being a stable re-slice rather than a sample or
  ;; a ranking (`group-order`, docs/web.md).  On the isolated db pair, so flushing it cannot
  ;; pull the scratch space out from under this namespace's :once KB.
  (tu/with-cleared-kb [kb tu/isolated-fresh]
    (let [app  (web/app kb)
          n    2400                                          ; 40 pages of 60
          pred 'many_of
          get* (fn [uri qs] (app (cond-> {:request-method :get :uri uri}
                                   qs (assoc :query-string qs))))
          rows #(count (re-seq #"class=\"sx-item\"" %))
          handles #(into [] (map (comp parse-long second))
                         (re-seq #"data-h=\"(\d+)\"" %))
          next-url (fn [body]
                     (when-let [href (second (re-find #"hx-get=\"([^\"]*/term/rows[^\"]*)\"" body))]
                       (let [[uri qs] (str/split (str/replace href "&amp;" "&") #"\?" 2)]
                         [uri qs])))]
      (v/assert-many kb (for [i (range n)] (list pred (symbol (str "Thing" i))))
                     'CxMany {:chain? false})
      (let [first-body (:body (get* "/term" (str "q=" pred)))
            stored     (set (map :id (v/sentexes-matching kb (list pred '?x) 'CxMany)))]
        (is (= n (count stored)))
        (is (re-find (re-pattern (str n " stored")) first-body)
            "the O(1) count reports the whole extent, however long it is")
        (is (= 60 (rows first-body)) "and the first page is the cap, not the extent")
        ;; The walk ends one of two ways and the runners compare the assertion count
        ;; across configurations, so each arm states the three things ITS side is owed and neither stands aside.  40 pages is
        ;; the extent's own shape and the bound is five times it, so a walk that reaches
        ;; the bound is a sentinel cycling rather than one advancing.
        (loop [[uri qs] (next-url first-body), seen (handles first-body), pages 1]
          (cond
            (> pages 200) (do (is (<= pages 200)
                                  "the continuation walk terminates rather than cycling")
                              (is (= (count seen) (count (distinct seen)))
                                  "a walk that runs on is serving rows it already served")
                              (is (<= (count seen) n)
                                  "and it yields no more than the group's extent, however
                                   long it runs"))
            (nil? uri)    (do (is (= n (count seen)) "every row is reachable by following the sentinel")
                              (is (= stored (set seen))
                                  "and the rows are exactly the group's extent — nothing the
                                   order dropped, nothing served twice")
                              (is (= 40 pages) "in pages of the group cap, none skipped or repeated"))
            :else
            (let [body (:body (get* uri qs))]
              (recur (next-url body) (into seen (handles body)) (inc pages)))))))))

(deftest levels-results-continue-the-same-way
  (let [r (GET "/levels/rows" "q=(animal%20%3Fx)&ctx=CxNaturalWorld&level=4&offset=0")]
    (is (= 200 (:status r)))
    (is (not (re-find #"<main" (:body r))))
    (is (re-find #"Sam" (:body r))))
  (testing "a malformed continuation is empty, not an error"
    (is (= "" (:body (GET "/levels/rows" "q=%28%28%28&level=4"))))))

(deftest find-results-continue-the-same-way
  (let [r (GET "/find/rows" "q=parent&offset=0")]
    (is (= 200 (:status r)))
    (is (not (re-find #"<main" (:body r))))
    (is (re-find #"parentOf" (:body r))))
  (testing "past the end there is simply nothing left"
    (is (not (re-find #"<li" (:body (GET "/find/rows" "q=parent&offset=9999")))))))

(deftest an-offset-nobody-could-scroll-to-is-an-empty-page-and-not-an-overflow
  ;; a cursor is arithmetic — `/find/rows` asks the term-name set for offset + cap + 1 names — so
  ;; an unbounded offset in a hand-edited URL overflows the addition rather than running
  ;; off the end of the list.  One ceiling in `->offset` covers every continuation route
  (doseq [[uri qs] [["/find/rows"   "q=parent&offset=9223372036854775807"]
                    ["/term/rows"   "q=dog&g=0&offset=9223372036854775807"]
                    ["/levels/rows" (str "q=(animal%20%3Fx)&ctx=CxNaturalWorld&level=4"
                                         "&offset=9223372036854775807")]
                    ["/tree/rows"   "rel=genl&node=thing&offset=9223372036854775807"]
                    ["/front/rows"  "section=predicates&offset=9223372036854775807"]
                    ["/stats/rows"  "section=contexts&offset=9223372036854775807"]]]
    (let [r (GET uri qs)]
      (is (= 200 (:status r)) (str uri " answers rather than throwing"))
      (is (not (re-find #"<li" (:body r))) (str uri " has nothing left to show")))))

;; ---- search reads the vocabulary, not every sentex ---------------------

(deftest find-only-compiles-a-pattern-that-is-one
  (testing "a literal query is a substring match — re-find semantics, no regex compiled"
    (is (re-find #"grandparentOf" (:body (GET "/find" "q=parent")))))
  (testing "a pattern too long to be typed by hand is refused for its length rather than compiled"
    (let [r (GET "/find" (str "q=" (java.net.URLEncoder/encode
                                    (str "(" (apply str (repeat 200 "a?")) ")") "UTF-8")))]
      (is (= 400 (:status r)))
      (is (re-find #"402 characters long" (:body r))))))

;; ---- a number in markup is not a number in prose ----------------------

(deftest a-css-width-is-written-with-a-dot-whatever-the-machines-locale
  ;; `format` renders in the default locale, and a comma-decimal one writes `12,5` — which
  ;; is not a CSS number, so the whole declaration is dropped and the bar draws at whatever
  ;; the stylesheet gave it.  Nothing on the page would say so, and which machine the
  ;; daemon happens to run on would decide it.
  (let [before (java.util.Locale/getDefault)]
    (try
      (java.util.Locale/setDefault (java.util.Locale/forLanguageTag "fr-FR"))
      (testing "the heap meter, which every /kbs page carries"
        (let [body (:body (GET "/kbs/memory"))]
          (is (re-find #"width:\d+\.\d%" body) "a dot, and a percentage that survives")
          (is (not (re-find #"width:\d+,\d" body)))))
      (testing "and a running load's progress bar, which is drawn the same way"
        (with-redefs [cat/active-caveat (fn [] {:name "corpus" :status :running
                                                :progress {:phase :records :done 5 :total 8}})
                      cat/loading?      (constantly true)]
          (let [body (:body (GET "/stats"))]
            (is (str/includes? body "width:62.5%"))
            (is (not (str/includes? body "width:62,5%"))))))
      (finally (java.util.Locale/setDefault before)))))

;; ---- a belief rebuild's banner ----------------------------------------------

(deftest a-rebuild-banner-names-the-step-the-time-and-both-engine-sources
  (with-redefs [cat/active-caveat
                (fn [] {:name "corpus" :status :done :belief? true :recoverable? true
                        :rebuilding? true
                        :rebuild {:step 3 :of 8 :label "repairing the taxonomy depths"
                                  :elapsed-ms 90000 :expected-ms 600000 :fraction 0.25
                                  :image {:source "2b59235c3adbca2f3836"
                                          :written-at "2026-09-23T07:26:13Z"}
                                  :source "584537a280e5bc02375b"}})]
    (let [body (:body (GET "/stats"))]
      (is (str/includes? body "step 3 of 8"))
      (is (str/includes? body "repairing the taxonomy depths"))
      (is (str/includes? body "1.5 min so far"))
      (is (str/includes? body "took 10.0 min"))
      (is (str/includes? body "width:25.0%") "the bar fills to the fraction")
      (is (str/includes? body "2b59235c3adb") "the image's engine source")
      (is (str/includes? body "584537a280e5") "and this build's")
      (is (str/includes? body "scripts/upgrade-kb.sh"))))
  (testing "an image recording no recover draws a striped bar"
    (with-redefs [cat/active-caveat
                  (fn [] {:name "corpus" :status :done :belief? true :rebuilding? true
                          :rebuild {:step 0 :of 8 :label "starting" :elapsed-ms 0
                                    :image {:source "a" :written-at "x"} :source "b"}})]
      (let [body (:body (GET "/stats"))]
        (is (str/includes? body "indeterminate"))
        (is (str/includes? body "step 0 of 8"))
        (is (str/includes? body "hx-get=\"/kbs/banner\"") "a running rebuild polls"))))
  (testing "a rebuild that threw names the step, the exception and the repair, and stops polling"
    (with-redefs [cat/active-caveat
                  (fn [] {:name "corpus" :status :done :belief? true :rebuilding? true
                          :rebuild {:step 6 :of 8 :label "re-recording refusals"
                                    :elapsed-ms 90000
                                    :failed {:at 0 :class "java.lang.OutOfMemoryError"
                                             :message "Java heap space"}
                                    :image {:source "a" :written-at "x"} :source "b"}})]
      (let [body (:body (GET "/stats"))]
        (is (str/includes? body "the rebuild of its belief under this build failed"))
        (is (str/includes? body "The rebuild failed at step 6 of 8"))
        (is (str/includes? body "java.lang.OutOfMemoryError"))
        (is (str/includes? body "Java heap space"))
        (is (str/includes? body "(recover kb)"))
        (is (not (str/includes? body "indeterminate")) "no bar")
        (is (not (str/includes? body "hx-get=\"/kbs/banner\"")) "nothing left to poll for")))))

;; ---- static assets are cached (and re-read only in dev) ----------------

(deftest static-assets-carry-a-cache-policy
  (doseq [uri ["/vaelii.css" "/vaelii.js" "/htmx.min.js"]]
    (let [r (GET uri)]
      (is (= 200 (:status r)) uri)
      (is (= @#'web/static-cache-control (get-in r [:headers "Cache-Control"])) uri))))

;; ---- escaping: markup never reaches the page verbatim ------------------
;; Rendering is hiccup2, which escapes strings in body position as well as in
;; attributes.  Both halves matter: a query param is attacker-supplied, and so is KB
;; *content* — a Clojure symbol may legally contain < and >, and a comment carries
;; free text.  Each case asserts the raw payload is absent and the escaped form present,
;; so a page that merely dropped the text would not pass.

(defn- escaped? [body raw escaped]
  (and (not (re-find (re-pattern (java.util.regex.Pattern/quote raw)) body))
       (re-find (re-pattern (java.util.regex.Pattern/quote escaped)) body)))

(deftest a-script-tag-in-a-query-param-is-escaped
  (let [r (GET "/find" (str "q=" (java.net.URLEncoder/encode "<script>alert(1)</script>" "UTF-8")))]
    (is (= 200 (:status r)))
    (testing "neither the <title> nor the reported pattern emits a live tag"
      (is (escaped? (:body r) "<script>alert(1)" "&lt;script&gt;alert(1)")))))

(deftest markup-inside-a-goal-symbol-is-escaped
  ;; a symbol may contain < and >, so a *readable* goal can still carry a tag
  (let [r (GET "/levels" (str "q=" (java.net.URLEncoder/encode "(<img/onerror=x> ?y)" "UTF-8")))]
    (is (= 200 (:status r)))
    (is (escaped? (:body r) "<img/onerror" "&lt;img/onerror"))))

(defn- predicate-page-holding
  "The front page's core-predicate list is bounded and paged, so a term added by a test
  is somewhere in the continuation rather than necessarily on the first page.  Walk the
  pages the reader would and answer the body the term is actually rendered in."
  [term]
  (let [pat (re-pattern (name term))]
    (loop [offset 0, pages 0]
      (let [body (:body (if (zero? offset)
                          (GET "/")
                          (GET "/front/rows" (str "section=predicates&offset=" offset))))]
        (cond
          (re-find pat body)                  body
          (or (> pages 40) (not (re-find #"section=predicates&amp;offset=" body))) nil
          :else (recur (+ offset 50) (inc pages)))))))

(tu/deftest-kb markup-in-kb-content-is-escaped
  ;; the home page prints `comment` text — KB content, which an importer or an agent
  ;; writes, so it is as untrusted as a query param
  (tu/with-terms [evilPred]
    (v/assert kb (list 'comment evilPred "doc <script>alert('kb')</script> text") 'CxUniverse)
    (let [body (predicate-page-holding evilPred)]
      (is (some? body) "the comment is on one of the list's pages")
      (is (escaped? body "<script>alert('kb')" "&lt;script&gt;alert(&apos;kb&apos;)")))))

(tu/deftest-kb the-editor-textarea-is-escaped-exactly-once
  ;; a sentence carrying a free-text string is the structure that puts markup in the
  ;; textarea; it must be escaped once, so the user edits the text they wrote
  (tu/with-terms [notedPred]
    (let [h (v/assert kb (list 'comment notedPred "a <b> tag") 'CxUniverse)
          r (GET "/edit" (str "handles=" h))]
      (is (re-find #"&lt;b&gt;" (:body r)) "the markup in the sentence is escaped")
      (is (not (re-find #"&amp;lt;" (:body r))) "and not escaped a second time"))))

(deftest the-theme-script-survives-as-executable-javascript
  ;; the pre-paint <head> script is the one node rendered raw — escaping it would
  ;; print the source instead of running it
  (let [body (:body (GET "/"))]
    (is (re-find #"localStorage" body))
    ;; a fragment carrying the characters escaping would eat: an apostrophe becomes
    ;; &apos; and the comparison stops being code
    (is (re-find #"\Qt==='light'||t==='dark'\E" body))
    (is (not (re-find #"&lt;/script" body)))))

(deftest the-theme-script-stores-only-a-value-the-stylesheet-answers-to
  ;; The media query is scoped by `:not([data-theme])`, so *any* attribute value
  ;; satisfies it away — write one no rule matches and the page sits on the light
  ;; base, deaf to the OS.  The script therefore checks what it read rather than
  ;; trusting it: localStorage is shared ground, and only `light` or `dark` means
  ;; anything here.
  (let [body (:body (GET "/"))]
    (is (re-find #"\Qif(t==='light'||t==='dark')\E" body)
        "an unrecognised stored theme is ignored, leaving the page on the OS default")
    (is (re-find #"\Q/^(violet|red|green|rainbow)$/\E" body)
        "and an unrecognised palette falls back to the default one")))

(deftest the-header-carries-both-colour-dots
  (let [body (:body (GET "/"))]
    (is (re-find #"id=\"palette-dot\"" body))
    (is (re-find #"id=\"theme-dot\"" body))))

;; ---- malformed input renders a page, never a 500 -----------------------

(deftest an-unreadable-term-renders-a-message
  (testing "an unbalanced paren is reported as a 400 naming the parameter, not thrown"
    (let [r (GET "/term" "q=%28")]
      (is (= 400 (:status r)))
      (is (re-find #"The <code>q</code> parameter is not readable" (:body r)))))
  (testing "a missing or empty ?q= asks for one"
    (is (re-find #"Pass \?q=" (:body (GET "/term"))))
    (is (re-find #"Pass \?q=" (:body (GET "/term" "q=")))))
  (testing "a readable term still renders its page"
    (is (re-find #"Sentexes by index" (:body (GET "/term" "q=dog"))))))

;; ---- the write route refuses a cross-origin caller ---------------------
;; POST /edit writes to the KB and nothing authenticates it, so the origin the
;; browser sets on the request is what separates our own page from any other tab.

(tu/deftest-kb a-same-origin-post-edits-the-kb
  (tu/with-terms [likesOf Alice Bob Carol CxEdit]
    (let [h    (v/assert kb (list likesOf Alice Bob) CxEdit)
          text (edit-text CxEdit (list likesOf Alice Carol))
          r    (POST "/edit" {"handles" (str h) "text" text}
                 {"host" "localhost:3000" "origin" "http://localhost:3000"})]
      (is (= 200 (:status r)))
      (is (re-find #"Saved" (:body r)))
      (is (seq (v/sentexes-matching kb (list likesOf Alice Carol) CxEdit)) "the write went through"))))

(tu/deftest-kb a-cross-origin-post-is-refused-and-writes-nothing
  (tu/with-terms [likesOf Alice Bob Carol CxEdit]
    (let [h    (v/assert kb (list likesOf Alice Bob) CxEdit)
          text (edit-text CxEdit (list likesOf Alice Carol))]
      (doseq [[label hdrs] [["another site"  {"host" "localhost:3000" "origin" "http://evil.example"}]
                            ;; a sandboxed frame sends Origin: null — an origin claim
                            ;; that matches nothing, not an absent header
                            ["an opaque origin" {"host" "localhost:3000" "origin" "null"}]
                            ["a cross-site referer"
                             {"host" "localhost:3000" "referer" "http://evil.example/x"}]]]
        (let [r (POST "/edit" {"handles" (str h) "text" text} hdrs)]
          (is (= 403 (:status r)) label)))
      (is (v/believed? kb h) "the original is untouched")
      (is (empty? (v/sentexes-matching kb (list likesOf Alice Carol) CxEdit)) "and nothing was asserted"))))

(tu/deftest-kb a-same-origin-referer-is-accepted
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h (v/assert kb (list likesOf Alice Bob) CxEdit)
          r (POST "/edit" {"handles" (str h) "text" (edit-text CxEdit (list likesOf Alice Bob))}
              {"host" "localhost:3000" "referer" "http://localhost:3000/term?q=x"})]
      (is (= 200 (:status r))))))

;; ---- the write route refuses an oversized body -------------------------
;; Nothing authenticates this server either, so an anonymous caller streaming a body is
;; heap it would otherwise spend — and `wrap-params`, which is what reads a form here,
;; slurps whatever arrives with no ceiling of its own.  `guard/wrap-body-limit` sits
;; outside it (`vaelii.guard-test` asserts the reading; this is the browser's 413).  Driven
;; with a **real encoded body** rather than a `:params` map, since a limit on the body is
;; invisible to a request that has none.

(tu/deftest-kb an-oversized-post-is-a-413-that-writes-nothing
  (tu/with-terms [likesOf Alice Bob Carol CxEdit]
    (let [h    (v/assert kb (list likesOf Alice Bob) CxEdit)
          form (str "handles=" h "&text="
                    (java.net.URLEncoder/encode
                     (edit-text CxEdit (list likesOf Alice Carol)) "UTF-8"))
          post (fn []
                 (*app* {:request-method :post :uri "/edit" :scheme :http
                         :headers {"host"         "localhost:3000"
                                   "origin"       "http://localhost:3000"
                                   "content-type" "application/x-www-form-urlencoded"}
                         :body (java.io.ByteArrayInputStream. (.getBytes form "UTF-8"))}))]
      (testing "past the ceiling: a plain-text 413, and the KB is untouched"
        (let [n (v/sentex-count kb)
              r (with-redefs [guard/max-body-bytes 8] (post))]
          (is (= 413 (:status r)))
          (is (str/includes? (:body r) "exceeds"))
          (is (= n (v/sentex-count kb)) "the write never ran")
          (is (v/believed? kb h) "and the handle the edit named is untouched")))
      (testing "under it the same body edits as usual — which is also what says the
                buffered copy the limit leaves behind is what wrap-params reads"
        (let [r (post)]
          (is (= 200 (:status r)))
          (is (seq (v/sentexes-matching kb (list likesOf Alice Carol) CxEdit))
              "the form really was parsed out of the body"))))))

;; ---- a sentex row is text, with one control on it -----------------------
;; The rows carry no selection state and no script: a press-drag across a sentence
;; selects that sentence, the way it does over any other text on the page.  The one
;; control a row carries is the `[edit]` that opens the editor on its handle.

(deftest a-sentex-row-is-plain-text-carrying-its-handle
  (let [body (:body (GET "/term" "q=dog"))]
    (testing "the list is a plain labelled list, not a multi-selectable grid"
      (is (re-find #"class=\"sx-list\"" body))
      (is (not (re-find #"role=\"grid\"" body)))
      (is (not (re-find #"aria-multiselectable" body))))
    (testing "a row is addressable by handle and carries no selection chrome"
      (is (re-find #"class=\"sx-item\"" body))
      (is (re-find #"data-h=\"\d+\"" body))
      (is (not (re-find #"class=\"sx-check\"" body)))
      (is (not (re-find #"data-select-all" body)))
      (is (not (re-find #"Select all" body))))
    (testing "and nothing on the page makes a sentence unselectable"
      (is (not (re-find #"sx-dragging" body))))))

(deftest a-row-opens-the-editor-on-its-own-handle
  (let [body (:body (GET "/term" "q=dog"))
        h    (second (re-find #"data-h=\"(\d+)\"" body))]
    (is (some? h))
    (is (re-find (re-pattern (str "hx-get=\"/edit\\?handles=" h "\"")) body))
    (testing "into the editor panel, which is outside the swapped region"
      (is (re-find #"hx-target=\"#editor\"" body))
      (is (re-find #"<div id=\"editor\"" body)))
    (testing "and the page carries no selection action bar for it to have come from"
      (is (not (re-find #"id=\"sx-bar\"" body))))))

(tu/deftest-kb the-editor-offers-both-writes
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h    (v/assert kb (list likesOf Alice Bob) CxEdit)
          body (:body (GET "/edit" (str "handles=" h)))]
      (is (re-find #"hx-post=\"/edit\"" body))
      (is (re-find (re-pattern (str "hx-get=\"/retract\\?handles=" h "\"")) body))
      (testing "the destructive one is a preview by GET; only its POST retracts"
        (is (not (re-find #"hx-get=\"/retract[^>]*hx-post" body)))))))

;; ---- the sentence editor ------------------------------------------------
;; Every box that takes a sentence is the same component: a textarea holding the value,
;; a highlight layer painted behind it, and a completion list under it.  What the server
;; owes it is the markup, the completions, and the lookahead — the painting and the keys
;; are the client's (vaelii.js).

(tu/deftest-kb every-sentence-box-is-the-editor
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h (v/assert kb (list likesOf Alice Bob) CxEdit)]
      (doseq [[what body] [["the row editor" (:body (GET "/edit" (str "handles=" h)))]
                           ["the assert form" (:body (GET "/assert"))]
                           ["the goal box"    (:body (GET "/levels" "q=(animal ?x)"))]]]
        (testing what
          (is (re-find #"class=\"ed[ \"]" body) "the wrapper the script finds it by")
          (is (re-find #"class=\"ed-hl\"" body) "the layer the colours are painted on")
          (is (re-find #"class=\"ed-in\"" body) "the textarea still holds the value")
          (is (re-find #"class=\"ed-complete\"" body) "the list completions land in")))
      (testing "the goal box submits on Enter, being one line tall"
        (let [body (:body (GET "/levels" "q=(animal ?x)"))]
          (is (re-find #"data-ed-submit" body))
          (is (re-find #"rows=\"1\"" body)))))))

(tu/deftest-kb the-editor-reads-forms-rather-than-lines
  (tu/with-terms [aP bP cP X CxForms]
    (let [h    (v/assert kb (list aP X) CxForms)
          ;; the context on its own line, then one sentence over three of them,
          ;; indented the way the editor indents it
          text (str CxForms "\n"
                    "(implies (and (" bP " ?x)\n"
                    "              (" cP " ?x))\n"
                    "         (" aP " ?x))")
          r    (POST "/edit" {"handles" (str h) "text" text})]
      (is (= 200 (:status r)))
      (testing "the three lines are one sentex, not three"
        (is (re-find #"1 asserted" (:body r)))
        (is (nil? (v/sentex kb h)) "and the handle it replaced is gone"))
      (testing "the rule really was stored as a rule"
        (is (seq (v/sentexes-matching kb (list 'implies (list 'and (list bP '?x) (list cP '?x))
                                               (list aP '?x))
                                      CxForms)))))))

(tu/deftest-kb a-context-line-carries-every-sentence-under-it
  (tu/with-terms [aP X Y CxOne CxTwo]
    (v/assert kb (list aP 'seed) CxOne)                    ; so both contexts exist
    (v/assert kb (list aP 'seed) CxTwo)
    (let [r (POST "/assert" {"text" (str CxOne "\n(" aP " " X ")\n"
                                         CxTwo "\n(" aP " " Y ")")
                             "ctx"  (str CxOne)}
              {"host" "localhost:3000" "origin" "http://localhost:3000"})]
      (is (= 200 (:status r)))
      (testing "the sentence above the second context line is in the first"
        (is (seq (v/sentexes-matching kb (list aP X) CxOne)))
        (is (empty? (v/sentexes-matching kb (list aP X) CxTwo))))
      (testing "and the one below it is in the second"
        (is (seq (v/sentexes-matching kb (list aP Y) CxTwo)))
        (is (empty? (v/sentexes-matching kb (list aP Y) CxOne)))))))

(tu/deftest-kb the-panel-seeds-a-context-once-for-the-sentences-under-it
  (tu/with-terms [aP X Y CxSeed]
    (let [h1   (v/assert kb (list aP X) CxSeed)
          h2   (v/assert kb (list aP Y) CxSeed)
          body (:body (GET "/edit" (str "handles=" h1 "," h2)))
          area (second (re-find #"(?s)<textarea[^>]*>(.*?)</textarea>" body))]
      (is (some? area))
      (testing "the context is a line of its own, written once for both sentences"
        (is (= 1 (count (re-seq (re-pattern (str "(?m)^" CxSeed "$")) area)))))
      (testing "and no sentence is wrapped in a vector with it"
        (is (not (re-find #"\[\(" area)))))))

(tu/deftest-kb an-unreadable-form-names-the-line-it-opens-on
  (tu/with-terms [aP X CxForms]
    (let [h (v/assert kb (list aP X) CxForms)
          ;; the fourth line opens a form that never closes
          r (POST "/edit" {"handles" (str h)
                           "text"    (str CxForms "\n(" aP " " X ")\n\n(oops\n")})]
      (is (= 200 (:status r)))
      (is (re-find #"line 4" (:body r)) "the line the unbalanced form opens on")
      (is (re-find #"unreadable" (:body r)))
      (is (v/believed? kb h) "and nothing was written"))))

(tu/deftest-kb the-lookahead-says-what-a-save-would-do-and-writes-nothing
  (tu/with-terms [likesOf Alice Bob Carol CxAhead]
    (let [h (v/assert kb (list likesOf Alice Bob) CxAhead)
          r (POST "/edit/preview"
              {"handles" (str h)
               "text"    (edit-text CxAhead (list likesOf Alice Carol))}
              {"host" "localhost:3000" "origin" "http://localhost:3000"})]
      (is (= 200 (:status r)))
      (is (re-find #"This save" (:body r)))
      (testing "it is a read: the sentex it would retract is still there"
        (is (v/believed? kb h))
        (is (empty? (v/sentexes-matching kb (list likesOf Alice Carol) CxAhead))))
      (testing "and an unreadable form is reported there rather than at the save"
        (let [bad (POST "/edit/preview" {"handles" (str h) "text" "CxAhead\n(oops"}
                    {"host" "localhost:3000" "origin" "http://localhost:3000"})]
          (is (re-find #"edit-errors" (:body bad))))))))

(deftest completions-are-a-bounded-prefix-read
  (testing "a prefix answers the terms it could become, each in its role colour"
    (let [body (:body (GET "/complete" "q=paren"))]
      (is (re-find #"data-t=\"parentOf\"" body))
      (is (re-find #"role=\"option\"" body))
      (is (re-find #"class=\"sx t-pred\"" body))
      (is (not (re-find #"<html" body)) "a fragment, not a document")))
  (testing "it is a prefix, not a substring: `entOf` finds nothing"
    (is (not (re-find #"parentOf" (:body (GET "/complete" "q=entOf"))))))
  (testing "a blank prefix answers nothing rather than the first n terms in the KB"
    (is (= "" (:body (GET "/complete" "q=")))))
  (testing "and one past the cap answers nothing rather than scanning for whoever sent it"
    (is (= "" (:body (GET "/complete" (str "q=" (apply str (repeat 200 "a")))))))))

(deftest a-term-carries-an-edit-of-its-own
  (let [body (:body (GET "/term" "q=dog"))]
    (testing "beside its name, opening the editor on what it is most directly in"
      (is (re-find #"hx-get=\"/edit\?q=dog\"" body)))
    (testing "and that opens a panel holding real forms"
      (let [panel (:body (GET "/edit" "q=dog"))]
        (is (re-find #"class=\"ed-in\"" panel))
        (is (re-find #"name=\"handles\"" panel))))))

;; ---- why: the whole proof tree, not one hop ----------------------------

(tu/deftest-kb the-why-page-renders-the-proof-down-to-the-premises
  (let [gp (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld)
        r  (GET (str "/why/" gp))]
    (is (= 200 (:status r)))
    (testing "the goal, the justification that concluded it, and the rule that licensed it"
      (is (re-find #"grandparentOf" (:body r)))
      (is (re-find #"justification #" (:body r)))
      (is (re-find #"parentOf" (:body r))))
    (testing "it recurses to the premises the derivation rests on"
      (is (re-find #"tag-premise" (:body r)))
      (is (re-find #"Tom" (:body r)))
      (is (re-find #"Ann" (:body r))))
    (testing "and is collapsible rather than one flat wall"
      (is (re-find #"<details" (:body r)))
      (is (re-find #"<summary" (:body r))))))

(tu/deftest-kb the-why-page-expands-a-shared-node-once-and-links-back-to-it
  ;; A three-rung ladder: two rules conclude each rung from the one below, so each derived
  ;; rung has two justifications sharing the rung beneath.  The rungs above the premise
  ;; expand once apiece, and the second justification of each of the top two links back.
  (tu/with-terms [nextOf linkOf reached CxLadder]
    (let [rungs (vec (repeatedly 4 #(tu/tmp-ind "Rung")))]
      (doseq [link [nextOf linkOf]]
        (v/assert-rule kb [(list link '?x '?y) (list reached '?x)] (list reached '?y) CxLadder
                       {:direction :forward}))
      (v/assert kb (list reached (rungs 0)) CxLadder)
      (doseq [link [nextOf linkOf], i (range 3)]
        (v/assert kb (list link (rungs i) (rungs (inc i))) CxLadder))
      (let [h    (v/handle-of kb (list reached (rungs 3)) CxLadder)
            body (:body (GET (str "/why/" h)))]
        (is (= 3 (count (re-seq #"<details" body))) "one expansion per derived rung")
        (is (= 2 (count (re-seq #">shown above</a>" body))) "and a link for each repeat")
        (is (str/includes? body (str "href=\"#why-" (v/handle-of kb (list reached (rungs 2)) CxLadder) "\"")))))))

(tu/deftest-kb the-why-page-of-a-deep-chain-continues-past-the-nesting-depth
  (tu/with-terms [nextOf reached CxDeep]
    (let [n     150
          rungs (vec (repeatedly (inc n) #(tu/tmp-ind "Rung")))]
      (v/assert-rule kb [(list nextOf '?x '?y) (list reached '?x)] (list reached '?y) CxDeep
                     {:direction :forward})
      (v/assert kb (list reached (rungs 0)) CxDeep)
      (v/assert-many kb (for [i (range n)] (list nextOf (rungs i) (rungs (inc i)))) CxDeep
                     {:max-depth (+ n 100)})
      (let [body (:body (GET (str "/why/" (v/handle-of kb (list reached (rungs n)) CxDeep))))]
        (is (= n (count (re-seq #"<details id=\"why-" body))) "every derived rung, once")
        (is (= 2 (count (re-seq #">continued below</a>" body)))
            "the rungs first reached at depth 64 and 128 continue in trees of their own")))))

(tu/deftest-kb a-blocked-justification-is-not-labelled-supporting
  ;; A conclusion IN via one *valid* rule and one *blocked* rule whose arguments are all
  ;; IN.  The bird rule's negative antecedent is read under a closed-extent grant, and the
  ;; bird justification is placed first and blocked when `(penguin Opus)` arrives, so it
  ;; is a blocked justification in the network, not a refused firing.  The proof tree must
  ;; call the bird rule blocked and count only the bat rule as supporting; belief in the
  ;; arguments alone would call both supporting and read "2 of 2".
  (let [CxFly (tu/tmp-ctx "Fly")
        bird (tu/tmp-type) penguin (tu/tmp-type) bat (tu/tmp-type)
        flies (tu/tmp-pred) Opus (tu/tmp-ind)
        bird-sentence (list 'set/defaultRule (list 'set/forwardRule (list 'implies (list 'and (list bird '?x) (list 'not (list penguin '?x))) (list flies '?x))))]
    (v/assert kb (list 'genlCx CxFly 'CxWell) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'closed_extent_predicate penguin) CxFly)
    (v/assert kb bird-sentence CxFly)
    (v/assert kb (list bird Opus) CxFly)
    ;; bat => flies, and a bat fact: a second, unblocked support that keeps (flies Opus) IN
    (v/assert kb (list 'set/defaultRule (list 'set/forwardRule (list 'implies (list bat '?x) (list flies '?x)))) CxFly)
    (v/assert kb (list bat Opus) CxFly)
    ;; this blocks the *already-placed* bird justification while the bat one keeps the
    ;; conclusion believed
    (v/assert kb (list penguin Opus) CxFly)
    (let [h         (v/handle-of kb (list flies Opus) CxFly)
          sup       (v/supporting-justifications kb h)
          bird-rule (v/handle-of kb bird-sentence CxFly)]
      (testing "the scenario is the one under test: IN, two supports, one of them blocked"
        (is (v/believed? kb h) "(flies Opus) is believed — carried by the bat rule")
        (is (= 2 (count sup)) "two justifications conclude it: the bird rule and the bat rule")
        (is (= [bird-rule] (map :informant (filter #(contains? (jtms/blocked (reasoning/tms kb)) (:id %)) sup)))
            "the bird justification is JTMS-blocked, not swept"))
      (let [blk  (jtms/blocked (reasoning/tms kb))
            body (:body (GET (str "/why/" h)))]
        (testing "the why-page counter reports 1 of 2, not 2 of 2"
          (is (str/includes? body "1 of 2 justifications currently support this"))
          (is (not (str/includes? body "2 of 2 justifications currently support this"))))
        (testing "exactly one justification is labelled supporting — the blocked one is not"
          (is (= 1 (count (re-seq #">supporting</span>" body)))))
        (testing "the blocked justification's own page says the network blocks it, not that an argument is OUT"
          (let [jblk (first (filter #(contains? blk (:id %)) sup))
                jok  (first (remove #(contains? blk (:id %)) sup))
                bblk (:body (GET (str "/justification/" (:id jblk))))
                bok  (:body (GET (str "/justification/" (:id jok))))]
            (is (str/includes? bblk "not supporting"))
            (is (str/includes? bblk "network blocks this justification"))
            (is (not (str/includes? bblk "arguments are OUT")))
            (is (str/includes? bok "supports its conclusion"))))))))

(tu/deftest-kb a-guard-covered-justification-is-not-labelled-supporting
  ;; The same shape with a `:default` blocker: the bird firing is stored with a guard
  ;; defeat at its own context and the network blocks nothing, so only the verdict at
  ;; CxFly (`v/justification-verdicts`) tells the two justifications apart
  (tu/with-terms [bird penguin bat flies Opus CxFly]
    (let [rule #(list 'set/defaultRule (list 'set/forwardRule (list 'implies (list % '?x) (list flies '?x))))]
      (v/assert kb (rule bird) CxFly)
      (v/assert kb (rule bat) CxFly)
      (v/assert kb (list 'exceptWhen (list penguin '?x) (rule bird)) CxFly)
      (doseq [s [(list bird Opus) (list bat Opus) (list penguin Opus)]] (v/assert kb s CxFly))
      (let [h    (v/handle-of kb (list flies Opus) CxFly)
            vs   (v/justification-verdicts kb h CxFly)
            body (:body (GET (str "/why/" h)))
            jblk (key (first (filter #(= :guard (val %)) vs)))]
        (is (= #{:guard :supports} (set (vals vs))))
        (is (empty? (v/blocked-justifications kb)))
        (is (str/includes? body "1 of 2 justifications currently support this"))
        (is (= 1 (count (re-seq #">supporting</span>" body))))
        (is (str/includes? (:body (GET (str "/justification/" jblk))) "guard defeat"))))))

(tu/deftest-kb an-attached-browser-reads-the-blocked-set-over-the-wire
  ;; The same scenario as above, rendered by a browser **attached** to a daemon rather than
  ;; holding the KB.  Blocking is a property of the network and not of a record, so a page
  ;; that can only read it in process answers the empty set over `--attach` and draws the
  ;; blocked justification as supporting — a wrong rendering rather than a degraded one,
  ;; since nothing on the page says the reading was unavailable.
  (let [CxFly (tu/tmp-ctx "Fly")
        bird (tu/tmp-type) penguin (tu/tmp-type) bat (tu/tmp-type)
        flies (tu/tmp-pred) Opus (tu/tmp-ind)]
    (v/assert kb (list 'genlCx CxFly 'CxWell) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'closed_extent_predicate penguin) CxFly)
    (v/assert kb (list 'set/defaultRule (list 'set/forwardRule (list 'implies (list 'and (list bird '?x) (list 'not (list penguin '?x))) (list flies '?x)))) CxFly)
    (v/assert kb (list bird Opus) CxFly)
    (v/assert kb (list 'set/defaultRule (list 'set/forwardRule (list 'implies (list bat '?x) (list flies '?x)))) CxFly)
    (v/assert kb (list bat Opus) CxFly)
    (v/assert kb (list penguin Opus) CxFly)
    (let [h      (v/handle-of kb (list flies Opus) CxFly)
          server (serve/start kb {:port 0 :token nil})]
      (is (= 2 (count (v/supporting-justifications kb h))))
      (is (= 1 (count (filter #(contains? (jtms/blocked (reasoning/tms kb)) (:id %))
                              (v/supporting-justifications kb h))))
          "the scenario really holds one blocked justification")
      (try
        (let [attached (web/app (acc/remote "localhost" (serve/port server)))
              body     (:body (attached {:request-method :get :uri (str "/why/" h)}))]
          (is (str/includes? body "1 of 2 justifications currently support this")
              "the attached page counts what the daemon's network blocks")
          (is (= 1 (count (re-seq #">supporting</span>" body)))
              "and labels the blocked one blocked, exactly as the in-process page does"))
        (finally (.stop ^org.eclipse.jetty.server.Server server))))))

(tu/deftest-kb the-sentex-page-links-to-the-proof-tree
  (let [gp (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld)
        r  (GET (str "/sentex/" gp))]
    (is (re-find (re-pattern (str "/why/" gp)) (:body r)))
    (is (re-find #"Why is this believed" (:body r)))))

(tu/deftest-kb the-why-page-of-a-premise-terminates-at-it
  (let [bob (v/handle-of kb '(parentOf Tom Bob) 'CxNaturalWorld)
        r   (GET (str "/why/" bob))]
    (is (= 200 (:status r)))
    (is (re-find #"tag-premise" (:body r)))))

(deftest an-unknown-handle-has-no-proof-tree
  (is (re-find #"No sentex" (:body (GET "/why/999999")))))

(defn- why-graph
  "A hand-built `v/why` answer over handles: `sentences` maps a handle to its sentence, a
  premise unless `steps` gives it justifications, each `[jid rule & antecedent-handles]`."
  [root sentences steps]
  {:root  root
   :nodes (into {} (for [[h s] sentences]
                     [h (if-let [js (steps h)]
                          {:handle h :sentence s :context 'CxT :believed? true :premise? false
                           :support (mapv (fn [[jid rule & because]]
                                            {:justification jid :informant 0 :rule rule
                                             :strength :default :verdict :supports
                                             :because (vec because)})
                                          js)}
                          {:handle h :sentence s :context 'CxT :believed? true :premise? true
                           :strength :default})]))})

(deftest the-proof-walk-takes-each-step-in-content-order-not-handle-order
  (let [w (why-graph 100 '{100 (a K) 3 (b K) 9 (c K) 2 (d K)}
                     '{100 [[5 (implies (c ?x) (a ?x)) 2 9] [7 (implies (b ?x) (a ?x)) 3]]})]
    (is (= [100 [100 7] 3 [100 5] 9 2] (:order (#'web/proof-walk w pr-str 40)))
        "jid 5 and antecedent 2 are first by handle and last by content")))

(deftest the-proof-walk-stops-at-the-first-step-past-the-cap
  (let [w    (why-graph 100 '{100 (a K) 3 (b K) 9 (c K) 2 (d K)}
                        '{100 [[5 (implies (c ?x) (a ?x)) 2 9] [7 (implies (b ?x) (a ?x)) 3]]})
        walk (#'web/proof-walk w pr-str 4)]
    (is (= [100 [100 7] 3] (:order walk)) "the second step and its two antecedents make six")
    (is (:cut? walk))))

(deftest a-cycle-back-to-the-conclusion-keeps-it-on-the-top-row
  (let [w (why-graph 1 '{1 (p A) 2 (q A) 3 (r A)}
                     '{1 [[10 (implies (q ?x) (p ?x)) 2] [12 (implies (r ?x) (p ?x)) 3]]
                       2 [[11 (implies (p ?x) (q ?x)) 1]]})]
    (is (= {1 0, [1 10] 1, [1 12] 1, 2 2, 3 2, [2 11] 3}
           (#'web/proof-layers 1 (#'web/proof-walk w pr-str 40))))))

(deftest a-shared-antecedent-sits-under-its-deepest-justification
  (let [w (why-graph 1 '{1 (p A) 2 (m A) 3 (n A)}
                     '{1 [[10 (implies (and (m ?x) (n ?x)) (p ?x)) 2 3]]
                       2 [[11 (implies (n ?x) (m ?x)) 3]]})]
    (is (= {1 0, [1 10] 1, 2 2, [2 11] 3, 3 4}
           (#'web/proof-layers 1 (#'web/proof-walk w pr-str 40))))))

(tu/deftest-kb a-drawing-writes-a-sentex-reference-as-the-sentence-it-names
  (tu/with-terms [dog Fido CxRef]
    (let [h (v/assert kb (list dog Fido) CxRef)]
      (is (= (str "(except (" dog " " Fido "))")
             (#'web/sentence-text (web/render-env kb {}) (list 'except (list 'sentexHandle h))))))))

(tu/deftest-kb the-why-page-draws-the-proof-above-the-tree
  (let [body (:body (GET (str "/why/" (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld))))
        svg  (svg-of body)]
    (is (< (str/index-of body "<figure class=\"kb-graph-fig\">") (str/index-of body "<ul class=\"why\">")))
    (is (re-find #"aria-label=\"proof of \(grandparentOf Tom Ann\);" svg))
    (testing "the conclusion, the rule it fires and the premises under it, each a kind"
      (is (re-find #"class=\"g-node g-derived g-centre\"" svg))
      (is (re-find #"class=\"g-node g-rule\"" svg))
      (is (re-find #"class=\"g-node g-stated\"" svg)))
    (is (re-find #"<title>\(parentOf Tom Bob\) in CxNaturalWorld · premise" svg)
        "the whole sentence, where it holds and what the tree says of it")))

(tu/deftest-kb a-proof-drawing-runs-left-to-right-when-asked
  (let [h      (v/handle-of kb '(grandparentOf Tom Ann) 'CxNaturalWorld)
        [scene] (scenes-of (str "/why/" h) "orient=lr")
        at     (into {} (map (juxt :term identity)) (:nodes scene))
        steps  (filter #(vector? (:term %)) (:nodes scene))
        ants   (filter #(and (integer? (:term %)) (not= h (:term %))) (:nodes scene))]
    (is (some? scene))
    (is (= [] (svg/faults scene)))
    (is (< (:x (at h)) (apply min (map :x steps)))
        "the conclusion is left of the justifications that conclude it")
    (is (< (apply max (map :x steps)) (apply min (map :x ants)))
        "and the premises are right of them")
    (let [lr (:body (GET (str "/why/" h) "orient=lr"))]
      (is (re-find #"orient=td" lr))
      (is (re-find #"<figure class=\"kb-graph-fig\"><a [^>]*class=\"kb-graph-orient\"" lr)
          "the switch draws inside the figure, over the proof"))))

(deftest the-proof-drawing-is-the-same-bytes-whatever-the-assertion-order
  (let [rules '[[[(parentOf ?x ?y) (parentOf ?y ?z)] (grandparentOf ?x ?z)]
                [[(grandparentOf ?x ?z) (parentOf ?z ?w)] (greatGrandparentOf ?x ?w)]]
        facts '[(parentOf Tom Bob) (parentOf Bob Ann) (parentOf Ann Cal)]
        rule! (fn [[ants c]] #(v/assert-rule % ants c 'CxProof {:direction :forward}))
        fact! (fn [s] #(v/assert % s 'CxProof))
        drawn (fn [steps]
                (tu/with-cleared-kb [kb tu/isolated-fresh]
                  (doseq [step steps] (step kb))
                  (let [h (v/handle-of kb '(greatGrandparentOf Tom Cal) 'CxProof)]
                    {:h   h
                     :svg (some-> (:body ((web/app kb) {:request-method :get :uri (str "/why/" h)}))
                                  svg-of (str/replace #"</?a\b[^>]*>" ""))})))
        fwd   (drawn (concat (map rule! rules) (map fact! facts)))
        bwd   (drawn (concat [(fact! '(parentOf Zed Yan))] (map fact! (rseq facts))
                             (map rule! (rseq rules))))]
    (is (not= (:h fwd) (:h bwd)) "the two KBs number the conclusion differently")
    (is (= 7 (count (re-seq #"class=\"g-box\"" (:svg fwd)))) "two steps, three premises, two derived")
    (is (= (:svg fwd) (:svg bwd)) "with the links stripped, as the textbook's figure tool strips them")))

(tu/deftest-kb a-justification-that-does-not-support-is-drawn-dashed-and-labelled-blocked
  (tu/with-terms [bird penguin bat flies Opus CxFly]
    (let [rule #(list 'set/defaultRule (list 'set/forwardRule (list 'implies (list % '?x) (list flies '?x))))]
      (v/assert kb (rule bird) CxFly)
      (v/assert kb (rule bat) CxFly)
      (v/assert kb (list 'exceptWhen (list penguin '?x) (rule bird)) CxFly)
      (doseq [s [(list bird Opus) (list bat Opus) (list penguin Opus)]] (v/assert kb s CxFly))
      (let [svg (svg-of (:body (GET (str "/why/" (v/handle-of kb (list flies Opus) CxFly)))))]
        (is (= 1 (count (re-seq #"class=\"g-node g-rule g-blocked\"" svg))) "the guarded step")
        (is (= 1 (count (re-seq #"class=\"g-node g-rule\"" svg))) "and the step that carries it")
        (is (= 1 (count (re-seq #"class=\"g-edge g-proof g-blocked\"" svg))))
        (is (re-find #">blocked</text>" svg))
        (is (re-find #"<title>via [^<]* · blocked: a guard defeat" svg))))))

(tu/deftest-kb a-proof-keeps-its-blocked-labels-apart
  (tu/with-terms [bird bat fish penguin seal whale flies Opus CxFly]
    (let [rule (fn [p] (list 'set/defaultRule
                             (list 'set/forwardRule (list 'implies (list p '?x) (list flies '?x)))))]
      (doseq [[p g] [[bird penguin] [bat seal] [fish whale]]]
        (v/assert kb (rule p) CxFly)
        (v/assert kb (list 'exceptWhen (list g '?x) (rule p)) CxFly)
        (v/assert kb (list p Opus) CxFly)
        (v/assert kb (list g Opus) CxFly))
      (let [h     (v/handle-of kb (list flies Opus) CxFly)
            scene (first (scenes-of (str "/why/" h) nil))]
        (is (= 3 (count (filter #(= "blocked" (:label %)) (:edges scene)))))
        (is (= [] (svg/faults scene)))))))

(tu/deftest-kb what-the-kb-does-not-believe-is-drawn-out
  (tu/with-terms [bird bat flies Opus CxFly]
    (let [rule #(list 'set/defaultRule (list 'set/forwardRule (list 'implies (list % '?x) (list flies '?x))))
          why  #(svg-of (:body (GET (str "/why/" (v/handle-of kb (list flies Opus) CxFly)))))]
      (v/assert kb (rule bird) CxFly)
      (v/assert kb (rule bat) CxFly)
      (doseq [s [(list bird Opus) (list bat Opus)]] (v/assert kb s CxFly))
      (v/assert kb (list 'not (list bird Opus)) CxFly {:strength :monotonic})
      (testing "an antecedent, under the step it leaves blocked"
        (let [svg (why)]
          (is (= 1 (count (re-seq #"class=\"g-node g-out\"" svg))))
          (is (str/includes? svg (str "<title>" (list bird Opus) " in " CxFly " · not believed</title>")))
          (is (re-find #"class=\"g-node g-rule g-blocked\"" svg))))
      (testing "a conclusion, over each justification it has"
        (v/assert kb (list 'not (list bat Opus)) CxFly {:strength :monotonic})
        (let [svg (why)]
          (is (re-find #"class=\"g-node g-out g-centre\"" svg))
          (is (= 2 (count (re-seq #"class=\"g-node g-rule g-blocked\"" svg))))
          (is (= 2 (count (re-seq #"class=\"g-node g-out\"" svg))) "each antecedent"))))))

(tu/deftest-kb a-proof-past-the-node-cap-says-what-it-left-out
  (tu/with-terms [reached Wex CxWide]
    (doseq [k (repeatedly 25 #(tu/tmp-type "kind"))]
      (v/assert-rule kb [(list k '?x)] (list reached '?x) CxWide {:direction :forward})
      (v/assert kb (list k Wex) CxWide))
    (let [body (:body (GET (str "/why/" (v/handle-of kb (list reached Wex) CxWide))))]
      (is (= 39 (count (re-seq #"class=\"g-box\"" (svg-of body))))
          "the conclusion and 19 steps of one antecedent each, under the cap of 40")
      (is (str/includes? body "showing 20 of 26 sentences and 19 of 25 justifications")))))

(deftest a-proof-drawing-that-throws-costs-only-the-drawing
  (with-redefs [svg/layered (fn [& _] (throw (ex-info "boom" {})))]
    (let [r (GET (str "/why/" (v/handle-of tu/*kb* '(grandparentOf Tom Ann) 'CxNaturalWorld)))]
      (is (= 200 (:status r)))
      (is (nil? (svg-of (:body r))))
      (is (re-find #"<ul class=\"why\">" (:body r))))))

;; ---- assert: the way in for knowledge the KB does not hold -------------

(deftest the-assert-form-is-reachable-and-not-buried
  (testing "from the menubar, the home page, and a term page"
    (is (re-find #"href=\"/assert\"" (:body (GET "/"))))
    (is (re-find #"Assert a sentex" (:body (GET "/"))))
    (is (re-find #"/assert\?q=" (:body (GET "/term" "q=dog"))))
    (is (re-find #">Assert</a>" (:body (GET "/term" "q=dog")))))
  (testing "the form itself takes a sentence, a context, and the known-true switch"
    (let [body (:body (GET "/assert"))]
      (is (re-find #"<textarea" body))
      (is (re-find #"name=\"ctx\"" body))
      (is (re-find #"name=\"strength\"" body))
      (is (re-find #":strength :monotonic" body))))
  (testing "opened from a term page it arrives with the term already in it"
    (is (re-find #"\(dog " (:body (GET "/assert" "q=dog"))))
    (is (re-find #"value=\"CxUniverse\"" (:body (GET "/assert" "q=CxUniverse"))))))

(tu/deftest-kb asserting-through-the-form-stores-the-sentence
  (tu/with-terms [likesOf Alice Bob CxNew]
    (let [r (POST "/assert" {"text" (str (pr-str (list likesOf Alice Bob)) "\n"
                                         (pr-str (list likesOf Bob Alice)))
                             "ctx"  (str CxNew)
                             "strength" "monotonic"}
              {"host" "localhost:3000" "origin" "http://localhost:3000"})]
      (is (= 200 (:status r)))
      (is (re-find #"Stored" (:body r)))
      (testing "both lines landed, known-true, in one settle"
        (is (seq (v/sentexes-matching kb (list likesOf Alice Bob) CxNew)))
        (is (seq (v/sentexes-matching kb (list likesOf Bob Alice) CxNew)))
        (is (= :monotonic (:strength (v/sentex kb (v/handle-of kb (list likesOf Alice Bob)
                                                               CxNew)))))))))

(tu/deftest-kb the-assert-form-checks-before-it-writes
  (tu/with-terms [likesOf Alice CxNew]
    (testing "a line that assert would refuse is reported with its type, and stores nothing"
      (let [r (POST "/assert" {"text" (str (pr-str (list likesOf Alice 'Carol)) "\n"
                                           (pr-str (list likesOf Alice '?x)))
                               "ctx"  (str CxNew)}
                {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (= 200 (:status r)))
        (is (re-find #"not-ground" (:body r)))
        (is (re-find #"line 2" (:body r)) "the problem points at the line it came from")
        (testing "and the good line on the same form was not written either"
          (is (empty? (v/sentexes-matching kb (list likesOf Alice 'Carol) CxNew))))))
    (testing "an unreadable line is reported, not thrown"
      (let [r (POST "/assert" {"text" "(((" "ctx" (str CxNew)}
                {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (= 200 (:status r)))
        (is (re-find #"unreadable" (:body r)))))
    (testing "a context that is not a symbol at all is refused before anything is read"
      (let [r (POST "/assert" {"text" "(dog Muffet)" "ctx" "42"}
                {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (re-find #"shape" (:body r)))
        (is (re-find #"the context must be a bare symbol" (:body r)))))
    (testing "a context that is a symbol but not a context name fails the naming invariant"
      (let [r (POST "/assert" {"text" "(dog Muffet)" "ctx" "wrong"}
                {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (re-find #"naming" (:body r)))))))

(tu/deftest-kb the-editor-shows-a-check-problem-beside-the-line
  (tu/with-terms [likesOf Alice Bob CxEdit]
    (let [h (v/assert kb (list likesOf Alice Bob) CxEdit)
          ;; a syntactically fine sentence that `assert` would still refuse
          r (POST "/edit" {"handles" (str h)
                           "text" (edit-text CxEdit (list likesOf Alice '?x))})]
      (is (= 200 (:status r)))
      (is (re-find #"not-ground" (:body r)))
      (is (re-find #"line 2" (:body r)) "the sentence's own line, under its context")
      (is (v/believed? kb h) "the save was refused, so the original is untouched"))))

(tu/deftest-kb a-cross-origin-assert-is-refused
  (tu/with-terms [likesOf Alice Bob CxNew]
    (let [r (POST "/assert" {"text" (pr-str (list likesOf Alice Bob)) "ctx" (str CxNew)}
              {"host" "localhost:3000" "origin" "http://evil.example"})]
      (is (= 403 (:status r)))
      (is (empty? (v/sentexes-matching kb (list likesOf Alice Bob) CxNew))))))

;; ---- retract: what will go, said before it goes ------------------------

(tu/deftest-kb the-retract-preview-names-the-consequences-and-writes-nothing
  (tu/with-terms [aP cP X CxRetract]
    (v/assert-rule kb [(list aP '?x)] (list cP '?x) CxRetract {:direction :forward})
    (let [fa (v/assert kb (list aP X) CxRetract)
          ch (v/handle-of kb (list cP X) CxRetract)
          r  (GET "/retract" (str "handles=" fa))]
      (is (some? ch) "the rule derived the consequent")
      (is (= 200 (:status r)))
      (testing "the panel says what is selected and what the sweep would take with it"
        (is (re-find #"Retract 1 sentex" (:body r)))
        (is (re-find #"lose their last witness" (:body r)))
        (is (re-find (re-pattern (name cP)) (:body r))))
      (testing "dependency-directedness is stated, not assumed"
        (is (re-find #"dependency-directed" (:body r))))
      (testing "and the GET wrote nothing"
        (is (v/believed? kb fa))
        (is (v/believed? kb ch))))))

(tu/deftest-kb the-retract-preview-lists-what-the-sweep-deletes-believed-or-not
  ;; `swept-by` reads no belief, because the sweep reads none: a derived sentex a
  ;; negation defeats is stored OUT, and it goes with its last witness all the same.
  ;; The preview lists it, dimmed, and the retraction deletes it.
  (tu/with-terms [aP cP X CxRetract]
    (v/assert-rule kb [(list aP '?x)] (list cP '?x) CxRetract {:direction :forward})
    (let [fa (v/assert kb (list aP X) CxRetract)
          ch (v/handle-of kb (list cP X) CxRetract)]
      (v/assert kb (list 'not (list cP X)) CxRetract {:strength :monotonic})
      (is (some? (v/sentex kb ch)) "the defeated conclusion stays stored")
      (is (not (v/believed? kb ch)) "and is not believed")
      (let [body (:body (GET "/retract" (str "handles=" fa)))
            row  (some #(when (str/includes? % (str "/sentex/" ch "\"")) %)
                       (re-seq #"(?s)<li>.*?</li>" body))]
        (is (re-find #"lose their last witness" body))
        (is (some? row) "the OUT conclusion is listed")
        (is (re-find #"badge-out" (str row)) "with the dimmed badge"))
      (POST "/retract" {"handles" (str fa)}
        {"host" "localhost:3000" "origin" "http://localhost:3000"})
      (is (nil? (v/sentex kb ch)) "and the sweep deletes it"))))

(tu/deftest-kb retracting-a-sentex-takes-its-consequences-with-it
  (tu/with-terms [aP cP X CxRetract]
    (v/assert-rule kb [(list aP '?x)] (list cP '?x) CxRetract {:direction :forward})
    (let [fa (v/assert kb (list aP X) CxRetract)
          ch (v/handle-of kb (list cP X) CxRetract)
          r  (POST "/retract" {"handles" (str fa)}
               {"host" "localhost:3000" "origin" "http://localhost:3000"})]
      (is (= 200 (:status r)))
      (is (re-find #"Retracted" (:body r)))
      (testing "both the premise and its solely-supported conclusion are gone"
        (is (nil? (v/sentex kb fa)))
        (is (nil? (v/sentex kb ch))))
      (testing "and every row that is actually gone is deleted out of band"
        (is (re-find (re-pattern (str "delete:\\[data-h=&apos;" fa "&apos;\\]")) (:body r)))
        (is (re-find (re-pattern (str "delete:\\[data-h=&apos;" ch "&apos;\\]")) (:body r))))
      (testing "and the panel says so rather than reloading the page"
        (is (nil? (get-in r [:headers "HX-Refresh"])))))))

(tu/deftest-kb a-cross-origin-retract-is-refused
  (tu/with-terms [aP X CxRetract]
    (let [fa (v/assert kb (list aP X) CxRetract)
          r  (POST "/retract" {"handles" (str fa)}
               {"host" "localhost:3000" "origin" "http://evil.example"})]
      (is (= 403 (:status r)))
      (is (v/believed? kb fa) "nothing was torn down"))))

(deftest retraction-is-not-reachable-by-a-get
  (testing "the GET route previews only — a KB-changing verb is never a navigation"
    (let [r (GET "/retract" "handles=1")]
      (is (= 200 (:status r)))
      (is (not (re-find #"Retracted<" (:body r)))))))

(tu/deftest-kb a-stale-retract-answers-the-problem-not-a-success-panel
  ;; The page rendered while the handle was live and somebody else retracted it — the
  ;; POST then names a handle the KB no longer stores.  The write is preceded by the
  ;; `check-edit` round-trip every other write post makes, so the answer is the problem
  ;; (`:unknown-handle`) rather than a success-styled "Retracted 0 sentexes" — and
  ;; rather than `edit`'s own refusal, which the browser has no middleware to catch.
  (tu/with-terms [aP X CxRetract]
    (let [fa (v/assert kb (list aP X) CxRetract)]
      (v/retract! kb fa)
      (let [r (POST "/retract" {"handles" (str fa)}
                {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (= 200 (:status r)) "a refusal is a panel, not an error status")
        (testing "the panel reports the problem in check-edit's vocabulary"
          (is (re-find #"Not retracted" (:body r)))
          (is (re-find #"unknown-handle" (:body r)))
          (is (re-find #"Nothing was written" (:body r)))
          (is (not (re-find #"Retracted<" (:body r)))))))
    (testing "a live selection still retracts as before"
      (let [fb (v/assert kb (list aP X) CxRetract)
            r  (POST "/retract" {"handles" (str fb)}
                 {"host" "localhost:3000" "origin" "http://localhost:3000"})]
        (is (= 200 (:status r)))
        (is (re-find #"Retracted" (:body r)))
        (is (nil? (v/sentex kb fb)))))))

;; ---- the removed list, and putting a removal back --------------------------

(def ^:private same-origin {"host" "localhost:3000" "origin" "http://localhost:3000"})

(defn- noted-with
  "The removal noted for the test KB whose sentence mentions `term`."
  [kb term]
  (some #(when (str/includes? (:sentence %) (name term)) %)
        (removed/entries (#'web/removed-owner kb))))

(tu/deftest-kb a-retraction-is-noted-and-put-back-from-the-removed-list
  (tu/with-terms [aP X CxRemoved]
    (let [fa (v/assert kb (list aP X) CxRemoved {:strength :monotonic})]
      (POST "/retract" {"handles" (str fa)} same-origin)
      (is (nil? (v/sentex kb fa)))
      (let [e (noted-with kb X)]
        (is (some? e) "the retraction noted what it took")
        (is (= (pr-str CxRemoved) (:context e)))
        (is (= :monotonic (:strength e)))
        (is (= :retract (:via e)))
        (is (re-find (re-pattern (name X)) (:body (GET "/removed"))) "the page lists it")
        (let [r (POST "/removed/restore" {"id" (:id e)} same-origin)
              h (v/handle-of kb (list aP X) CxRemoved)]
          (is (= 200 (:status r)))
          (is (re-find #"Put back in" (:body r)))
          (is (some? h) "the sentence is stored again")
          (is (= :monotonic (:strength (v/sentex kb h))) "with the strength it had")
          (is (nil? (noted-with kb X)) "and is off the list"))))))

(tu/deftest-kb a-removal-put-back-twice-is-refused-the-second-time
  (tu/with-terms [aP X CxRemoved]
    (let [fa (v/assert kb (list aP X) CxRemoved)]
      (POST "/retract" {"handles" (str fa)} same-origin)
      (let [id (:id (noted-with kb X))]
        (POST "/removed/restore" {"id" id} same-origin)
        (is (re-find #"not on the list any more"
                     (:body (POST "/removed/restore" {"id" id} same-origin))))))))

(tu/deftest-kb an-edit-notes-the-sentences-it-replaced
  (tu/with-terms [aP X Y CxRemoved]
    (let [fa (v/assert kb (list aP X) CxRemoved)]
      (POST "/edit" {"handles" (str fa) "text" (edit-text CxRemoved (list aP Y))} same-origin)
      (is (nil? (v/sentex kb fa)))
      (is (= :edit (:via (noted-with kb X)))))))

(tu/deftest-kb a-kb-s-removed-list-lists-no-removal-from-another-kb
  ;; per row: a removal from `kb` is absent from the other KB's page, for two KBs no
  ;; catalog entry holds and for two entries of one name
  (let [other (v/open-kb tu/plain-memory-space)
        page  #(:body ((web/app other) {:request-method :get :uri "/removed"}))]
    (try
      (doseq [row [:unregistered :one-name]]
        (when (= :one-name row)
          (cat/register! "rl-a" "One name" kb)
          (cat/register! "rl-b" "One name" other))
        (tu/with-terms [aP X CxRemoved]
          (POST "/retract" {"handles" (str (v/assert kb (list aP X) CxRemoved))} same-origin)
          (is (= [true false] [(some? (noted-with kb X)) (str/includes? (page) (name X))])
              (name row))))
      (finally
        (cat/reset-registry!)
        (v/clear! other)))))

(tu/deftest-kb copy-seeds-the-assert-form-with-a-stored-sentex
  (tu/with-terms [aP X CxRemoved]
    (let [fa   (v/assert kb (list aP X) CxRemoved {:strength :monotonic})
          body (:body (GET "/assert" (str "copy=" fa)))]
      (is (re-find (re-pattern (str ">\\(" (name aP) " " (name X) "\\)</textarea>")) body))
      (is (re-find (re-pattern (str "value=\"" (name CxRemoved) "\"")) body))
      (is (re-find #"<input checked=\"checked\" id=\"assert-mono\"" body))))
  (testing "a handle that does not read is a 400"
    (is (= 400 (:status (GET "/assert" "copy=x"))))))

(tu/deftest-kb a-sentex-offers-copy-edit-and-remove
  (tu/with-terms [aP X CxRemoved]
    (let [fa (v/assert kb (list aP X) CxRemoved)]
      (doseq [body [(:body (GET (str "/sentex/" fa)))
                    (:body (GET "/sentex-actions" (str "h=" fa)))]]
        (is (str/includes? body (str "href=\"/assert?copy=" fa "\"")))
        (is (str/includes? body (str "hx-get=\"/edit?handles=" fa "\"")))
        (is (str/includes? body (str "hx-get=\"/retract?handles=" fa "\"")))))
    (is (= 400 (:status (GET "/sentex-actions" "h=x"))))))

;; ---- a selected row that stays ------------------------------------------
;;
;; `retract!` takes a handle's premise mark and sweeps what then has no witness, so a
;; handle that is derived stays stored and believed however it is selected.  Every answer
;; the page gives about such a handle — the confirmation, the retract POST, the editor's
;; lookahead and its Save — says it stays, and no row of a stored sentence is swapped out.

(defn- row-swap
  "The out-of-band `style` swap addressing `h`'s rows in `body`, or nil."
  [body style h]
  (re-find (re-pattern (str style ":\\[data-h=&apos;" h "&apos;\\]")) body))

(tu/deftest-kb a-derived-row-is-said-to-stay-and-no-answer-calls-it-retracted
  (tu/with-terms [aP cP X Y CxRetract]
    (v/assert-rule kb [(list aP '?x)] (list cP '?x) CxRetract {:direction :forward})
    (let [_  (v/assert kb (list aP X) CxRetract)
          ch (v/handle-of kb (list cP X) CxRetract)]
      (is (and (some? ch) (not (v/premise? kb ch))) "the rule derived the consequent")
      (testing "the confirmation says it stays, why, and offers no retraction"
        (let [body (:body (GET "/retract" (str "handles=" ch)))]
          (is (re-find #"Stays" body))
          (is (re-find #"derived, not asserted" body))
          (is (str/includes? body (str "href=\"/why/" ch "\"")))
          (is (not (re-find #"hx-post=\"/retract\"" body)))
          (is (not (re-find #"Nothing else rests on them" body)))))
      (testing "the retract POST reports nothing retracted and swaps no row out"
        (let [body (:body (POST "/retract" {"handles" (str ch)} same-origin))]
          (is (re-find #"Nothing retracted" body))
          (is (not (re-find #"Retracted<" body)))
          (is (nil? (row-swap body "delete" ch)))
          (is (v/believed? kb ch))))
      (testing "the editor's lookahead counts it as staying, not as retracted"
        (let [body (:body (POST "/edit/preview"
                            {"handles" (str ch) "text" (edit-text CxRetract (list cP Y))}))]
          (is (re-find #"0 retracted" body))
          (is (re-find #"1 stays" body))))
      (testing "a Save beside it asserts the new line and keeps the row"
        (let [body (:body (POST "/edit" {"handles" (str ch)
                                         "text" (edit-text CxRetract (list cP Y))}
                            same-origin))
              cy   (v/handle-of kb (list cP Y) CxRetract)]
          (is (re-find #"1 asserted · 0 retracted" body))
          (is (some? cy) "the new sentence is asserted")
          (is (v/believed? kb ch) "and the derived one is still believed")
          (is (nil? (row-swap body "delete" ch)))
          (testing "the new sentence is listed in the panel, not swapped into the row"
            (is (str/includes? body (str "/sentex/" cy)))
            (is (nil? (row-swap body "outerHTML" ch))))
          (v/retract! kb cy))))))

(tu/deftest-kb an-asserted-and-derivable-row-loses-its-premise-mark-and-stays-on-the-page
  (tu/with-terms [aP cP X Y CxRetract]
    (v/assert-rule kb [(list aP '?x)] (list cP '?x) CxRetract {:direction :forward})
    (let [_  (v/assert kb (list aP X) CxRetract)
          ch (v/assert kb (list cP X) CxRetract)]
      (is (= ch (v/handle-of kb (list cP X) CxRetract)))
      (is (v/premise? kb ch) "asserted as well as derived")
      (testing "the confirmation says it stays on its derivation before the reader confirms"
        (let [body (:body (GET "/retract" (str "handles=" ch)))]
          (is (re-find #"Stays" body))
          (is (re-find #"asserted, and derived as well" body))
          (is (re-find #"hx-post=\"/retract\"" body) "taking the premise mark is a write")))
      (testing "the retract POST says it is still stored and re-renders its row"
        (let [body (:body (POST "/retract" {"handles" (str ch)} same-origin))]
          (is (re-find #"Nothing retracted" body))
          (is (re-find #"no longer asserted" body))
          (is (nil? (row-swap body "delete" ch)))
          (is (re-find (re-pattern (str "data-h=\"" ch "\"[^>]*hx-swap-oob=\"outerHTML:\\[data-h=&apos;"
                                        ch "&apos;\\]"))
                       body)
              "its own row is re-rendered in place, its badge now reading derived")
          (is (v/believed? kb ch))
          (is (not (v/premise? kb ch)))))
      (testing "a Save over it once asserted again keeps the row and counts nothing retracted"
        (v/assert kb (list cP X) CxRetract)
        (let [body (:body (POST "/edit" {"handles" (str ch)
                                         "text" (edit-text CxRetract (list cP Y))}
                            same-origin))
              cy   (v/handle-of kb (list cP Y) CxRetract)]
          (is (re-find #"0 retracted" body))
          (is (re-find #"no longer asserted" body))
          (is (nil? (row-swap body "delete" ch)))
          (is (v/believed? kb ch))
          (v/retract! kb cy))))))

;; ---- forward chaining, and what a load did ----------------------------

(deftest the-stats-page-reports-and-triggers-forward-chaining
  (let [body (:body (GET "/stats"))]
    (is (re-find #"Forward chaining" body))
    (is (re-find #"run" body))
    (is (re-find #"dropped for a definitional breach" body))
    (testing "the trigger is a POST form, never a link"
      (is (re-find #"hx-post=\"/chain\"" body))
      (is (not (re-find #"href=\"/chain\"" body))))))

(tu/deftest-kb running-forward-chaining-reports-what-it-derived
  ;; **Which** of the two pages answers is a property of the machine, not of the engine: a
  ;; run that settles inside the fast path answers with the stats it changed, and one that
  ;; outlasts it answers with the screen watching it (`jobs/fast-path-ms`, docs/web.md).
  ;; Asserting the first alone is a race, and one lost only under a loaded box — so what is
  ;; asserted here is what holds either way, plus the count once the job has settled.
  (let [before (:runs (v/chain-stats kb) 0)
        r      (POST "/chain" {} {"host" "localhost:3000" "origin" "http://localhost:3000"})]
    (is (= 200 (:status r)))
    (is (re-find #"Forward chaining derived|<h2>Jobs</h2>" (:body r))
        "the stats it changed, or the screen watching it")
    (jobs/wait (:id (jobs/latest :chain)))
    (is (= (inc before) (:runs (v/chain-stats kb))) "one run, whichever page answered")
    (let [body (:body (GET "/stats"))]
      (is (re-find #"Statistics" body) "and the result is on the page it changed")
      (is (re-find #"runs so far; the last derived" body)))))

(deftest a-cross-origin-chain-is-refused
  (is (= 403 (:status (POST "/chain" {} {"host" "localhost:3000"
                                         "origin" "http://evil.example"})))))

(deftest a-bound-the-page-cannot-read-refuses-rather-than-chaining-unbounded
  ;; `max-derivations` reaching the job as nil means *no bound*, and a value that does not
  ;; parse reaches it as nil too — so the one parameter whose absence is unbounded work is
  ;; the one a typo silently removes.  Refused, with the parameter and the value named.
  (let [origin {"host" "localhost:3000" "origin" "http://localhost:3000"}]
    (doseq [uri ["/chain" "/funnel"]]
      (testing (str uri " refuses a bound that is not a number")
        (let [r (POST uri {"max-derivations" "abc"} origin)]
          (is (= 400 (:status r)))
          (is (re-find #"<code>max-derivations</code>" (:body r)))
          (is (re-find #"abc" (:body r)))
          (is (re-find #"fixpoint" (:body r))
              "and says that leaving it out is what asks for unbounded work")))
      (testing (str uri " refuses a bound below one, which is not a bound either")
        (is (= 400 (:status (POST uri {"max-derivations" "0"} origin))))))
    (testing "a real bound still runs, and so does no bound at all"
      (is (= 200 (:status (POST "/chain" {"max-derivations" "5"} origin))))
      (jobs/wait (:id (jobs/latest :chain)))
      (is (= 200 (:status (POST "/chain" {} origin))))
      (jobs/wait (:id (jobs/latest :chain))))))

(tu/deftest-kb a-strength-the-class-does-not-name-is-refused-rather-than-read-as-known-true
  ;; The control is a checkbox, so the value was read for *presence* — and any value at all
  ;; then asserted `{:strength :monotonic}`, `strength=default` included, which is the one
  ;; value a caller could send meaning the opposite.  Held to the class `core/assert` and
  ;; the CLI hold a caller to.
  (tu/with-terms [likesOf Alice Bob CxStrength]
    (let [origin {"host" "localhost:3000" "origin" "http://localhost:3000"}
          post   (fn [s] (POST "/assert" {"text" (pr-str (list likesOf Alice Bob))
                                          "ctx"  (str CxStrength)
                                          "strength" s}
                           origin))]
      (testing "a value outside the class names itself, and stores nothing"
        (let [r (post "very")]
          (is (= 400 (:status r)))
          (is (re-find #"<code>strength</code>" (:body r)))
          (is (re-find #"very" (:body r)))
          (is (re-find #"monotonic" (:body r)) "the refusal names what would have been legal")
          (is (empty? (v/sentexes-matching kb (list likesOf Alice Bob) CxStrength)))))
      (testing "the class's other member is read as itself rather than as known-true"
        (is (= 200 (:status (post "default"))))
        (is (= :default (:strength (v/sentex kb (v/handle-of kb (list likesOf Alice Bob)
                                                             CxStrength))))))
      (testing "and the value the form actually submits still asserts known-true"
        (v/retract! kb (v/handle-of kb (list likesOf Alice Bob) CxStrength))
        (is (= 200 (:status (post "monotonic"))))
        (is (= :monotonic (:strength (v/sentex kb (v/handle-of kb (list likesOf Alice Bob)
                                                               CxStrength)))))))))

;; ---- the served handler: the Host allowlist wraps every route ------------
;;
;; `web/app` is the routing half and what every other test here drives — what gets
;; *served* is `web/handler`, which adds the `Host` allowlist.  These build the
;; wrapped value, because the wrap is what they are about: `same-origin?` folds under
;; DNS rebinding (the attacker's page is genuinely same-origin with a domain that
;; re-resolved to 127.0.0.1), and `host-allowed?` is the check that does not.

(tu/deftest-kb no-other-site-can-frame-a-page
  ;; A framed page's POST carries this origin, so the origin check cannot tell a click
  ;; the operator meant from one another site's overlay steered.
  (let [served (web/handler kb)]
    (doseq [uri ["/" "/kbs" "/no-such-route"]]
      (let [hs (:headers (served {:request-method :get :uri uri :headers {"host" "localhost"}}))]
        (is (= "DENY" (get hs "X-Frame-Options")) uri)
        (is (= "frame-ancestors 'none'" (get hs "Content-Security-Policy")) uri)))))

(tu/deftest-kb the-served-handler-refuses-a-rebound-host-on-every-route
  (let [served (web/handler kb)]
    (testing "a GET under a rebound Host is refused — reading the KB is what rebinding is for"
      (let [r (served {:request-method :get :uri "/"
                       :headers {"host" "evil.example.com"}})]
        (is (= 400 (:status r)))
        (is (re-find #"unrecognized Host" (:body r)))))
    (testing "a write route is refused the same way, before it writes — and with a
              matching Origin, which is precisely the header pair rebinding forges"
      (let [n (v/sentex-count kb)
            r (served {:request-method :post :uri "/chain" :scheme :http
                       :headers {"host"   "evil.example.com"
                                 "origin" "http://evil.example.com"}})]
        (is (= 400 (:status r)))
        (is (= n (v/sentex-count kb)) "forward chaining never ran")))
    (testing "the browser's own names still pass"
      (doseq [h ["localhost:3000" "127.0.0.1:3000" "[::1]:3000"]]
        (is (= 200 (:status (served {:request-method :get :uri "/"
                                     :headers {"host" h}})))
            h)))
    (testing "no Host at all passes by design — a non-browser client, and what makes
              driving bare `web/app` elsewhere in this namespace equivalent"
      (is (= 200 (:status (served {:request-method :get :uri "/"})))))))

;; ---- -main's argument grammar --------------------------------------------

(deftest a-truncated-listen-flag-is-refused-not-bound-wide
  ;; The stake: `run-jetty` treats a nil `:host` as the wildcard address, and
  ;; `guard/allowed-hosts` treats a nil listen host as `::any` — so a `--listen`
  ;; whose address was lost to a truncated command line would bind the browser's
  ;; unauthenticated write routes on every network interface with the rebinding guard off,
  ;; while the public-bind warning gives the impression that the operator asked for it.
  (testing "absent, the browser binds loopback"
    (is (= "127.0.0.1" (:host (#'web/parse-args [])))))
  (testing "present with an address, it binds that address"
    (is (= "0.0.0.0" (:host (#'web/parse-args ["--listen" "0.0.0.0"])))))
  (testing "present with nothing after it, it is refused"
    (let [e (is (thrown? clojure.lang.ExceptionInfo (#'web/parse-args ["--listen"])))]
      (is (= :unknown-option (:type (ex-data e))))
      (is (= "--listen" (:flag (ex-data e))))))
  (testing "--port with no value, or a non-number, is refused the same way"
    (is (thrown? clojure.lang.ExceptionInfo (#'web/parse-args ["--port"])))
    (let [e (is (thrown? clojure.lang.ExceptionInfo (#'web/parse-args ["--port" "eighty"])))]
      (is (= :unknown-option (:type (ex-data e))))))
  (testing "a token the table does not know is refused, not skipped"
    (let [e (is (thrown? clojure.lang.ExceptionInfo (#'web/parse-args ["--liste" "0.0.0.0"])))]
      (is (= :unknown-option (:type (ex-data e))))
      (is (= "--liste" (:flag (ex-data e))))))
  (testing "--attach still parses, with and without the optional web port"
    ;; the bare-default port is whatever `default-port` reads, not a literal: a
    ;; developer with VAELII_WEB_PORT set in their shell must not fail this suite.
    (let [dflt (#'web/default-port)]
      (is (= {:host "127.0.0.1" :port dflt :attach ["h" 4200]}
             (select-keys (#'web/parse-args ["--attach" "h" "4200"]) [:host :port :attach])))
      (is (= {:host "127.0.0.1" :port 8080 :attach ["h" 4200]}
             (select-keys (#'web/parse-args ["--attach" "h" "4200" "8080"]) [:host :port :attach])))
      (is (= {:host "0.0.0.0" :port dflt :attach ["h" 4200]}
             (select-keys (#'web/parse-args ["--attach" "h" "4200" "--listen" "0.0.0.0"])
                          [:host :port :attach]))))))

(deftest an-address-bind-requires-the-token-and-then-presents-it
  ;; The browser has the daemon's problem and the same answer: `/edit` writes belief and
  ;; two routes (`/kbs/export`, `/kbs/load`) write the host filesystem, so naming an address requires `VAELII_API_TOKEN` — refused at start,
  ;; `guard/require-token!`, which `vaelii.guard-test` asserts on its own.  What is the
  ;; browser's alone is the second half: with the token set, a public bind serves behind
  ;; it, and the loopback default is untouched.
  (let [served (fn [host token]
                 (#'web/with-token (fn [_] {:status 200 :body "page"}) host token))
        get*   (fn [h] (h {:request-method :get :uri "/" :headers {}}))]
    (testing "loopback is unchanged whether or not a token is set"
      (is (= 200 (:status (get* (served "127.0.0.1" nil)))))
      (is (= 200 (:status (get* (served "127.0.0.1" "s3cret"))))
          "a token a daemon on this machine needs is not a password on the browser"))
    (testing "a public bind answers 401 without the header"
      (let [h (served "0.0.0.0" "s3cret")
            r (get* h)]
        (is (= 401 (:status r)))
        (is (= "Bearer" (get-in r [:headers "WWW-Authenticate"])))
        (is (re-find #"VAELII_API_TOKEN" (:body r))
            "the refusal names the variable, since that is what the operator has to set")
        (is (= 200 (:status (h {:request-method :get :uri "/"
                                :headers {"authorization" "Bearer s3cret"}})))
            "and serves the page with it")))
    (testing "there is no open public bind to reach — the start refused it first"
      (is (thrown? clojure.lang.ExceptionInfo
                   (guard/require-token! "browser" "0.0.0.0" nil))))
    (testing "and `start` refuses it as `-main` does, before anything binds"
      (let [r (try (web/start nil {:port 0 :host "0.0.0.0" :token nil})
                   (catch clojure.lang.ExceptionInfo e e))]
        (when (instance? org.eclipse.jetty.server.Server r)
          (.stop ^org.eclipse.jetty.server.Server r))
        (is (= :unauthorized (:type (ex-data r))))))
    (testing "the public handler refuses an address with no token, and serves behind one"
      (is (= :unauthorized (:type (tu/refusal-data #(web/handler nil {:host "0.0.0.0" :token nil})))))
      (is (= 401 (:status (get* (web/handler nil {:host "0.0.0.0" :token "s3cret"}))))))))

(deftest the-web-port-variable-moves-main-and-not-only-the-repl-browser
  ;; `dev-repl` read VAELII_WEB_PORT and `-main` did not, while the docs said the
  ;; variable moves "it" off 3000 without saying which.  A variable that is honoured
  ;; by one entry point and ignored by the other reads as set and lands on 3000 —
  ;; which is how an operator asking for a spare port takes the default one instead.
  ;; A JVM cannot set its own environment, so the property is the testable half of
  ;; the same read (docs/catalog.md's `vaelii.kb.path` shape).
  ;;
  ;; The variable **wins over the property**, so a shell that has one exported does not
  ;; put the two property arms out of reach: `env-port` folds it into what each arm
  ;; expects, and the test asserts the same eight things either way.  Guarding the arms
  ;; with `when-not` instead left the count a function of the operator's shell — and
  ;; guarded only the two arms that would have failed loudly, so a run with the variable
  ;; set was red on the other three regardless.
  (let [prop     "vaelii.web.port"
        prior    (System/getProperty prop)
        env-port (try (some-> (System/getenv "VAELII_WEB_PORT") Long/parseLong int)
                      (catch NumberFormatException _ nil))]
    (try
      (System/clearProperty prop)
      (testing "no property set, and the port is 3000 — or the variable, if a shell set one"
        (is (= (or env-port 3000) (#'web/default-port)))
        (is (= (or env-port 3000) (:port (#'web/parse-args [])))))
      (testing "the default source moves the port -main takes"
        (System/setProperty prop "3311")
        (is (= (or env-port 3311) (#'web/default-port)))
        (is (= (or env-port 3311) (:port (#'web/parse-args []))))
        (is (= (or env-port 3311) (:port (#'web/parse-args ["--listen" "0.0.0.0"])))))
      (testing "an explicit --port still wins over it"
        (System/setProperty prop "3311")
        (is (= 8080 (:port (#'web/parse-args ["--port" "8080"]))))
        (is (= 8080 (:port (#'web/parse-args ["--attach" "h" "4200" "8080"])))))
      (testing "a value that does not parse falls through rather than failing startup"
        (System/setProperty prop "notanumber")
        (is (= (or env-port 3000) (#'web/default-port))))
      (testing "and says so, naming the source"
        (System/setProperty prop "30o0")
        (let [logged (atom [])]
          (binding [trove/*log-fn* (fn [_ns _coords _level id payload]
                                     (swap! logged conj [id (force payload)]))]
            (#'web/default-port))
          (is (some (fn [[id p]] (and (= ::web/bad-port id)
                                      (re-find #"vaelii\.web\.port is \"30o0\"" (:msg p))))
                    @logged))))
      (testing "so does a number no port has, rather than overflowing an int or reaching Jetty"
        (doseq [v ["99999999999" "70000" "-5"]]
          (System/setProperty prop v)
          (is (= (or env-port 3000) (#'web/default-port)) v)))
      (finally
        (if prior (System/setProperty prop prior) (System/clearProperty prop))))))

(deftest the-kbs-page-renders-its-available-list-and-says-when-it-was-cut
  ;; The Available list is built from `catalog/sources`, whose search-path probe caps
  ;; at `max-discovered`.  A cap nobody is told about reads as "this machine has no
  ;; other KBs" — the one answer a KB list must not give by accident — so the note is
  ;; the half this asserts, and the page rendering at all is the half that was
  ;; previously untested.
  (testing "the page renders, with a card per source"
    (let [r (GET "/kbs")]
      (is (= 200 (:status r)))
      (is (str/includes? (:body r) "Available"))
      (is (str/includes? (:body r) "Knowledge bases"))))
  (testing "an uncut probe says nothing about a cut"
    (with-redefs [cat/sources (fn [] (with-meta [] {:truncated []}))]
      (is (not (str/includes? (:body (GET "/kbs")) "are not shown")))))
  (testing "a cut probe names the directory and the number passed over"
    ;; `sources` is a plain var the page derefs, so redefining it reaches the call
    (with-redefs [cat/sources (fn [] (with-meta []
                                       {:truncated [{:dir "/some/kbs"
                                                     :passed-over 51
                                                     :probed cat/max-discovered}]}))]
      (let [body (:body (GET "/kbs"))]
        (is (str/includes? body "/some/kbs"))
        (is (str/includes? body "51 more are not shown"))
        (is (str/includes? body (str "first " cat/max-discovered " entries")))))))

;; ---- the daemon protocol, served over the active KB ----------------------

(defn- post-op
  "POST `{:op :args}` to `app` with the headers a native client sends, and answer the
  parsed EDN reply with its status."
  [app op args]
  (let [body (pr-str {:op op :args (vec args)})
        resp (app {:request-method :post :uri "/op"
                   :headers {"content-type" "application/edn"}
                   :body (java.io.ByteArrayInputStream. (.getBytes ^String body "UTF-8"))})]
    (assoc (edn/read-string (:body resp)) :status (:status resp))))

(deftest the-browser-serves-the-daemon-protocol-over-its-active-kb
  ;; A native client connects to a running browser as it connects to `vaelii.serve`, so
  ;; the browser answers the same two routes with the same handler, over the KB it shows.
  (testing "GET /health answers the daemon's EDN"
    (let [r (GET "/health")]
      (is (= 200 (:status r)))
      (is (= {:ok true} (edn/read-string (:body r))))))
  (testing "POST /op runs an op from the daemon's table against the browser's KB"
    (let [r (post-op *app* :term-count [])]
      (is (= 200 (:status r)))
      (is (true? (:ok r)))
      (is (= (v/term-count tu/*kb*) (:result r)))))
  (testing "the daemon's guards come with it: no EDN content type is a 415"
    (let [resp (*app* {:request-method :post :uri "/op"
                       :headers {"content-type" "text/plain"}
                       :body (java.io.ByteArrayInputStream. (.getBytes "{:op :term-count}" "UTF-8"))})]
      (is (= 415 (:status resp)))
      (is (= :not-edn (:type (edn/read-string (:body resp)))))))
  (testing "an unknown op is the daemon's typed 400"
    (is (= [400 :unknown-op] ((juxt :status :type) (post-op *app* :no-such-op []))))))

(deftest the-browser-refuses-an-op-it-cannot-run-safely
  (testing "a browser attached to a remote daemon sends the caller to that daemon"
    ;; `acc/remote` opens no socket until a call, and the refusal precedes any call
    (let [r (post-op (web/app (acc/remote "127.0.0.1" 1)) :term-count [])]
      (is (= [404 :not-found false] ((juxt :status :type :ok) r)))
      (is (str/includes? (:error r) "--attach"))))
  (testing "a KB a job is writing refuses every KB op, since the job does not take the monitor"
    (with-redefs [cat/write-blocked? (constantly true)]
      (is (= [409 :still-loading] ((juxt :status :type) (post-op *app* :term-count []))))))
  (testing "a KB being exported refuses every op"
    (with-redefs [cat/exporting-kb? (constantly true)]
      (is (= [409 :still-exporting] ((juxt :status :type) (post-op *app* :term-count [])))))))

(deftest the-browser-answers-its-catalog-and-jobs-over-the-protocol
  ;; `:kbs` and `:jobs` are the process's own state, which a daemon serving one KB has
  ;; none of: what a client polls while a load runs, from the endpoint it queries on
  (cat/register! "wt-op-catalog" "Listed over the protocol" tu/*kb*)
  (try
    (testing ":kbs answers each entry with its status and the live stored count, and no KB"
      (let [{:keys [status ok result]} (post-op *app* :kbs [])
            entry (first (filter #(= "wt-op-catalog" (:key %)) (:entries result)))]
        (is (= [200 true] [status ok]))
        (is (pos? (get-in result [:heap :max])))
        (is (= (v/sentex-count tu/*kb*) (:sentexes entry)))
        (is (not (contains? entry :kb)))))
    (testing ":jobs answers the registry"
      (is (= [200 true []] ((juxt :status :ok :result) (post-op *app* :jobs [])))))
    (testing "both answer while a job writes the active KB, when every KB op is refused"
      (with-redefs [cat/write-blocked? (constantly true)]
        (is (= 200 (:status (post-op *app* :kbs []))))
        (is (= 200 (:status (post-op *app* :jobs []))))))
    (testing "neither takes args, and the unknown-op list names both"
      (is (= [400 :bad-args] ((juxt :status :type) (post-op *app* :kbs [1]))))
      (is (every? (set (:ops (post-op *app* :no-such-op []))) [:kbs :jobs :term-count])))
    (finally (cat/reset-registry!))))

(deftest a-changed-kb-file-syncs-the-loaded-kbs-on-the-next-request
  (let [mtimes (atom {"core.txt" 1})
        calls  (atom [])
        busy?  (atom false)]
    (with-redefs [web/kb-file-mtimes (fn [] @mtimes)
                  cat/held-premises   (constantly nil)
                  cat/sync-loaded!   (fn []
                                       (swap! calls conj @mtimes)
                                       (when @busy? (throw (ex-info "busy" {:type :job-busy})))
                                       :job)]
      (let [h (#'web/kb-file-syncing (constantly {:status 200}))]
        (h {})
        (swap! mtimes assoc "core.txt" 2)
        (reset! busy? true)
        (h {})
        (reset! busy? false)
        (h {})
        (h {})
        (testing "nothing before a change, a retry after a busy writer, then nothing again"
          (is (= [{"core.txt" 2} {"core.txt" 2}] @calls)))))))

(deftest a-write-to-the-starter-is-written-back-after-a-non-get-request
  (let [mtimes  (atom {"core.txt" 1})
        held    (atom 0)
        backs   (atom [])
        writer  (atom nil)
        status  (atom :running)]
    (with-redefs [web/kb-file-mtimes (fn [] @mtimes)
                  cat/sync-loaded!   (constantly :sync-job)
                  cat/held-premises   (fn [k] (is (= "starter" k)) (swap! held inc))
                  cat/write-back!    (fn [_ base] (swap! backs conj base) [(+ 10 base) nil])
                  jobs/writer        (fn [] @writer)
                  jobs/job           (fn [_] {:status @status})]
      (let [h   (#'web/kb-file-syncing (constantly {:status 200}))
            get {:request-method :get}
            put {:request-method :post}]
        (h get)
        (h get)
        (h put)
        (reset! writer :a-job)
        (h put)
        (reset! writer nil)
        (h put)
        (testing "the first request reads the starter, and each non-GET one compares with the last reading"
          (is (= [1 11] @backs)))
        (swap! mtimes assoc "core.txt" 2)
        (h put)
        (h put)
        (testing "nothing is compared while the file sync runs"
          (is (= [1 11] @backs)))
        (reset! status :done)
        (h put)
        (testing "a finished sync takes a fresh reading, which the next comparison starts from"
          (is (= [1 11 2] @backs)))))))

;; ---- the term bar: rename, copy, remove -----------------------------------

(defn- term-op [params] (POST "/term-op" params same-origin))

(tu/deftest-kb a-term-page-carries-the-term-bar-and-its-panel-writes-nothing
  (tu/with-terms [aP X CxTermOp]
    (let [h    (v/assert kb (list aP X) CxTermOp)
          page (:body (GET "/term" (str "q=" X)))]
      (doseq [op ["rename" "copy" "remove"]]
        (is (str/includes? page (str "/term-op?op=" op "&amp;q=" X))))
      (is (re-find #">Rename</button>" page) "the button names the operation, no ellipsis")
      (is (re-find #"<a class=\"button\" href=\"/assert\?q=[^\"]+\">Assert</a>" page)
          "the Assert button sits in the term bar")
      (is (not (re-find #"or merge" page)))
      (let [panel (:body (GET "/term-op" (str "op=remove&q=" X)))]
        (is (re-find #"1 asserted sentex " panel))
        (is (re-find #"Remove 1<" panel))
        (is (re-find #"hx-confirm=\"Remove [^\"]*1 asserted sentex will be retracted" panel)
            "a remove asks once more in a browser dialog"))
      (is (re-find #"hx-confirm=\"Rename" (:body (GET "/term-op" (str "op=rename&q=" X)))))
      (is (not (re-find #"hx-confirm" (:body (GET "/term-op" (str "op=copy&q=" X)))))
          "a copy removes nothing, so its own button is enough")
      (is (some? (v/sentex kb h)) "the panel is a read"))))

(tu/deftest-kb a-shipped-term-gets-no-rename-or-remove-button
  (doseq [op ["rename" "remove"]]
    (let [panel (:body (GET "/term-op" (str "op=" op "&q=genl")))]
      (is (re-find #"named by the shipped ontology" panel))
      (is (not (re-find #"hx-post=\"/term-op\"" panel)))))
  (is (= 400 (:status (term-op {"op" "remove" "q" "genl"})))))

(defn- name-status [op term to]
  (:body (GET "/term-op/name" (str "op=" op "&q=" term "&to=" to))))

(tu/deftest-kb the-new-name-is-checked-as-it-is-typed
  (tu/with-terms [aP X Y CxTermOp]
    (let [h (v/assert kb (list aP X) CxTermOp)
          z (tu/tmp-ind "Fresh")]
      (v/assert kb (list aP Y) CxTermOp)
      (is (re-find #"is a new term" (name-status "rename" X z)))
      (is (re-find #"exists, so this merges" (name-status "rename" X Y)))
      (is (re-find #"Compatible" (name-status "rename" X Y)))
      (is (re-find #"exists: the copies join" (name-status "copy" X Y)))
      (is (re-find #"keeps its role" (name-status "rename" X "lowercasename")))
      (is (re-find #"its own name" (name-status "rename" X X)))
      (is (re-find #"Not a term name" (name-status "rename" X "%28")))
      (is (= "" (name-status "rename" X "")))
      (is (= 400 (:status (GET "/term-op/name" (str "op=remove&q=" X "&to=" Y)))))
      (is (some? (v/sentex kb h)) "the check is a read"))))

(tu/deftest-kb two-disjoint-types-are-not-compatible-to-merge
  (tu/with-terms [a_t b_t CxTermOp]
    (doseq [s [(list 'genl a_t 'thing) (list 'genl b_t 'thing) (list 'disjoint a_t b_t)]]
      (v/assert kb s CxTermOp))
    (let [b (name-status "rename" a_t b_t)]
      (is (re-find #"Not compatible" b))
      (is (re-find #"are disjoint" b)))))

(tu/deftest-kb renaming-a-term-rewrites-every-asserted-sentex-that-mentions-it
  (tu/with-terms [aP bP X Y CxTermOp]
    (let [z  (tu/tmp-ind "Renamed")
          h1 (v/assert kb (list aP X) CxTermOp {:strength :monotonic})
          h2 (v/assert kb (list bP Y X) CxTermOp)
          r  (term-op {"op" "rename" "q" (str X) "to" (str z)})]
      (is (= 200 (:status r)))
      (is (re-find #"Restated 2 premises and retracted 2" (:body r)))
      (is (nil? (v/sentex kb h1)))
      (is (nil? (v/sentex kb h2)))
      (let [n1 (v/handle-of kb (list aP z) CxTermOp)]
        (is (some? n1))
        (is (= :monotonic (:strength (v/sentex kb n1))) "the strength is carried"))
      (is (some? (v/handle-of kb (list bP Y z) CxTermOp))))))

(tu/deftest-kb renaming-into-an-existing-term-merges-the-two
  (tu/with-terms [aP X Y CxTermOp]
    (v/assert kb (list aP X) CxTermOp)
    (let [hy (v/assert kb (list aP Y) CxTermOp)]
      (term-op {"op" "rename" "q" (str X) "to" (str Y)})
      (is (nil? (v/handle-of kb (list aP X) CxTermOp)))
      (is (= hy (v/handle-of kb (list aP Y) CxTermOp)) "the shared sentence is the one Y had"))))

(tu/deftest-kb copying-a-term-leaves-the-original
  (tu/with-terms [aP X CxTermOp]
    (let [z (tu/tmp-ind "Copied")
          h (v/assert kb (list aP X) CxTermOp)]
      (term-op {"op" "copy" "q" (str X) "to" (str z)})
      (is (some? (v/sentex kb h)))
      (is (some? (v/handle-of kb (list aP z) CxTermOp))))))

(tu/deftest-kb removing-a-term-retracts-its-sentexes-and-notes-them
  (tu/with-terms [aP bP X CxTermOp]
    (let [h1 (v/assert kb (list aP X) CxTermOp)
          h2 (v/assert kb (list bP X X) CxTermOp)
          r  (term-op {"op" "remove" "q" (str X)})]
      (is (re-find #"Retracted 2 premises" (:body r)))
      (is (nil? (v/sentex kb h1)))
      (is (nil? (v/sentex kb h2)))
      (is (= :term (:via (noted-with kb X)))))))

(tu/deftest-kb a-cancelled-term-operation-rolls-back-and-says-so
  (doseq [op ["rename" "remove"]]
    (tu/with-terms [aP X CxTermOp]
      (let [z  (tu/tmp-ind "Renamed")
            h  (v/assert kb (list aP X) CxTermOp)
            go (promise)
            id (#'web/term-op-job kb op X (when (= "rename" op) z) (fn [f] @go (f)))]
        (is (jobs/cancel! id))
        (deliver go true)
        (let [j (jobs/wait id)]
          (testing op
            (is (= :cancelled (:status j)))
            (is (re-find #"rolled back, nothing changed" (str (:error j))))
            (is (some? (v/sentex kb h)))
            (is (empty? (v/find-sentexes kb z)))))))))

(tu/deftest-kb a-browser-attached-to-a-daemon-runs-no-term-operation
  (tu/with-terms [aP X CxTermOp]
    (let [z      (tu/tmp-ind "Renamed")
          h      (v/assert kb (list aP X) CxTermOp)
          server (serve/start kb {:port 0 :token nil})]
      (try
        (let [app   (web/app (acc/remote "localhost" (serve/port server)))
              panel (:body (app {:request-method :get :uri "/term-op"
                                 :query-string (str "op=rename&q=" X)}))
              r     (app {:request-method :post :uri "/term-op" :scheme :http
                          :headers same-origin
                          :params {"op" "rename" "q" (str X) "to" (str z)}})]
          (is (re-find #"this browser reads a daemon" panel))
          (is (not (re-find #"hx-post=\"/term-op\"" panel)))
          (is (= 400 (:status r)))
          (is (re-find #"held by a daemon" (:body r))))
        (finally (.stop ^org.eclipse.jetty.server.Server server)))
      (is (some? (v/sentex kb h)))
      (is (empty? (v/find-sentexes kb z))))))

(tu/deftest-kb a-new-name-spelled-for-another-role-is-refused
  (tu/with-terms [aP X CxTermOp]
    (let [h (v/assert kb (list aP X) CxTermOp)]
      (is (= 400 (:status (term-op {"op" "rename" "q" (str X) "to" "lowercasename"}))))
      (is (= 400 (:status (term-op {"op" "rename" "q" (str X) "to" (str X)}))))
      (is (= 400 (:status (term-op {"op" "explode" "q" (str X)}))))
      (is (some? (v/sentex kb h)) "nothing was written"))))

;; ---- a page load that reads long ----------------------------------------

(deftest a-long-page-load-is-answered-with-a-waiting-page-and-listed-on-jobs
  (let [old     (System/getProperty "vaelii.browser.detach-ms")
        release (promise)
        calls   (atom 0)
        detach! #(System/setProperty "vaelii.browser.detach-ms" (str %))]
    (try
      (with-redefs [web/stats-page (fn [& _]
                                     (swap! calls inc)
                                     @release
                                     {:status 200 :headers {} :body "stats done"})]
        (detach! 30)
        (let [r      (GET "/stats")
              cookie {"cookie" (some-> (get-in r [:headers "Set-Cookie"]) str
                                       (str/split #";") first)}
              id     (second (re-find #"/inflight/poll\?id=([0-9a-f-]+)" (:body r)))
              poll   #(GET "/inflight/poll" (str "id=" id))]
          (detach! Long/MAX_VALUE)
          (is (str/includes? (:body r) "Still reading"))
          (is (some? id))
          (is (= 204 (:status (poll))) "nothing while it reads")
          (is (str/includes? (:body (GET "/jobs")) "Pages still reading"))
          (deliver release true)
          (while (= 204 (:status (poll)))
            (Thread/sleep 10))
          (is (= "true" (get-in (poll) [:headers "HX-Refresh"])) "a reload once it is done")
          (is (= "stats done" (:body (GET "/stats" nil cookie))))
          (is (= 1 @calls) "answered from the finished read, not read again")))
      (finally
        (deliver release true)
        (if old
          (System/setProperty "vaelii.browser.detach-ms" old)
          (System/clearProperty "vaelii.browser.detach-ms"))))))

;; ---- each assertion about a term, shown once by index ----------------------

(defn- badges
  "How many handle badges for handle `h` the page `body` draws."
  [body h]
  (count (re-seq (re-pattern (str "badge-link\" href=\"/sentex/" h "\"")) body)))

(defn- about-term
  "Every stored fact sentence naming `term` as a top-level argument."
  [kb term]
  (into #{}
        (comp (remove :antecedent)
              (map :sentence)
              (filter #(and (sequential? %) (some #{term} (rest %)))))
        (v/find-sentexes kb term)))

(defn- exactly-once-world!
  "A predicate `relP` with a sentence for each block part and beside them a refusal mark
  and a plain non-definitional fact."
  [kb relP relQ kindT]
  (doseq [s [(list 'unary_predicate kindT) (list 'genl kindT 'thing)
             (list 'binary_predicate relP) (list 'binary_predicate relQ)
             (list 'comment relP "A relation made up for this test.")
             (list 'arg relP 1 kindT) (list 'arg relP 2 kindT)
             (list 'argsGenl relP kindT) (list 'functionalInArg relP 2)
             (list 'interArgEqual relP 2 7 1 kindT)
             (list 'irreflexive relP) (list 'seeAlso relP relQ)
             (list 'not_assertible relP)
             (list 'implementationNote relP "a note no block part shows")]]
    (v/assert kb s 'CxUniverse)))

(defn- page-sections
  "A term page `body` split at its index section's heading: the part above it, which holds
  the Definition block, and the Sentexes by index section."
  [body]
  (let [i (str/index-of body "Sentexes by index")]
    [(subs body 0 i) (subs body i)]))

(tu/deftest-kb the-index-section-shows-each-assertion-about-its-term-exactly-once
  ;; Forced to the entailing reading: `(arg relP 1 kindT)` entails `(relation relP)` through
  ;; the shipped `(arg arg 1 relation)`, so `about-term` finds 14 sentences here and 13 under
  ;; `VAELII_ASSERTIVE_ARG_TYPES=0`, which would run two fewer assertions.
  (tu/with-terms [relP relQ kindT]
    (tu/with-entailing
      (exactly-once-world! kb relP relQ kindT)
      (let [[_ index] (page-sections (:body (GET "/term" (str "q=" (name relP)))))]
        (doseq [s (about-term kb relP)
                :let [h (v/handle-of kb s 'CxUniverse)]]
          (is (some? h) (pr-str s))
          (is (= 1 (badges index h)) (str (pr-str s) " is shown once by index")))))))

(tu/deftest-kb the-definition-block-restates-sentences-the-index-shows
  (tu/with-terms [relP relQ kindT]
    (exactly-once-world! kb relP relQ kindT)
    (let [[block index] (page-sections (:body (GET "/term" (str "q=" (name relP)))))]
      (doseq [s [(list 'interArgEqual relP 2 7 1 kindT) (list 'functionalInArg relP 2)]
              :let [h (v/handle-of kb s 'CxUniverse)]]
        (is (= [1 1] [(badges block h) (badges index h)])
            (str (pr-str s) " is in the block and in its index group"))))))
