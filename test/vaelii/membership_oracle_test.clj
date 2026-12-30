;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.membership-oracle-test
  "The membership readers against one from-scratch definition of a membership nogood.
  The definition forms each nogood from stored memberships and denials, `genl` and cover
  part edges, and separating declarations: `:disjoint`, `:diachronic`, `:supertype` and
  `:cover`.  `membership/term-nogoods` reads it unscoped; a reader reads the believed
  visible entries and declarations, holds climbs to the monotonic soundness rule, and
  reads the `siblingDisjointException` it believes.  The oracle compares the membership
  readers, `checks/disjoint-problems`, `checks/cover-problem` and
  `res/separation-denials`; a disagreement no scope explains fails the test."
  (:require [clojure.test :refer [deftest is]]
            [vaelii.core :as v]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.decide.membership :as membership]
            [vaelii.impl.except :as exc]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.ref.gen :as gen]
            [vaelii.test-util :as tu]))

;; ---- from-scratch reads ----------------------------------------------------

(defn- parse-membership
  "`[x t positive?]` for a fact sentence `(t x)` or `(not (t x))` of plain symbols, else
  nil."
  [s]
  (when (seq? s)
    (let [neg (sx/negation? s)
          b   (if neg (second s) s)]
      (when (and (seq? b) (= 2 (count b)))
        (let [[t x] b]
          (when (and (sx/plain-symbol? t) (not= 'not t) (sx/plain-symbol? x))
            [x t (not neg)]))))))

(defn- stored-entries
  "Every stored membership or denial of `x`, belief unread, as
  `{:handle h :type t :context c :positive? p}`."
  [kb x]
  (let [recs (:records kb)]
    (into []
          (keep (fn [h]
                  (when-let [sx (p/get-sentex recs h)]
                    (when-let [[x' t pos] (parse-membership (:sentence sx))]
                      (when (= x x')
                        {:handle h :type t :context (:context sx)
                         :positive? pos :sentence (:sentence sx)})))))
          (reads/as-stored-unary-with-arg-global (:index kb) x))))

(defn- believed-entries
  "`stored-entries` of `x` the reader at `context` believes and sees, excluding the
  spellings `context` has retired."
  [kb x context]
  (let [recs (:records kb)
        kept (into #{}
                   (map first)
                   (res/without-retired
                    kb context
                    (keep (fn [e] (when-let [sx (p/get-sentex recs (:handle e))]
                                    [(:handle e) nil sx]))
                          (stored-entries kb x))))]
    (filterv #(and (contains? kept (:handle %))
                   (v/believed? kb (:handle %) context))
             (stored-entries kb x))))

(defn- stored-positive-decls
  "Every stored positive declaration sentence with functor `f`, belief unread, as sentex
  maps."
  [kb f]
  (filterv #(and (not (sx/negation? (:sentence %))) (sx/positive-fact? (:sentence %)))
           (v/sentexes-with-functor kb f)))

(defn- active-decls
  "`stored-positive-decls` whose handle is IN in the network: the declarations the
  taxonomy holds unscoped."
  [kb f]
  (let [tms (reasoning/tms kb)]
    (filterv #(jtms/in? tms (:id %)) (stored-positive-decls kb f))))

(defn- believed-decls
  "`stored-positive-decls` the reader at `context` believes and sees."
  [kb f context]
  (filterv #(v/believed? kb (:id %) context) (stored-positive-decls kb f)))

(defn- cover-decl
  "`{:whole :parts :kind}` of a cover declaration sentex, or nil."
  [sx]
  (let [[f whole & parts] (:sentence sx)]
    (when (contains? '#{covering partition separating} f)
      {:whole whole :parts (vec parts) :kind (keyword (name f))})))

(defn- cover-edges
  "`{part #{whole}}` for the covers."
  [covers]
  (reduce (fn [m {:keys [whole parts]}]
            (reduce #(update %1 %2 (fnil conj #{}) whole) m parts))
          {} covers))

(defn- closure-fn
  "`t -> #{u}`: the reflexive transitive closure of `edges` (`{u #{v}}`)."
  [edges]
  (let [memo (volatile! {})]
    (fn [t]
      (if (contains? @memo t)
        (get @memo t)
        (let [seen (loop [seen #{t} stack [t]]
                     (if-let [u (peek stack)]
                       (let [vs (remove seen (get edges u))]
                         (recur (into seen vs) (into (pop stack) vs)))
                       seen))]
          (vswap! memo assoc t seen)
          seen)))))

(defn- decl-edges
  "`{u #{v}}` from the `genl` sentences `genls` and the covers `covers`."
  [genls covers]
  (let [g (reduce (fn [m sx]
                    (let [[_ u v] (:sentence sx)]
                      (if (and (symbol? u) (symbol? v))
                        (update m u (fnil conj #{}) v)
                        m)))
                  {} genls)]
    (merge-with into g (cover-edges covers))))

(defn- unscoped-reading
  "The candidate index's reading: every stored entry, every active declaration, the
  unscoped closure, no exception, no strength rule.  `:direct` is the direct edge map,
  `:edge-supporters` each edge's supporter handles, and `:cls` the holding-class read."
  [kb]
  (let [genls     (active-decls kb 'genl)
        cover-sxs (concat (active-decls kb 'covering) (active-decls kb 'partition)
                          (active-decls kb 'separating))
        covers    (vec (keep cover-decl cover-sxs))
        edges     (closure-fn (decl-edges genls covers))
        direct    (decl-edges genls covers)
        edge-supporters
        (let [m (reduce (fn [m sx]
                          (let [[_ u v] (:sentence sx)]
                            (if (and (symbol? u) (symbol? v))
                              (update m [u v] (fnil conj #{}) (:id sx))
                              m)))
                        {} genls)]
          (reduce (fn [m [sx cv]]
                    (reduce (fn [m p] (update m [p (:whole cv)] (fnil conj #{}) (:id sx)))
                            m (:parts cv)))
                  m (map vector cover-sxs covers)))]
    {:kb kb
     :up edges
     :mono-up edges
     :direct direct
     :edge-supporters edge-supporters
     :cls (res/holding-class kb)
     :terms (into #{} (mapcat (fn [[u vs]] (into [u] vs))) direct)
     :disjoint (active-decls kb 'disjoint)
     :diachronic (active-decls kb 'diachronicallyDisjoint)
     :metatypes (active-decls kb 'disjoint_metatype)
     :members (fn [m] (active-decls kb m))
     :siblings (active-decls kb 'sibling_disjoint)
     :exceptions []
     :stored-exceptions (active-decls kb 'siblingDisjointException)
     :covers covers
     :covering-covers (filterv #(contains? #{:covering :partition} (:kind %)) covers)
     :monotonic-keys? (constantly true)}))

(defn- reader-reading
  "The reading at `context`: believed visible entries and declarations, the scoped
  closure, the believed `siblingDisjointException`s, and the strength rule at `context`."
  [kb context]
  (let [cls    (res/holding-class kb)
        mono?  (fn [h] (= :monotonic (cls h)))
        covers (vec (keep cover-decl (concat (believed-decls kb 'covering context)
                                             (believed-decls kb 'partition context)
                                             (believed-decls kb 'separating context))))
        genls  (believed-decls kb 'genl context)
        edges  (decl-edges genls covers)
        medges (decl-edges (filterv #(mono? (:id %)) genls)
                           (filterv #(mono? (:id %)) covers))]
    {:kb kb
     :context context
     :up (closure-fn edges)
     :mono-up (closure-fn medges)
     :disjoint (believed-decls kb 'disjoint context)
     :diachronic (believed-decls kb 'diachronicallyDisjoint context)
     :metatypes (believed-decls kb 'disjoint_metatype context)
     :members (fn [m] (believed-decls kb m context))
     :siblings (believed-decls kb 'sibling_disjoint context)
     :exceptions (believed-decls kb 'siblingDisjointException context)
     :stored-exceptions (active-decls kb 'siblingDisjointException)
     :covers covers
     :covering-covers (filterv #(contains? #{:covering :partition} (:kind %)) covers)
     :cls cls
     :monotonic-keys? (fn [k]
                        (if (= :member (first k))
                          (let [[_ m y] k]
                            (boolean
                             (some #(and (= :monotonic (cls (:id %)))
                                         (= (list m y) (:sentence %)))
                                   (believed-decls kb m context))))
                          true))}))

(defn- related?
  "Do the closures `up` relate `x` and `y` either way?"
  [up x y]
  (or (contains? (up x) y) (contains? (up y) x)))

(defn- exempted?
  "Does a `siblingDisjointException` in the reading exempt `x`, `y`?"
  [{:keys [exceptions]} x y]
  (boolean
   (some (fn [sx]
           (let [[_ a b] (:sentence sx)]
             (or (and (= a x) (= b y)) (and (= a y) (= b x)))))
         exceptions)))

(defn- declared-pair
  "The pair of a `(disjoint a b)` or `(diachronicallyDisjoint a b)` sentence, sorted by
  name."
  [sx]
  (let [[_ a b] (:sentence sx)] (if (neg? (compare (str a) (str b))) [a b] [b a])))

(defn- route-climbs [a x b y]
  (into [] (remove (fn [[s t]] (= s t))) [[a x] [b y]]))

(defn- separation-routes
  "Every route the reading's declarations separate `a` from `b` through, from scratch:
  the stated `disjoint`s, the metatypes, the sibling marks and the separating covers,
  each with its flat-cache keys and climbs.  A stated `disjoint` is not exempted; the
  three mark arms are.  Diachronic routes are `diachronic-routes`."
  [{:keys [up disjoint metatypes members siblings covers] :as reading} a b]
  (let [as (up a) bs (up b)
        unrel? (fn [x y] (and (not= x y) (not (related? up x y))))
        route (fn [ks x y links mark?]
                (cond-> {:keys ks :pair [x y]
                         :links (into [] (remove (fn [[s t]] (= s t))) links)}
                  mark? (assoc :mark? true)))
        climbs (fn [x y] (route-climbs a x b y))
        member-types (fn [m] (into #{} (map second) (map :sentence (members m))))]
    (concat
     (for [sx disjoint
           :let [[x y] (declared-pair sx)]
           :when (and (contains? as x) (contains? bs y) (not= x y))]
       (route #{[:disjoint #{x y}]} x y (climbs x y) false))
     (for [sx disjoint
           :let [[y x] (declared-pair sx)]
           :when (and (contains? as x) (contains? bs y) (not= x y))]
       (route #{[:disjoint #{x y}]} x y (climbs x y) false))
     (for [msx metatypes
           :let [m (second (:sentence msx))
                 ts (member-types m)]
           x ts y ts
           :when (and (contains? as x) (contains? bs y)
                      (unrel? x y) (not (exempted? reading x y)))]
       (route #{[:metatype m] [:member m x] [:member m y]} x y (climbs x y) true))
     (for [sx siblings
           :let [c (second (:sentence sx))]
           :when (contains? as c)
           x (up a) y (up b)
           :when (and (not= x c) (not= y c)
                      (contains? (up x) c) (contains? (up y) c)
                      (contains? as x) (contains? bs y)
                      (unrel? x y) (not (exempted? reading x y)))]
       (route #{[:sib-disjoint c]} x y (conj (climbs x y) [x c] [y c]) true))
     (for [cv covers
           :let [{:keys [whole parts kind]} cv]
           :when (not= kind :covering)
           x parts y parts
           :when (and (contains? as x) (contains? bs y)
                      (unrel? x y) (not (exempted? reading x y)))]
       (route #{[:cover [whole parts] kind]} x y (climbs x y) true)))))

(defn- diachronic-routes
  "Every `diachronicallyDisjoint` route the reading separates `a` from `b` through."
  [{:keys [up diachronic]} a b]
  (let [as (up a) bs (up b)]
    (for [sx diachronic
          :let [[x y] (declared-pair sx)]
          :when (and (contains? as x) (contains? bs y) (not= x y)
                     (not (related? up x y)))]
      {:keys #{[:diachronic #{x y}]} :pair [x y]
       :links (route-climbs a x b y)})))

(defn- plain-separated?
  "Does any plain separation route hold `a` and `b` apart at the reading?"
  [reading a b]
  (boolean (seq (separation-routes reading a b))))

(defn- diachronic-separated?
  "Does any `diachronicallyDisjoint` route hold `a` and `b` apart at the reading?"
  [reading a b]
  (boolean (seq (diachronic-routes reading a b))))

(defn- route-climbs-sound?
  "Does the reader reading hold `r`'s climbs from `a` and `b` to its separated pair
  `[x y]` at `:monotonic`?  The links a sibling mark adds from the pair to the parent
  are not climbs to the separated pair, as `clashes/strict-separating-keys` reads them."
  [{:keys [mono-up]} a b r]
  (let [[x y] (:pair r)
        climbs (filter #{[a x] [b y]} (:links r))]
    (every? (fn [[sub super]] (contains? (mono-up sub) super)) climbs)))

(defn- route-sound?
  "Does the reader reading hold every link of `r` at `:monotonic` and every key through
  `monotonic-keys?`?"
  [{:keys [mono-up monotonic-keys?]} r]
  (and (every? (fn [[sub super]] (contains? (mono-up sub) super)) (:links r))
       (every? monotonic-keys? (:keys r))))

(defn- denied-part-handles
  "The handles that deny the cover part `p` for term `x` in `reading`, as
  `{:denials #{d} :memberships #{h}}`: a denial of a type at or above `p`, or a
  membership of another type `s'` a plain separation holds apart from `p`.  `reader?`
  holds the denial's climb and the separation's route to the soundness rule."
  [{:keys [up mono-up] :as reading} pos neg s p reader?]
  (let [denials (filterv (fn [{:keys [type]}]
                           (and (contains? (up p) type)
                                (or (not reader?)
                                    (contains? (mono-up p) type))))
                         neg)
        members (filterv (fn [{:keys [type]}]
                           (and (not= type s)
                                (if reader?
                                  (some #(route-sound? reading %)
                                        (separation-routes reading type p))
                                  (plain-separated? reading type p))))
                         pos)]
    {:denials (into #{} (map :handle) denials)
     :memberships (into #{} (map :handle) members)}))

(defn- combinations [colls]
  (reduce (fn [acc c] (for [xs acc x c] (conj xs x))) [[]] colls))

(def ^:private cover-kind :cover)

(defn- cover-nogoods
  "The `:cover` nogoods of term `x` in `reading` over the entries `pos`/`neg`: for each
  held type `s` and cover over it, each choice of one denier per part that takes no two
  members of one type, held or denied.  A choice of memberships of one type `t` takes any
  of them where a stored `siblingDisjointException` names a supertype of `s` and one of
  `t`.  `reader?` reads
  the soundness rule on the membership's climb to the whole and on each denier."
  [{:keys [up mono-up covering-covers stored-exceptions] :as reading} pos neg reader?]
  (for [{:keys [whole parts]} covering-covers
        h pos
        :let [s (:type h)]
        :when (and (contains? (up s) whole)
                   (or (not reader?) (contains? (mono-up s) whole)))
        :let [per (for [p parts]
                    (let [{:keys [denials memberships]}
                          (denied-part-handles reading pos neg s p reader?)]
                      (into denials memberships)))]
        :when (every? seq per)
        combo (combinations per)
        :let [ms   (into #{(:handle h)} combo)
              keys (keep #(when (ms (:handle %)) [(:type %) (:positive? %)]) (concat pos neg))
              [[t held?] & more] (distinct (remove #{[s true]} keys))
              exempt? (and held? (not more)
                           (some (fn [sx]
                                   (let [[_ a b] (:sentence sx)]
                                     (or (and ((up s) a) ((up t) b)) (and ((up s) b) ((up t) a)))))
                                 stored-exceptions))]
        :when (or (empty? keys) (apply distinct? keys) exempt?)]
    {:members ms :kind cover-kind}))

(defn- nogoods-of
  "The membership nogoods of term `x` in `reading` over the entries `entries`, from
  scratch.  `reader?` reads the monotonic soundness rule and the reader's diachronic time
  meet (`nat/times-meet?`)."
  [reading _x entries reader?]
  (let [pos   (filterv :positive? entries)
        neg   (filterv (complement :positive?) entries)
        by-t  (group-by :type pos)
        types (keys by-t)
        uniq  (fn [ngs] (distinct (map (fn [ng] (update ng :members #(into #{} %))) ngs)))
        sep?  (fn [a b]
                (some #(if reader?
                         (route-climbs-sound? reading a b %)
                         true)
                      (separation-routes reading a b)))
        dsep? (fn [a b]
                (some #(if reader?
                         (route-climbs-sound? reading a b %)
                         true)
                      (diachronic-routes reading a b)))
        dis   (for [a types b types
                    :when (neg? (compare (str a) (str b)))
                    :when (sep? a b)
                    h1 (by-t a) h2 (by-t b)]
                {:members #{(:handle h1) (:handle h2)} :kind :disjoint})
        dia   (for [a types b types
                    :when (neg? (compare (str a) (str b)))
                    :when (and (dsep? a b)
                               (not (sep? a b)))
                    h1 (by-t a) h2 (by-t b)
                    :when (or (not reader?)
                              (nat/times-meet? (:kb reading) (:context h1) (:context h2)
                                               (:context reading)))]
                {:members #{(:handle h1) (:handle h2)} :kind :diachronic})
        sups  (for [q (keys (group-by :type neg))
                    d (filter #(= q (:type %)) neg)
                    s types
                    :when (and (not= s q)
                               (contains? ((:up reading) s) q)
                               (or (not reader?)
                                   (contains? ((:mono-up reading) s) q)))
                    h (by-t s)]
                {:members #{(:handle h) (:handle d)} :kind :supertype})
        held  (into #{} (map :members) (concat dis sups))]
    (concat (uniq dis) (uniq dia) (uniq sups)
            (when (or (seq neg) (< 1 (count types)))
              (->> (cover-nogoods reading pos neg reader?)
                   (remove #(contains? held (:members %)))
                   uniq)))))

(defn- reached-types-def
  "The types of term `x` a separation or `diachronicallyDisjoint` declaration reaches
  over the unscoped reading: a supertype of the type is named by a declaration, or a
  `diachronicallyDisjoint` declaration reaches a subtype partner."
  [reading all-types types-of-x]
  (if (next types-of-x)
    (let [{:keys [up disjoint diachronic metatypes members siblings covers]} reading
          members-of (fn [m] (into #{} (map second) (map :sentence (members m))))
          named? (fn [t]
                   (let [as (up t)]
                     (or (some (fn [sx]
                                 (let [[x y] (declared-pair sx)]
                                   (or (contains? as x) (contains? as y))))
                               disjoint)
                         (some (fn [sx]
                                 (let [m (second (:sentence sx))
                                       ts (members-of m)]
                                   (some as ts)))
                               metatypes)
                         (some (fn [sx] (contains? as (second (:sentence sx)))) siblings)
                         (some (fn [cv]
                                 (let [{:keys [parts kind]} cv]
                                   (and (not= kind :covering)
                                        (some as parts))))
                               covers)
                         ;; diachronic partners: a declared partner's subtype not
                         ;; genl-related to t
                         (some (fn [sx]
                                 (let [[x y] (declared-pair sx)]
                                   (some (fn [[side other]]
                                           (when (contains? as side)
                                             (some (fn [u]
                                                     (and (not (related? up t u))
                                                          (contains? (up u) other)))
                                                   all-types)))
                                         [[x y] [y x]])))
                               diachronic))))]
      (into #{} (filter named?) types-of-x))
    #{}))

;; ---- worlds ----------------------------------------------------------------

(defn- pick [^java.util.Random rng coll] (nth (vec coll) (.nextInt rng (count coll))))
(defn- chance [^java.util.Random rng p] (< (.nextDouble rng) p))
(defn- strength [^java.util.Random rng] (if (chance rng 0.4) :monotonic :default))

(defn- gen-world
  "A seeded world of two type chains `a0..a2`, `b0..b2`, a cover whole, a metatype, two
  individuals and three contexts: `genl` edges, covers, separations, metatype members,
  sibling marks and exceptions, memberships and denials at random contexts and strengths."
  [^java.util.Random rng]
  (let [a     (vec (for [i (range 3)] (tu/fresh-term :type (str "ta" i))))
        b     (vec (for [i (range 3)] (tu/fresh-term :type (str "tb" i))))
        whole (tu/fresh-term :type "whole_t")
        meta  (tu/fresh-term :type "meta_t")
        inds  (vec (for [i (range 2)] (tu/fresh-term :individual (str "Ind" i))))
        ctxs  (vec (for [i (range 3)] (tu/fresh-term :context (str "CxO" i))))
        [c0 c1 c2] ctxs
        wr    (fn [s c k] {:sentence s :context c :strength k})
        M     :monotonic
        base  (concat
               [(wr (list 'genlCx c0 'CxUniverse) 'CxUniverse M)
                (wr (list 'genlCx c1 c0) 'CxUniverse M)
                (wr (list 'genlCx c2 c0) 'CxUniverse M)]
               (for [chain [a b], i (range 1 3)]
                 (wr (list 'genl (chain i) (chain (.nextInt rng i)))
                     (pick rng ctxs) (strength rng)))
               ;; a cover of two parts under a fresh whole
               (let [kind (pick rng '[covering partition separating])]
                 [(wr (list kind whole (a 0) (b 0)) (pick rng ctxs) (strength rng))])
               ;; separations over unrelated types
               [(wr (list 'disjoint (pick rng a) (pick rng b)) (pick rng ctxs) (strength rng))
                (wr (list 'diachronicallyDisjoint (pick rng a) (pick rng b))
                    (pick rng ctxs) (strength rng))
                (wr (list 'sibling_disjoint (first a)) (pick rng ctxs) (strength rng))
                (wr (list 'siblingDisjointException (a 1) (b 1)) (pick rng ctxs) (strength rng))
                (wr (list 'disjoint_metatype meta) (pick rng ctxs) (strength rng))
                (wr (list meta (a 2)) (pick rng ctxs) (strength rng))
                (wr (list meta (b 2)) (pick rng ctxs) (strength rng))]
               ;; memberships and denials of the individuals
               (for [x inds, _ (range (inc (.nextInt rng 3)))
                     :let [t (pick rng (concat a b [whole]))
                           pos? (chance rng 0.65)
                           s (if pos? (list t x) (list 'not (list t x)))]]
                 (wr s (pick rng ctxs) (strength rng))))
        writes (vec (tu/shuffled rng base))
        ;; an except of the first positive membership, stated in a child context
        excepts (when-let [i (first (keep-indexed (fn [i w]
                                                    (when (and (seq? (:sentence w))
                                                               (not= 'not (first (:sentence w)))
                                                               (= 2 (count (:sentence w)))
                                                               (some #{(second (:sentence w))} inds))
                                                      i))
                                                  writes))]
                  [[i (pick rng [c1 c2])]])]
    {:types (vec (concat a b [whole meta]))
     :inds inds
     :contexts ctxs
     :writes writes
     :excepts excepts}))

(defn- load-world!
  "Assert `order` (a permutation of the world's writes) into a fresh KB, then its
  `except`s, and answer `{:kb :space}`."
  [world order]
  (let [loaded (gen/load-world! world order {})
        kb     (:kb loaded)]
    (doseq [[i c] (:excepts world)]
      (let [w (nth (:writes world) i)
            h (v/handle-of kb (:sentence w) (:context w))]
        (when h
          (try (v/assert kb (list 'except (list 'sentexHandle h)) c
                         {:strength :monotonic})
               (catch clojure.lang.ExceptionInfo _ nil)))))
    loaded))

;; ---- comparisons -----------------------------------------------------------

(defn- ng-pairs [ngs]
  (into #{} (map (fn [ng] [(:kind ng) (into #{} (:members ng))])) ngs))

(defn- candidate-nogoods [kb x]
  (nogoods-of (unscoped-reading kb) x (stored-entries kb x) false))

(defn- separation-denials-def
  "The handles of the memberships of `x` at `context` that deny `(not (t x))` off a
  separation under the monotonic soundness rule."
  [kb t x context]
  (let [reading (reader-reading kb context)
        entries (filterv :positive? (believed-entries kb x context))]
    (into #{}
          (keep (fn [e]
                  (let [s (:type e)]
                    (when (and (not= s t)
                               (some #(route-sound? reading %)
                                     (separation-routes reading s t)))
                      (:handle e)))))
          entries)))

(defn- entry-types
  "The types of the memberships `entries`, distinct, in name order."
  [entries]
  (->> entries (filter :positive?) (map :type) distinct (sort-by str)))

(defn- disjoint-check-def
  "The opposing membership handles `checks/disjoint-problems` should report for
  `sentence` asserted at `context`, as `{type -> #{handles}}` per violation kind."
  [kb sentence context]
  (when-let [[x t pos] (parse-membership sentence)]
    (when pos
      (let [reading (reader-reading kb context)
            entries (filterv (fn [e] (and (:positive? e)
                                          (not= (:handle e)
                                                (v/handle-of kb sentence context))))
                             (believed-entries kb x context))
            sound   (fn [a b routes]
                      (some #(route-climbs-sound? reading a b %) routes))
            plain   (filterv (fn [e]
                               (sound t (:type e) (separation-routes reading t (:type e))))
                             entries)
            dia     (filterv (fn [e]
                               (and (not (sound t (:type e)
                                                (separation-routes reading t (:type e))))
                                    (sound t (:type e)
                                           (diachronic-routes reading t (:type e)))
                                    (nat/times-meet? kb context (:context e) context)))
                             entries)]
        {:disjoint (into #{} (map :handle) plain)
         :diachronic (into #{} (map :handle) dia)}))))

(defn- engine-disjoint
  "The `:disjoint` and `:diachronic` violations `checks/disjoint-problems` reports for
  `sentence` at `context`, as `{kind #{handles}}`."
  [kb sentence context]
  (let [vs (@#'checks/disjoint-problems kb sentence context (kb/membership-reader kb context))]
    {:disjoint (into #{} (comp (filter #(= :disjoint (:type %))) (map :opposing-handle)) vs)
     :diachronic (into #{} (comp (filter #(= :diachronic (:type %))) (map :opposing-handle)) vs)}))

(defn- member-types-of
  "`[x positive-types negative-types]` for the member handles `members` of one term, or
  nil when some member is not a stored membership or denial of one term."
  [kb members]
  (let [recs (:records kb)
        es   (map #(some-> (p/get-sentex recs %) :sentence parse-membership) members)]
    (when (and (seq es) (every? some? es) (apply = (map first es)))
      [(ffirst es)
       (into (sorted-set) (keep (fn [[_ t pos]] (when pos t))) es)
       (into (sorted-set) (keep (fn [[_ t pos]] (when-not pos t))) es)])))

(defn- no-strength-reading
  "The reader reading at `context` without the monotonic soundness rule, as
  `tax/disjointness-test` reads a separation."
  [kb context]
  (let [r (reader-reading kb context)]
    (assoc r :mono-up (:up r) :monotonic-keys? (constantly true))))

(defn- content-key
  "The content key of handle `h`: its sentence and context, or the handle when no sentex
  is stored."
  [kb h]
  (if-let [sx (p/get-sentex (:records kb) h)]
    (nm/print-key [(:sentence sx) (:context sx)])
    (nm/print-key [nil h])))

(defn- content-sort
  "`hs` distinct in content order."
  [kb hs]
  (vec (sort-by #(content-key kb %) nm/compare-form (distinct hs))))

(defn- climbing-links
  "The links of `r` climbing from `a` to the pair's first type or from `b` to its second."
  [a b r]
  (let [[x y] (:pair r)]
    (filterv #(#{[a x] [b y]} %) (:links r))))

(defn- every-edge?
  "Do the supporters of every edge on every path from `s` up to `t` satisfy `ok?`, over
  the reading's direct edge graph?"
  [reading s t ok?]
  (let [{:keys [up direct edge-supporters terms]} reading
        below (into #{} (filter #(contains? (up %) t)) terms)
        vs-of (fn [u] (if (= u t) [] (filterv #(contains? below %) (get direct u))))]
    (loop [seen #{s} stack [s]]
      (if-let [u (peek stack)]
        (let [vs (vs-of u)]
          (if (every? (fn [v] (ok? (get edge-supporters [u v]))) vs)
            (let [fresh (remove seen vs)]
              (recur (into seen fresh) (into (pop stack) fresh)))
            false))
        true))))

(defn- held-climb?
  "Is every edge on every path from `s` to `t` supported at `:monotonic` alone?"
  [reading s t]
  (let [cls (:cls reading)]
    (every-edge? reading s t (fn [hs] (every? #(= :monotonic (cls %)) hs)))))

(defn- root-climb?
  "Has every edge on every path from `whole` to `y` a supporter stated in the root context?"
  [reading whole y]
  (let [cls  (:cls reading)
        recs (:records (:kb reading))]
    (every-edge? reading whole y
                 (fn [hs]
                   (some (fn [h]
                           (and (cls h)
                                (= sx/root-context (:context (p/get-sentex recs h)))))
                         hs)))))

(defn- route-covered?
  [reading s whole y]
  (and (held-climb? reading s y) (root-climb? reading whole y)))

(defn- kept-combinations
  "The products of `per` that hold no `:subsumed?` option without a `:live?` one."
  [per]
  (let [live (vec (reverse (reductions #(or %1 (boolean (some :live? %2))) false (reverse per))))]
    (map first
         (reduce (fn [acc [i opts]]
                   (for [[xs sub? live?] acc
                         o opts
                         :let [sub?  (or sub? (boolean (:subsumed? o)))
                               live? (or live? (boolean (:live? o)))]
                         :when (or live? (not sub?) (live (inc i)))]
                     [(conj xs o) sub? live?]))
                 [[[] false false]]
                 (map-indexed vector per)))))

(defn- cover-routes-def
  "The routes of a cover nogood over the positive types `pos` and negative types `neg`
  in the unscoped `reading`.  `cov?` is the route-covered test, or nil; `held?` the
  all-monotonic climb test, or `(constantly false)`."
  [reading cov? held? pos neg]
  (let [up (:up reading)]
    (distinct
     (for [s pos
           {:keys [whole parts kind]} (:covering-covers reading)
           :when (contains? (up s) whole)
           :let [cov (fn [y] (boolean (and cov? (contains? (up whole) y) (cov? s whole y))))
                 per (for [p (distinct parts)
                           :let [qs (filter #(contains? (up p) %) neg)]]
                       (if (some #{p} qs)
                         [{:links [[p p]]}]
                         (concat
                          (for [q qs]
                            (cond-> {:links [[p q]] :strict-links [[p q]]}
                              (and (not= q s) (cov q)) (assoc :subsumed? true)))
                          (for [d pos :when (not= d s)
                                r (separation-routes reading d p)
                                :let [cl (climbing-links d nil r)
                                      above? (cov (second (:pair r)))]]
                            (cond-> {:keys (:keys r) :links (:links r)
                                     :climbs cl
                                     :strict (filterv #(= :member (first %)) (:keys r))}
                              above? (assoc :subsumed? true)
                              (and (not above?) (not-every? held? cl)) (assoc :live? true))))))]
           :when (every? seq per)
           combo (kept-combinations per)]
       (let [up2    (when-not (= s whole) [[s whole]])
             strict (into (vec up2) (mapcat #(or (:strict-links %) (when (:keys %) (:links %))) combo))
             cl     (into (vec up2) (mapcat :climbs combo))]
         (cond-> {:keys  (into #{[:cover [whole parts] kind]} (mapcat :keys) combo)
                  :links (into [] (remove (fn [[a b]] (= a b)))
                               (cons [s whole] (mapcat :links combo)))}
           (seq strict) (assoc :strict-links strict)
           (seq cl) (assoc :climbs cl)
           (some (comp seq :strict) combo) (assoc :strict-keys (into #{} (mapcat :strict) combo))))))))

(defn- routes-def
  "Every route `membership/routes` gives `ng` over the unscoped `reading`; with
  `filtered?`, the placement's `:route-covered?` and `:held-climb?` rules apply, as in
  `membership/membership-routes`."
  [reading ng filtered?]
  (let [mt     (member-types-of (:kb reading) (:members ng))
        [_ pos neg] mt
        pos    (into (sorted-set) pos)
        neg    (into (sorted-set) neg)
        held-link? (if filtered? #(held-climb? reading (first %) (second %)) (constantly false))
        cov?   (when filtered? #(route-covered? reading %1 %2 %3))
        cover  (fn [] (cover-routes-def reading cov? held-link? pos neg))
        routes (case (:kind ng)
                 :disjoint
                 (when (= 2 (count pos))
                   (let [[a b] (seq pos)]
                     (concat (for [r (separation-routes reading a b)
                                   :let [cl (climbing-links a b r)]]
                               (cond-> r (seq cl) (assoc :climbs cl :strict-links cl)))
                             (cover))))
                 :diachronic
                 (when (= 2 (count pos))
                   (let [[a b] (seq pos)]
                     (concat (for [r (diachronic-routes reading a b)
                                   :let [cl (climbing-links a b r)]]
                               (cond-> (assoc r :diachronic true)
                                 (seq cl) (assoc :climbs cl :strict-links cl)))
                             (cover))))
                 :supertype
                 (when (and (= 1 (count pos)) (= 1 (count neg)))
                   (let [s (first pos) q (first neg)]
                     (cond->> (cover)
                       (contains? ((:up reading) s) q)
                       (cons {:keys #{} :links [[s q]] :strict-links [[s q]] :climbs [[s q]]}))))
                 :cover
                 (when (seq pos) (cover))
                 nil)]
    (if filtered?
      (mapv (fn [r]
              (let [cl (:climbs r)
                    d  (into #{} (filter held-link?) cl)]
                (if (seq d)
                  (let [less (fn [r k]
                               (let [v (into [] (remove d) (get r k))]
                                 (if (seq v) (assoc r k v) (dissoc r k))))]
                    (-> r (less :climbs) (less :strict-links)))
                  r)))
            routes)
      routes)))

(defn- route-norm
  "A route as its keys, pair and link, climb and strict sets."
  [r]
  (let [s (fn [x] (into #{} (or x [])))]
    [(into #{} (:keys r)) (:pair r) (s (:links r)) (s (:climbs r))
     (s (:strict-links r)) (s (:strict-keys r))]))

(defn- route-set [routes] (into #{} (map route-norm) routes))

(defn- other-arm-sets
  "The member sets the `:disjoint` and `:supertype` arms form over `entries` at the reader
  `reading`."
  [reading entries]
  (let [pos  (filterv :positive? entries)
        neg  (filterv (complement :positive?) entries)
        by-t (group-by :type pos)
        types (keys by-t)
        sep? (fn [a b] (some #(route-climbs-sound? reading a b %)
                             (separation-routes reading a b)))
        dis  (for [a types b types
                   :when (neg? (compare (str a) (str b)))
                   :when (sep? a b)
                   h1 (by-t a) h2 (by-t b)]
               #{(:handle h1) (:handle h2)})
        sups (for [q (keys (group-by :type neg))
                   d (filter #(= q (:type %)) neg)
                   s types
                   :when (and (not= s q)
                              (contains? ((:up reading) s) q)
                              (contains? ((:mono-up reading) s) q))
                   h (by-t s)]
               #{(:handle h) (:handle d)})]
    (into #{} (concat dis sups))))

(defn- whole-membership-handles
  "The handles `checks/membership-handles` names for `(whole x)` at `context`: the exact
  `(whole x)` memberships when one is believed, else one entailing membership, in content
  order."
  [kb reading x context whole]
  (let [up (:up reading)
        es (believed-entries kb x context)
        below (filterv (fn [e] (and (:positive? e) (contains? (up (:type e)) whole))) es)
        exact (filterv #(= whole (:type %)) below)]
    (content-sort kb (map :handle (if (seq exact) exact (take 1 (sort-by #(content-key kb (:handle %))
                                                                         nm/compare-form below)))))))

(defn- exempt-def
  "Does a `siblingDisjointException` exempt the membership nogood `members` at `context`:
  does the reader read a separation without the exception and none with it?  Two
  memberships are exempted when the unexempted reader separates their types and the
  exempted reader does not; a diachronic separation is not exempted.  A cover is exempted
  when the unexempted reader refutes it and the exempted reader does not."
  [kb context members]
  (let [tax  (reasoning/taxonomy kb)
        unsc (unscoped-reading kb)]
    (boolean
     (and (tax/sib-exceptions? tax)
          (when-let [[_ pos neg] (member-types-of kb members)]
            (let [rex     (no-strength-reading kb context)
                  r0      (assoc rex :exceptions [])
                  apart0? (fn [a b] (plain-separated? r0 a b))
                  apart?  (fn [a b] (plain-separated? rex a b))
                  convicted? (fn [apart-fn]
                               (some (fn [s]
                                       (some (fn [{:keys [whole parts]}]
                                               (and (contains? ((:up unsc) s) whole)
                                                    (every? (fn [p]
                                                              (or (some #(contains? ((:up unsc) p) %) neg)
                                                                  (some #(and (not= % s) (apart-fn % p)) pos)))
                                                            parts)))
                                             (:covering-covers unsc)))
                                     pos))]
              (cond
                (and (empty? neg) (= 2 (count pos) (count members))
                     (let [[a b] (seq pos)] (or (apart0? a b) (apart0? b a))))
                (let [[a b] (seq pos)]
                  (and (not (or (apart? a b) (apart? b a)))
                       (not (diachronic-separated? rex a b))
                       (not (diachronic-separated? rex b a))))

                (< 1 (count pos))
                (and (convicted? apart0?) (not (convicted? apart?)))

                :else false)))))))

(defn- cover-violation-def
  "The violation `checks/cover-problem` should return for `sentence` asserted at
  `context`, or nil: the first refuted cover over the reader's entries with the sentence
  as an entry, skipping a member set a `:disjoint` or `:supertype` nogood holds.
  `:opposing-handles` names every stored denier of the held type's parts and, for a
  denial sentence, every membership under the whole, in content order."
  [kb sentence context]
  (when-let [[x t pos] (parse-membership sentence)]
    (let [reading (reader-reading kb context)
          es      (believed-entries kb x context)
          new-e   {:handle ::new :type t :context context :positive? pos :sentence sentence}
          entries (vec (sort-by (fn [e] (nm/print-key [(:sentence e) (:context e)]))
                                nm/compare-form (conj es new-e)))
          pos-es  (filterv :positive? entries)
          neg-es  (filterv (complement :positive?) entries)
          other   (other-arm-sets reading entries)
          covers  (->> (concat
                        (for [e pos-es
                              cv (:covering-covers reading)
                              :when (contains? ((:up reading) (:type e)) (:whole cv))]
                          cv)
                        (when-not pos
                          (filter (fn [cv] (some #{t} (:parts cv))) (:covering-covers reading))))
                       (map (fn [cv] [(:whole cv) (vec (:parts cv))]))
                       distinct
                       (sort-by (fn [[whole parts]] (nm/print-key [whole parts])) nm/compare-form))
          refute  (fn [[whole parts]]
                    (let [parts (distinct parts)]
                      (some (fn [e]
                              (let [h (:handle e) s (:type e)]
                                (when (or (= s whole)
                                          (contains? ((:mono-up reading) s) whole))
                                  (let [per (for [p parts]
                                              (let [{:keys [denials memberships]}
                                                    (denied-part-handles reading pos-es neg-es s p true)]
                                                (when (or (seq denials) (seq memberships))
                                                  (content-sort kb (concat denials memberships)))))]
                                    (when (every? seq per)
                                      (let [combo (first (remove (fn [cs]
                                                                   (or (not (or (and pos (= h ::new))
                                                                                (some #{::new} cs)))
                                                                       (contains? other (into #{h} cs))))
                                                                 (combinations per)))]
                                        (when combo
                                          (let [all-deniers (mapcat
                                                             (fn [p]
                                                               (let [{:keys [denials memberships]}
                                                                     (denied-part-handles reading pos-es neg-es s p true)]
                                                                 (concat denials memberships)))
                                                             parts)
                                                opp (content-sort
                                                     kb
                                                     (concat (when-not pos
                                                               (whole-membership-handles
                                                                kb reading x context whole))
                                                             (remove #{::new}
                                                                     (cons h all-deniers))))]
                                            {:type cover-kind
                                             :sentence sentence
                                             :types (vec (cons whole parts))
                                             :opposing-handles opp}))))))))
                            pos-es)))]
      (some refute covers))))

(defn- compare-world
  "Every disagreement between the readers and the definition in one loaded KB, as a
  vector of maps `{:reader :input :expected :actual}`."
  [kb world]
  (let [c      (decide/synced kb)
        tax    (reasoning/taxonomy kb)
        w      (decide/unscoped-closures tax)
        recs   (:records kb)
        xs     (:inds world)
        cs     (:contexts world)
        ts     (:types world)
        out    (atom [])]
    (doseq [x xs]
      (let [def (ng-pairs (candidate-nogoods kb x))
            eng (ng-pairs (membership/nogoods-of c x))
            def-kind (into {} (map (fn [ng] [(into #{} (:members ng)) (:kind ng)]))
                           (candidate-nogoods kb x))]
        (when (not= def eng)
          (swap! out conj {:reader :term-nogoods :input x :expected def :actual eng}))
        (doseq [ng (membership/nogoods-of c x)
                :let [k (membership/kind-of w recs (:members ng))]
                :when (not= k (get def-kind (:members ng)))]
          (swap! out conj {:reader :kind-of :input (:members ng)
                           :expected (get def-kind (:members ng)) :actual k})))
      ;; routes of every kind, unfiltered and placement-filtered
      (let [reading (unscoped-reading kb)]
        (doseq [ng (membership/nogoods-of c x)]
          (let [ours   (route-set (routes-def reading ng false))
                theirs (route-set (membership/routes w recs ng))]
            (when (not= ours theirs)
              (swap! out conj {:reader :membership-routes :input [(:kind ng) (:members ng)]
                               :expected ours :actual theirs})))
          (let [ours   (route-set (routes-def reading ng true))
                theirs (route-set (membership/membership-routes kb w recs ng (res/holding-class kb)))]
            (when (not= ours theirs)
              (swap! out conj {:reader :placement-routes :input [(:kind ng) (:members ng)]
                               :expected ours :actual theirs})))))
      ;; reached types
      (let [reading (unscoped-reading kb)
            entries (stored-entries kb x)
            def     (reached-types-def reading ts (entry-types entries))
            eng     (or (membership/reached-types kb x) #{})]
        (when (not= def eng)
          (swap! out conj {:reader :reached-types :input x :expected def :actual eng}))))
    (doseq [context cs
            x xs]
      ;; separation denials
      (doseq [t ts]
        (let [def (separation-denials-def kb t x context)
              eng (into #{} (map :membership) (res/separation-denials kb t x context))]
          (when (not= def eng)
            (swap! out conj {:reader :separation-denials :input [t x context]
                             :expected def :actual eng}))))
      ;; exempt-at? for every candidate nogood
      (let [tax   (reasoning/taxonomy kb)
            recs  (:records kb)
            up    (tax/context-up tax context)
            hid   (exc/hidden-fn kb context)]
        (doseq [ng (membership/nogoods-of (decide/synced kb) x)]
          (let [def (exempt-def kb context (:members ng))
                eng (membership/exempt-at? tax recs (:members ng) up hid)]
            (when (not= def eng)
              (swap! out conj {:reader :exempt-at? :input [(:members ng) context]
                               :expected def :actual eng}))))))
    ;; assert-time checks over every stored membership and denial sentence
    (let [sents (into []
                      (comp (mapcat #(stored-entries kb %))
                            (map :sentence)
                            (distinct))
                      xs)]
      (doseq [s sents, context cs]
        (let [def (disjoint-check-def kb s context)
              eng (when (parse-membership s) (engine-disjoint kb s context))]
          (when (and def (not= def eng))
            (swap! out conj {:reader :disjoint-problems :input [s context]
                             :expected def :actual eng})))
        (let [def (cover-violation-def kb s context)
              eng (@#'checks/cover-problem kb s context some?)]
          (when (and (or def eng) (not= def (when eng (select-keys eng [:type :sentence :types :opposing-handles]))))
            (swap! out conj {:reader :cover-problem :input [s context]
                             :expected def
                             :actual (when eng (select-keys eng [:type :sentence :types :opposing-handles]))}))
          (let [def-ref (when (and def (empty? (:opposing-handles def))) def)
                eng-ref (@#'checks/cover-problem kb s context @#'checks/entry-refuses?)]
            (when (not= (some? def-ref) (some? eng-ref))
              (swap! out conj {:reader :cover-refusal :input [s context]
                               :expected (some? def-ref) :actual (some? eng-ref)}))))))
    @out))

;; ---- known divergences and the tests ---------------------------------------

(defn- sample-orders
  "Two arrival orders of each world."
  [world rng]
  (let [ws (:writes world)]
    (if (<= (count ws) 1)
      [ws]
      [ws (tu/shuffled rng ws)])))

(defn- sweep
  "Every disagreement over `n` worlds from `seed`."
  [seed n]
  (let [rng (java.util.Random. (long seed))
        ds  (atom [])]
    (dotimes [_ n]
      (let [world (gen-world rng)]
        (doseq [order (sample-orders world rng)]
          (let [loaded (load-world! world order)]
            (try
              (swap! ds into (compare-world (:kb loaded) world))
              (finally (gen/close-kb! loaded)))))))
    (vec (take 30 @ds))))

(deftest ^:slow the-membership-readers-agree-with-the-definition-over-generated-worlds
  (let [ds (sweep 20261221 40)]
    (is (empty? ds) (pr-str (take 5 ds)))))

(deftest the-membership-readers-agree-with-the-definition-sampled
  (let [ds (sweep 20261221 3)]
    (is (empty? ds) (pr-str (take 5 ds)))))

;; ---- directed witnesses ----------------------------------------------------

(deftest a-diachronic-pair-is-not-exempted-by-a-sibling-exception
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [da_t db_t DX]
      (let [U 'CxUniverse]
        (v/assert kb (list 'diachronicallyDisjoint da_t db_t) U {:strength :monotonic})
        (v/assert kb (list 'siblingDisjointException da_t db_t) U {:strength :monotonic})
        (let [ha (v/assert kb (list da_t DX) U)
              hb (v/assert kb (list db_t DX) U)
              tax (reasoning/taxonomy kb)
              up (tax/context-up tax U)
              hid (exc/hidden-fn kb U)]
          (is (false? (membership/exempt-at? tax (:records kb) #{ha hb} up hid)))
          (is (= [:diachronic] (mapv :kind (v/contradictions kb)))))))))

(deftest a-membership-of-the-held-type-denies-no-part
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t pa_t pb_t DX CxA CxB]
      (let [M {:strength :monotonic}]
        (v/assert kb (list 'genlCx CxB CxA) 'CxUniverse M)
        (v/assert kb (list 'partition whole_t pa_t pb_t) CxB M)
        (v/assert kb (list pa_t DX) CxA)
        (v/assert kb (list 'not (list pa_t DX)) CxB)
        (is (nil? (@#'checks/cover-problem kb (list pa_t DX) CxB some?)))))))

(deftest a-cover-part-supertype-of-the-asserted-membership-is-denied-by-a-separation
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t pa_t pb_t suba_t DX CxA CxB]
      (let [M {:strength :monotonic}]
        (v/assert kb (list 'genlCx CxB CxA) 'CxUniverse M)
        (v/assert kb (list 'partition whole_t pa_t pb_t) CxB M)
        (v/assert kb (list 'genl suba_t pa_t) CxB M)
        (v/assert kb (list whole_t DX) CxB M)
        (v/assert kb (list pb_t DX) CxB M)
        (let [v (@#'checks/cover-problem kb (list suba_t DX) CxB some?)]
          (is (some? v))
          (is (= "cover" (some-> v :type name))))))))

(deftest a-default-climb-is-no-disjointness-clash
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [da_t db_t ds_t DX]
      (let [U 'CxUniverse]
        (v/assert kb (list 'disjoint da_t db_t) U {:strength :monotonic})
        (v/assert kb (list 'genl ds_t da_t) U)
        (v/assert kb (list db_t DX) U {:strength :monotonic})
        (is (nil? (@#'checks/disjoint-problems kb (list ds_t DX) U (kb/membership-reader kb U))))
        (is (v/assert kb (list ds_t DX) U))
        (is (empty? (v/contradictions kb)))))))

(deftest a-membership-report-grounds-are-the-placement-routes
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [top_t other_t whole_t ps_t pd1_t pd2_t pp1_t pp2_t PX]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (doseq [[a b] [[ps_t whole_t] [whole_t top_t] [pd1_t other_t] [pd2_t other_t]]]
          (v/assert kb (list 'genl a b) U M))
        (v/assert kb (list 'disjoint top_t other_t) U M)
        (v/assert kb (list 'partition whole_t pp1_t pp2_t) U M)
        (doseq [t [ps_t pd1_t pd2_t]] (v/assert kb (list t PX) U M))
        (let [rs (concat (v/conflicts kb) (v/contradictions kb))
              r  (first (filter #(and (= :disjoint (:kind %))
                                      (= #{ps_t pd1_t} (into #{} (map (comp first :sentence) (:sides %)))))
                                rs))
              dsx (v/handle-of kb (list 'disjoint top_t other_t) U)]
          (is (some? r))
          (is (= #{dsx} (into #{} (map :handle) (:grounds r)))))))))

(deftest a-retired-membership-is-no-cover-entry
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t p1_t p2_t q_t Kip Kipper CxBase CxSub]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'genlCx CxSub CxBase) U M)
        (v/assert kb (list 'partition whole_t p1_t p2_t) CxBase M)
        (v/assert kb (list 'genl p1_t q_t) CxBase M)
        (v/assert kb (list whole_t Kip) CxBase M)
        (v/assert kb (list whole_t Kipper) CxBase M)
        (v/assert kb (list p1_t Kip) CxBase)
        (v/assert kb (list p1_t Kipper) CxBase)
        (v/assert kb (list 'equals Kip Kipper) CxSub M)
        (let [rep  (v/representative kb Kip CxSub)
              ret  (if (= rep Kip) Kipper Kip)
              hr   (v/handle-of kb (list p1_t rep) CxBase)
              hret (v/handle-of kb (list p1_t ret) CxBase)
              s    (list 'not (list q_t rep))
              v    (@#'checks/cover-problem kb s CxSub some?)]
          (is (some? hr))
          (is (some? hret))
          (is (some? v))
          (is (not (contains? (set (:opposing-handles v)) hret))
              "the retired spelling is no opposing handle")
          (is (contains? (set (:opposing-handles v)) hr)
              "the elected spelling is")
          (is (= (cover-violation-def kb s CxSub)
                 (select-keys v [:type :sentence :types :opposing-handles]))))))))

(deftest a-report-grounds-omit-a-mark-an-exception-exempts
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [c_t a_t b_t X]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'disjoint a_t b_t) U M)
        (v/assert kb (list 'sibling_disjoint c_t) U M)
        (v/assert kb (list 'genl a_t c_t) U M)
        (v/assert kb (list 'genl b_t c_t) U M)
        (v/assert kb (list a_t X) U)
        (v/assert kb (list b_t X) U)
        (let [r (first (filter #(= :disjoint (:kind %)) (v/contradictions kb)))
              gs (into #{} (map :sentence) (:grounds r))]
          (is (some? r))
          (is (contains? gs (list 'disjoint a_t b_t)))
          (is (contains? gs (list 'sibling_disjoint c_t))
              "without an exception the sibling mark is a ground"))
        (v/assert kb (list 'siblingDisjointException a_t b_t) U M)
        (let [r (first (filter #(= :disjoint (:kind %)) (v/contradictions kb)))
              gs (into #{} (map :sentence) (:grounds r))]
          (is (some? r))
          (is (= #{(list 'disjoint a_t b_t)} gs)
              "the exception at the vantage removes the mark route and its ground"))))))

(deftest a-report-grounds-name-the-member-pair-routes
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [a_t b_t c_t d_t e_t IndB CxA CxB CxC CxD]
      (let [M {:strength :monotonic} U 'CxUniverse]
        (v/assert kb (list 'covering a_t c_t d_t) CxB M)
        (v/assert kb (list 'genl b_t a_t) CxB)
        (v/assert kb (list 'disjoint a_t b_t) CxA M)
        (v/assert kb (list 'genl d_t c_t) CxB M)
        (v/assert kb (list 'disjoint b_t c_t) CxB M)
        (v/assert kb (list 'genlCx CxC CxB) U M)
        (v/assert kb (list 'genlCx CxC CxA) U M)
        (v/assert kb (list 'genlCx CxA U) U M)
        (v/assert kb (list c_t IndB) CxA M)
        (v/assert kb (list b_t IndB) CxA)
        (v/assert kb (list b_t IndB) CxB M)
        (v/assert kb (list 'not (list 'genl b_t a_t)) CxC M)
        (v/assert kb (list 'forced_monotonic_predicate b_t) U)
        (let [rs (concat (v/conflicts kb) (v/contradictions kb))]
          (is (= [[:disjoint 2] [:disjoint 2]] (map (juxt :kind (comp count :handles)) rs))
              "one report per b_t membership, and none holding both")
          (doseq [r rs
                  :let [gs (into #{} (map :sentence) (:grounds r))]]
            (is (contains? gs (list 'covering a_t c_t d_t)))
            (is (contains? gs (list 'disjoint b_t c_t)))
            (is (contains? gs (list 'disjoint a_t b_t))
                "the member-pair disjoint nogood's route names its separation too")))))))

(deftest a-supertype-report-names-no-edge-ground
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [s_t q_t X]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'genl s_t q_t) U M)
        (v/assert kb (list s_t X) U M)
        (v/assert kb (list 'not (list q_t X)) U M)
        (let [r (first (filter #(= :supertype (:kind %)) (v/conflicts kb)))]
          (is (some? r))
          (is (empty? (:grounds r))))))))

(deftest a-partition-cover-report-names-the-partition
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t p1_t p2_t DX]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'partition whole_t p1_t p2_t) U M)
        (v/assert kb (list whole_t DX) U M)
        (v/assert kb (list 'not (list p1_t DX)) U M)
        (v/assert kb (list 'not (list p2_t DX)) U M)
        (let [r (first (filter #(= :cover (:kind %))
                               (concat (v/conflicts kb) (v/contradictions kb))))
              gs (into #{} (map :sentence) (:grounds r))]
          (is (some? r))
          (is (contains? gs (list 'partition whole_t p1_t p2_t))))))))

(deftest a-separating-report-names-the-separating-declaration
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t p1_t p2_t DX]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'separating whole_t p1_t p2_t) U M)
        (v/assert kb (list p1_t DX) U M)
        (v/assert kb (list p2_t DX) U M)
        (let [r (first (filter #(= :disjoint (:kind %))
                               (concat (v/conflicts kb) (v/contradictions kb))))
              gs (into #{} (map :sentence) (:grounds r))]
          (is (some? r))
          (is (contains? gs (list 'separating whole_t p1_t p2_t))))))))

;; (partition whole ess tee), (covering ess p1 p2), tee disjoint from p1 and p2.  X holds
;; `ess` in CxUniverse and `tee` in CxA and CxB.
(deftest a-repeated-membership-is-a-candidate-while-an-exception-names-its-type
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t ess_t tee_t p1_t p2_t XX CxA CxB CxExc]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (doseq [s (concat [(list 'partition whole_t ess_t tee_t) (list 'covering ess_t p1_t p2_t)
                           (list 'disjoint tee_t p1_t) (list 'disjoint tee_t p2_t)]
                          (for [c [CxA CxB CxExc]] (list 'genlCx c U)))]
          (v/assert kb s U M))
        (let [he     (v/assert kb (list ess_t XX) U)
              hs     (mapv #(v/assert kb (list tee_t XX) % M) [CxA CxB])
              triple (into #{he} hs)
              put!   #(v/assert kb (list 'siblingDisjointException ess_t tee_t) CxExc M)
              read   (fn []
                       (let [eng (ng-pairs (membership/nogoods-of (decide/synced kb) XX))]
                         (is (= (ng-pairs (candidate-nogoods kb XX)) eng))
                         (contains? (into #{} (map second) eng) triple)))]
          (is (false? (read)) "no exception stored")
          (let [exc (put!)]
            (is (true? (read)) "stored, with no membership written after it")
            (v/retract! kb exc)
            (is (false? (read)) "withdrawn"))
          (put!)
          (is (true? (read)) "restored"))))))

(deftest a-two-membership-cover-nogood-is-exempted-by-a-sibling-exception
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [whole_t p1_t p2_t c_t d_t DX]
      (let [U 'CxUniverse M {:strength :monotonic}]
        (v/assert kb (list 'partition whole_t p1_t p2_t) U M)
        (v/assert kb (list 'sibling_disjoint c_t) U M)
        (v/assert kb (list 'genl d_t c_t) U M)
        (v/assert kb (list 'genl p1_t c_t) U M)
        (v/assert kb (list 'genl p2_t c_t) U M)
        (let [hw  (v/assert kb (list whole_t DX) U M)
              hd  (v/assert kb (list d_t DX) U M)
              tax (reasoning/taxonomy kb)
              up  (tax/context-up tax U)
              hid (exc/hidden-fn kb U)]
          (is (= :cover (membership/kind-of (decide/unscoped-closures tax)
                                            (:records kb) #{hw hd})))
          (is (false? (membership/exempt-at? tax (:records kb) #{hw hd} up hid)))
          (v/assert kb (list 'siblingDisjointException d_t p1_t) U M)
          (let [tax (reasoning/taxonomy kb)
                up  (tax/context-up tax U)
                hid (exc/hidden-fn kb U)]
            (is (true? (membership/exempt-at? tax (:records kb) #{hw hd} up hid)))
            (is (true? (exempt-def kb U #{hw hd})))))))))
