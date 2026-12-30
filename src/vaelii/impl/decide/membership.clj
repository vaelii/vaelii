;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.decide.membership
  "The membership families: two memberships of one term whose types a separation holds
  apart (`disjoint`), a membership beside a denial of a supertype of its type
  (`supertype`), and a membership under a cover's whole beside a denial of each part
  (`covering`), placed as nogoods (`chain/place-memberships!`).  See docs/nmtms.md, \"A
  nogood placed as a conclusion\"."
  (:require [vaelii.impl.caches :as caches]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.journal :as journal]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

;; ---- the membership families ---------------------------------------------
;;
;; A `disjoint` nogood is two memberships of one term whose types a separation a reader
;; sees holds apart, a `supertype` nogood is a membership beside a denial of a strict
;; supertype of its type, and a `covering` nogood is a membership under a cover's whole
;; with one denial of each part or of a supertype of it.  All three are keyed by the term, so the
;; candidate index keeps each term holding two memberships, or a membership and a denial,
;; under `::mem` as `{x {h [type context positive?]}}`, read off the term's unary predicate set
;; once and kept in step after; its memberships and denials by type are read off it
;; (`types-of`, `denials-of`).  The kept terms under a type are
;; read off the index (`reads/as-stored-unary-kept-terms`, `reads/as-stored-unary-denied-terms`,
;; `listed-under`).  `::sep` holds, per kept term, the pairs of its types the unscoped taxonomy separates with no exception read, `{x #{[ta tb]}}`.  `::reach` holds, per kept term, its types a separation reaches, `{x #{t}}`.
;; A pair is tested when its second type arrives at the term, and again when a separating declaration or a `genl` edge moves over one of its types
;; (`sync-memberships`), which reads no membership.  A term holding a separated pair, or a
;; membership beside a denial its nogoods convict, is a candidate, and its memberships
;; and denials are the family's candidates under `:membership`.
;; `::moved` and `::left` hold the terms whose nogoods the settle places again (`take-moved!`).  Recover keeps the terms of two unary
;; predicates (`reads/as-stored-unary-multi-terms`) and of a unary body stored in both polarities
;; that hold two memberships or a membership and a denial, read off their unary predicate sets (`recovered-terms`).

(defn- membership-of
  "`[x t positive?]` for a stored fact `sx` whose sentence is `(t x)` or `(not (t x))`
  with `t` and `x` plain symbols, else nil."
  [sx]
  (when (nil? (:antecedent sx))
    (let [s   (:sentence sx)
          neg (sx/negation? s)
          b   (if neg (second s) s)]
      (when (and (seq? b) (= 2 (count b)))
        (let [[t x] b]
          (when (and (sx/plain-symbol? t) (not= 'not t) (sx/plain-symbol? x))
            [x t (not neg)]))))))

(defn- term-handles
  "The handles of `x`'s unary predicate set (`reads/as-stored-unary-with-arg-global`), read
  over every context: a superset of its stored memberships and denials, which omits the
  facts holding `x` at argument 1 of a longer tuple."
  [kb x]
  (reads/as-stored-unary-with-arg-global (:index kb) x))

(defn- term-entries
  "`{h [t context positive?]}` of the stored memberships and denials of `x`, filtered from
  `term-handles`."
  [kb x]
  (let [recs (:records kb)]
    (into {}
          (keep (fn [h]
                  (when-let [sx (p/get-sentex recs h)]
                    (when-let [[x' t pos] (membership-of sx)]
                      (when (= x x') [h [t (:context sx) pos]])))))
          (term-handles kb x))))

(defn- held?
  "Can the entries `m` of one term form a nogood: two memberships, or a membership and a
  denial?  Reads entries until they answer it."
  [m]
  (true? (reduce (fn [[p n] [_ _ pos]]
                   (let [p (cond-> p pos inc)
                         n (cond-> n (not pos) inc)]
                     (if (or (< 1 p) (and (pos? p) (pos? n))) (reduced true) [p n])))
                 [0 0] (vals m))))

(defn- separation-tests
  "`(fn [a])` → nil when no separation reaches the type `a` over the unscoped taxonomy
  (`tax/separation-test`), else `(fn [b])` → whether it separates `a` and `b` with no
  exception read: a reader reads an exception's exemption (`exempt-at?`).  The unscoped
  test is symmetric, so `a`'s test alone decides each pair.  Each type's test is built
  once per call, so a sync over many terms holding one type reads its separation frame
  once."
  [tax]
  (let [built (volatile! {})]
    (fn [a]
      (let [m @built]
        (if (contains? m a)
          (get m a)
          (let [f (tax/separation-test tax a nil (constantly false))]
            (vswap! built assoc a f)
            f))))))

(defn- diachronic-tests
  "`(fn [a])` → nil when no `diachronicallyDisjoint` declaration reaches the type `a`,
  else the set of types it separates `a` from (`tax/diachronic-partners`), built once per
  type.  The time meet is `chain/route-placements`'."
  [tax]
  (let [built (volatile! {})]
    (fn [a]
      (if (contains? @built a)
        (get @built a)
        (let [ps (when-let [p (seq (tax/diachronic-partners tax a))] (set p))]
          (vswap! built assoc a ps)
          ps)))))

(defn- pair-separations
  "`(fn [a b])` → `tax/pair-separated?` of the types `a` and `b`, read through `test` (a
  `separation-tests` fn), each pair's answer held for the life of the fn."
  [test]
  (let [memo (volatile! {})]
    (fn [a b]
      (caches/get-or! memo [a b] #(boolean (when-let [f (test a)] (f b)))))))

(defn- pair-of [a b] (if (neg? (compare a b)) [a b] [b a]))

(defn- reach-type?
  "Does a separation or a `diachronicallyDisjoint` declaration reach `t`: a `{:plain
  :diachronic}` test pair (`separation-tests`, `diachronic-tests`)?"
  [{:keys [plain diachronic]} t]
  (boolean (or (plain t) (diachronic t))))

(defn- types-of
  "`{type #{handle}}` of the positive memberships of term `x` in the candidate index `c`,
  read off `::mem`."
  [c x]
  (reduce-kv (fn [m h [t _ pos]] (if pos (update m t (fnil conj #{}) h) m))
             {} (get-in c [::mem x])))

(defn- denials-of
  "`{type #{handle}}` of the denials of term `x` in the candidate index `c`, read off
  `::mem`."
  [c x]
  (reduce-kv (fn [m h [t _ pos]] (if pos m (update m t (fnil conj #{}) h)))
             {} (get-in c [::mem x])))

(defn- untest
  "`c` with type `t` of term `x` dropped from `::reach`, and the separated and
  diachronically separated pairs of `x` holding `t` dropped."
  [c x t]
  (let [without (fn [k] (into #{} (remove #(some #{t} %)) (get-in c [k x])))
        left    (without ::sep)
        dleft   (without ::dsep)
        reach   (disj (get-in c [::reach x] #{}) t)
        c       (if (seq reach) (assoc-in c [::reach x] reach) (update c ::reach dissoc x))
        c       (if (seq left) (assoc-in c [::sep x] left) (update c ::sep dissoc x))]
    (if (seq dleft) (assoc-in c [::dsep x] dleft) (update c ::dsep dissoc x))))

(defn- test-type
  "`c` with type `t` of term `x` under `::reach` when a separation or a
  `diachronicallyDisjoint` declaration reaches it.  The pair of `t` and each type of `bs`
  is tested (`tests`, a `{:plain :diachronic}` pair of the unscoped tests); the separated
  ones go under `::sep` and the diachronically separated ones under `::dsep`.  `bs`
  defaults to the types of `x` under `::reach`, since both tests are symmetric.  A term
  holding one other type is tested against it and its `::reach` read again: the index
  lists a term under its types only from two of them (`listed-under`), so a sync can miss
  the other type's reach."
  ([tests c x t]
   (let [others (keys (dissoc (types-of c x) t))]
     (if (next others)
       (test-type tests c x t (get-in c [::reach x]))
       (test-type tests (reduce #(cond-> %1 (reach-type? tests %2) (update-in [::reach x] (fnil conj #{}) %2))
                                c others)
                  x t others))))
  ([{:keys [plain diachronic]} c x t bs]
   (let [c (cond-> c (reach-type? {:plain plain :diachronic diachronic} t)
                   (update-in [::reach x] (fnil conj #{}) t))
         ps (diachronic t)]
     (reduce (fn [c b]
               (cond-> c
                 (and (not= b t) (when-let [f (plain t)] (and (plain b) (f b))))
                 (update-in [::sep x] (fnil conj #{}) (pair-of t b))

                 (and (not= b t) ps (contains? ps b))
                 (update-in [::dsep x] (fnil conj #{}) (pair-of t b))))
             c bs))))

(defn- add-entry
  "`c` with the entry `e` of handle `h` added to term `x` under `::mem`: a membership,
  its type tested against the term's others when it is new to the term (`test-type`), or
  a denial."
  [tests c x h [t _ pos :as e]]
  (if-not pos
    (assoc-in c [::mem x h] e)
    (let [fresh? (empty? (get (types-of c x) t))
          c      (assoc-in c [::mem x h] e)]
      (if fresh? (test-type tests c x t) c))))

(defn- remove-entry
  "`c` with handle `h`'s entry removed from term `x` under `::mem`: a membership's type
  leaves the term, with the separated pairs holding it (`untest`), when no other
  membership of `x` holds it."
  [c x h]
  (if-let [[t _ pos] (get-in c [::mem x h])]
    (let [c (update-in c [::mem x] dissoc h)]
      (if pos
        (if (seq (get (types-of c x) t)) c (untest c x t))
        c))
    c))

(defn- denied?
  "Does the candidate index `c` keep a denial of term `x`?"
  [c x]
  (boolean (seq (denials-of c x))))

(defn- cover-candidate?
  "Can a cover over one of term `x`'s types be refuted from what the candidate index `c`
  keeps of it: the taxonomy stores a cover, and `x` holds a denial or a second type, a
  membership a separation can deny a part through (`term-nogoods`)."
  [tax c x]
  (boolean (and (seq (tax/coverings tax))
                (or (denied? c x) (< 1 (count (types-of c x)))))))

(defn- drop-term
  "`c` with term `x` and every row naming it dropped."
  [c x]
  (-> c (update ::mem dissoc x)
      (update ::sep dissoc x) (update ::dsep dissoc x) (update ::reach dissoc x)))

(defn combinations
  "The cartesian product of the collections `colls`, each product a vector."
  [colls]
  (reduce (fn [acc c] (for [xs acc x c] (conj xs x))) [[]] colls))

(defn cover-deniers
  "The handles of the denials `neg` and memberships `pos` that deny the cover part `p`
  for a held membership of type `s`.  `neg` and `pos` are sequences of `[handle type]`.
  A denial of a type at or above `p` denies it when `(reach? p q)`.  A membership of
  another type denies it when `(apart? s' p)`.  `term-nogoods` reads the unscoped
  closures and separations; `checks/cover-problem` reads the reader's soundness rule."
  [neg pos s p reach? apart?]
  (concat (keep (fn [[d q]] (when (reach? p q) d)) neg)
          (keep (fn [[d s']] (when (and (not= s' s) (apart? s' p)) d)) pos)))

(defn- term-nogoods
  "The membership nogoods of term `x` (`::mem`), each `{:members #{h} :kind k}`: two
  memberships of a pair of types a separation holds apart (`::sep`, a superset over every
  reader), `:disjoint`; a membership beside a denial of a strict supertype of its type, `:supertype`; and a
  membership under a cover's whole with, for each part, a denier of it, `:cover`, one
  nogood per choice of deniers holding one per `[type polarity]` (or each, of a lone type an
  exception can exempt), less a set the other arms hold.  A denier of a part is a denial of the part or of a supertype of it, or a
  membership of another type a declaration separates from the part
  (`tax/pair-separated?`, unscoped and with no exception read): the separation's denial
  (`res/separation-denials`), whose soundness rule the placement reads
  (`routes`, `chain/route-placements`).  Read through the unscoped closures `w`
  (`decide/unscoped-closures`), and through its `::separated?` (`pair-separations`) when
  a sync placed it there."
  [tax w c x]
  (let [above (:genls-global w)
        sep?  (or (::separated? w) (partial tax/pair-separated? tax))
        types (types-of c x)
        ;; a denied type's specializations where they number no more than the term's
        ;; types, else each type's closure up, so a write reads the smaller of the two
        sups  (for [[q ds] (denials-of c x)
                    :let [below (tax/specs-global-within tax q (count types))]
                    s (if below
                        (filter #(contains? types %) below)
                        (filter #(contains? (above %) q) (keys types)))
                    :when (not= s q)
                    h (get types s), d ds]
                {:members #{h d} :kind :supertype})
        dis   (concat
               (for [[a b] (get-in c [::sep x])
                     h1 (get types a)
                     h2 (get types b)]
                 {:members #{h1 h2} :kind :disjoint})
               (for [[a b] (remove (set (get-in c [::sep x])) (get-in c [::dsep x]))
                     h1 (get types a)
                     h2 (get types b)]
                 {:members #{h1 h2} :kind :diachronic}))
        held  (into #{} (map :members) (concat dis sups))]
    (concat
     dis
     sups
     (when (cover-candidate? tax c x)
       (let [m      (get-in c [::mem x])
             pos    (filterv #(nth (val %) 2) m)
             by-key (group-by (fn [h] (let [[t _ p?] (get m h)] [t p?])) (keys m))
             keyed  (fn [p?] (for [[t p' :as k] (keys by-key) :when (= p? p')] [k t]))
             neg-keys (keyed false)
             pos-keys (keyed true)
             reach? (fn [p q] (contains? (above p) q))]
         (distinct
          (for [[h [s]]   pos
                [_ parts] (distinct ((:covers-over-global w) s))
                :let [per (for [p (distinct parts)]
                            (cover-deniers neg-keys pos-keys s p reach? sep?))]
                :when (every? seq per)
                ks    (distinct (map set (combinations per)))
                combo (let [[[t p?] & more] (seq ks)]
                        (if (and p? (not more) (next (by-key [t p?]))
                                 (tax/exception-between? tax (above s) (above t)))
                          (combinations (map (constantly (by-key [t p?])) per))
                          (combinations (map by-key ks))))
                :let [ms (into #{h} combo)]
                :when (not (held ms))]
            {:members ms :kind :cover})))))))

(defn- place-term
  "`c` with term `x`'s nogoods read again through the unscoped taxonomy (`term-nogoods`),
  kept under `::ngs` while it has one; their members are the family's candidates.  A term with no separated pair (`::sep`) and no denial has none, and
  is read no further.  A term whose nogoods moved, or every term
  holding one when `force?`, is queued under `::moved` with the members of its nogoods
  before and after, for the settle to place (`take-moved!`), or under `::edge-moved` when
  `force?` is `:edge` and alone queues it (`take-edge-moved!`)."
  [w c x force?]
  (let [tax (:tax w)
        old (into #{} (mapcat :members) (get-in c [::ngs x]))
        was (get-in c [::ngs x])
        ngs (when (or (seq (get-in c [::sep x])) (seq (get-in c [::dsep x]))
                      (denied? c x) (cover-candidate? tax c x))
              (not-empty (vec (term-nogoods tax w c x))))
        new (not-empty (into #{} (mapcat :members) ngs))
        moved? (not= (set was) (set ngs))]
    (as-> c c
      (cond
        (not (or was ngs))           c
        (and (not moved?) (= :edge force?)) (update c ::edge-moved (fnil conj #{}) x)
        (or force? moved?)           (update-in c [::moved x] (fnil into #{}) (concat old new))
        :else                        c)
      (if (seq ngs) (assoc-in c [::ngs x] ngs) (update c ::ngs #(some-> % (dissoc x))))
      (if (= old new)
        c
        (-> c
            (update :membership #(into (reduce disj (or % #{}) old) new))
            (journal/note (concat old new)))))))

(def ^:private listings
  "The index's lists of terms by unary predicate, each `[count types terms]` over the
  index: the terms of two unary predicates under each (`:kept`), and the terms a stored
  denial names under its predicate (`:denied`)."
  {:kept   [reads/stored-count-unary-kept-types reads/as-stored-unary-kept-types
            reads/as-stored-unary-kept-terms]
   :denied [reads/stored-count-unary-denied-types reads/as-stored-unary-denied-types
            reads/as-stored-unary-denied-terms]})

(defn- listed-under
  "`[t xs]` for each type `t` at or below one of the types `ends` over the unscoped `genl`
  closure (`w`, `decide/unscoped-closures`) under which one of the index's lists `ks`
  (`listings`) holds terms, `xs` those terms.  The terms of two unary predicates are a
  superset of the kept terms holding an entry of `t` beside an entry of another type, and
  the terms denied `t` hold the kept terms whose every entry is of `t`.  Reads the types
  the lists hold, each by one walk up to the first of `ends` over one memo
  (`tax/genls-global-meets?`), or the specializations of `ends`, whichever is fewer, then
  one set per type and list."
  [kb w ends ks]
  (when (seq ends)
    (let [idx  (:index kb)
          ends (set ends)
          ls   (map listings ks)
          ts   (if (< (transduce (map #((first %) idx)) + ls) (* 4 (count ends)))
                 (let [missed (volatile! #{})]
                   (into #{} (comp (mapcat #((second %) idx))
                                   (filter #((:genls-global-meets? w) % ends missed)))
                         ls))
                 (distinct (mapcat (:specs-global w) ends)))]
      (into [] (keep (fn [t] (let [xs (into #{} (mapcat #((nth % 2) idx t)) ls)]
                               (when (seq xs) [t xs]))))
            ts))))

(defn- holding
  "The pairs `[x t]` of the listed `[t xs]` whose term `x` the candidate index `c` keeps
  with a membership of `t`."
  [c listed]
  (for [[t xs] listed, x xs :when (seq (get (types-of c x) t))] [x t]))

(defn- cover-wholes-under
  "The wholes of the stored covers with a part at or below one of the types `ends` over
  the unscoped `genl` closure (`w`, `decide/unscoped-closures`): a `genl` edge moving at such a
  part moves which denials cover it.  Each part is read by one walk up to the first of
  `ends` over one memo (`tax/genls-global-meets?`)."
  [w ends]
  (let [ends   (set ends)
        missed (volatile! #{})
        under? #((:genls-global-meets? w) % ends missed)]
    (into #{} (keep (fn [[whole pks]] (when (some #(some under? (first %)) pks) whole)))
          (tax/coverings (:tax w)))))

(defn- membership-synced?
  "Is `c`'s membership index read under the taxonomy as it stands: the declarations
  (`tax/separation-inputs`), each table the identical value, and the
  `genl` generation?
  A table equal and not identical answers false, and `sync-memberships` takes the
  taxonomy's (docs/nmtms.md, \"How a settle finds the clashes\")."
  [tax c]
  (let [seen (::sep-inputs c)]
    (and (some? seen) (some? (::reach c))
         (let [st (tax/separation-inputs tax)]
           (and (= (count st) (count seen)) (every? true? (map identical? st seen))))
         (= (tax/relation-gen tax :genl) (::genl-seen c)))))

(defn reached-types
  "The types of term `x` a separation reaches, read off the candidate index (`::reach`),
  or nil when the index does not keep `x` with two types or more, or is not read under the
  taxonomy as it stands (`membership-synced?`).  Every type of a stored membership of `x`
  that any reader's separation keeps apart from another type is in it."
  [kb x]
  (let [c @(reasoning/nogood-candidates kb)]
    (when (and (next (keys (types-of c x)))
               (membership-synced? (reasoning/taxonomy kb) c))
      (get-in c [::reach x] #{}))))

(defn- sync-memberships
  "`c` with `::sep` and the kept nogoods read again under the taxonomy as it stands.  The
  pairs holding a type at or below a type whose separations the declarations moved
  (`tax/separation-moves`), or at or below the lower end of a moved `genl` edge
  (`tax/moves-since`), are tested again (`listed-under`), since no other pair's
  separation moved.  With no separation inputs to compare, or the `genl` relation rebuilt
  from nothing, every kept term's pairs are.  The terms tested are placed again, and so
  are the terms with a membership at or below a type whose cover nogoods the move can
  move, beside a denial or a second type (`cover-candidate?`): the lower end of a moved
  edge, the whole of a cover with a part at or below one (`cover-wholes-under`), and the
  whole of a moved cover (`tax/cover-moves`).  Every term placed is queued when an edge
  moved, under `::edge-moved` beside the lower ends when no declaration moved and the test
  is not a full one.  On a full test every term holding nogoods is placed again too."
  [kb w c]
  (let [tax    (:tax w)
        st     (tax/separation-inputs tax)
        old    (::sep-inputs c)
        g      (tax/relation-gen tax :genl)
        seen   (::genl-seen c)
        plain  (separation-tests tax)
        test   {:plain plain :diachronic (diachronic-tests tax)}
        full   (or (nil? old) (nil? seen) (< g seen) (nil? (::reach c)))
        ;; an edge moving can move a nogood's routes with its members unmoved
        edge?  (or (nil? seen) (not= g seen))
        decl?  (not= st old)
        retest (fn [c x ts] (reduce #(test-type test (untest %1 x %2) x %2) c ts))
        lows   (when (and edge? (not full)) (tax/moves-since tax :genl seen))
        [c xs] (if full
                 ;; each reached pair once, by its first type in the term's order
                 [(reduce-kv (fn [c x ts]
                               (let [rs (filterv #(reach-type? test %) (keys ts))]
                                 (loop [c (cond-> c (seq rs) (assoc-in [::reach x] (set rs)))
                                        [t & bs] rs]
                                   (if bs (recur (test-type test c x t bs) bs) c))))
                             (assoc c ::sep {} ::dsep {} ::reach {})
                             (into {} (map (fn [x] [x (types-of c x)])) (keys (::mem c))))
                  (keys (::mem c))]
                 (let [ends   (cond-> (set lows) decl? (into (tax/separation-moves old st)))
                       hits   (holding c (listed-under kb w ends [:kept]))
                       covers (cond-> (set lows)
                                (seq lows) (into (cover-wholes-under w lows))
                                decl?      (into (tax/cover-moves old st)))]
                   [(reduce (fn [c [x t]] (retest c x [t])) c hits)
                    (concat (map first hits)
                            (keep (fn [[x _]] (when (cover-candidate? tax c x) x))
                                  (holding c (listed-under kb w covers [:kept :denied]))))]))
        xs     (cond-> (set xs)
                 full (into (keys (::ngs c))))
        force  (cond (not edge?) false (or full decl?) true :else :edge)
        c      (cond-> (assoc c ::sep-inputs st ::genl-seen g)
                 (= :edge force) (update ::edge-lows (fnil into #{}) lows))
        ;; the cover arm's pair tests share the type tests the pair tests above built
        w      (assoc w ::separated? (pair-separations plain))]
    (reduce #(place-term w %1 %2 force) c xs)))

(defn- add-held
  "`c` with the kept term `x`'s entries `m` recorded, and no separation read:
  `rebuild-candidates!`' step, which leaves the separations to `sync-memberships`."
  [c x m]
  (reduce-kv (fn [c h e] (add-entry {:plain (constantly nil) :diachronic (constantly nil)}
                                    c x h e))
             c m))

(defn- recovered-terms
  "The terms recover reads the entries of: those the unary predicate set lists two or more
  predicates of, and the arguments of the unary bodies stored in both polarities.  Every
  term holding two memberships of distinct types, or a membership and a denial, is one."
  [kb]
  (let [idx (:index kb)]
    (into (into #{} (filter sx/plain-symbol?) (reads/as-stored-unary-multi-terms idx))
          (keep (fn [b] (when (and (= 2 (count b)) (sx/plain-symbol? (first b))
                                   (sx/plain-symbol? (second b)))
                          (second b))))
          (reads/as-stored-opposed-bodies idx))))

(defn- note-membership!
  "Keep the membership candidates in step with the fact `sx` arriving (`stored?` true) or
  leaving.  A membership or a denial of a kept term joins it with no unary-set read, and a
  membership's type new to the term is tested against the term's other types
  (`add-entry`).  One of a term not kept reads the term's unary predicate set once
  (`term-entries`), and keeps the term when it holds two memberships or a membership and
  a denial.  A term that read holds denials and no membership is noted under `::no-pos`,
  so a further denial of it reads nothing, and its first membership reads that set once
  and keeps it.  A declaration arriving reads nothing here: `sync-memberships` reads its
  separations over the kept terms under its types (`listed-under`)."
  [kb w sx stored?]
  (when-let [[x t pos] (membership-of sx)]
    (let [h     (:id sx)
          e     [t (:context sx) pos]
          cands (reasoning/nogood-candidates kb)
          sync  #(if (membership-synced? (:tax w) %) % (sync-memberships kb w %))
          tests (delay {:plain (separation-tests (:tax w))
                        :diachronic (diachronic-tests (:tax w))})
          place (fn [c] (place-term w (if (held? (get-in c [::mem x])) c (drop-term c x)) x false))]
      (cond
        (contains? (::mem @cands) x)
        (swap! cands (fn [c]
                       (let [c (sync c)]
                         (place (if stored?
                                  (add-entry @tests c x h e)
                                  (remove-entry c x h))))))

        (and stored? (not pos) (contains? (::no-pos @cands) x))
        nil

        stored?
        (let [m (assoc (term-entries kb x) h e)]
          (cond
            (held? m)
            (swap! cands (fn [c]
                           (let [c (-> (sync c) (update ::no-pos #(some-> % (disj x))))]
                             (place (reduce-kv (fn [c h e]
                                                 (if (get-in c [::mem x h]) c (add-entry @tests c x h e)))
                                               c m)))))

            (not-any? #(nth % 2) (vals m))
            (swap! cands update ::no-pos (fnil conj #{}) x)))))))

(defn- note-placement-left!
  "Queue under `::left` the term of the membership nogood a `(contradicts …)` sentex `sx`
  leaving the store placed, with its members, so the settle places the nogood where it
  stands (`take-moved!`).  A `genlCx` edge under the placement can have left with it."
  [kb sx]
  (let [s (:sentence sx)]
    (when (and (seq? s) (= 'contradicts (first s)))
      (let [cands (reasoning/nogood-candidates kb)
            hs    (into #{} (keep sx/handle-id) (rest s))
            xs    (into #{} (comp (keep #(p/get-sentex (:records kb) %)) (keep membership-of)
                                  (map first))
                        hs)]
        (when (and (= 1 (count xs)) (contains? (::mem @cands) (first xs)))
          (swap! cands update-in [::left (first xs)] (fnil into #{}) hs))))))

(defn moved?
  "Has the index queued a term whose nogoods the settle places again, or the lower end of a
  `genl` edge they are read against (`take-moved!`, `take-edge-moved!`)?"
  [c]
  (boolean (or (seq (::moved c)) (seq (::left c)) (seq (::edge-moved c)) (seq (::edge-lows c)))))

(defn take-moved!
  "The queues since the last call, emptied, as `{:terms {x #{h}} :members {x #{h}}}`.
  `:members` holds each term whose nogoods moved, with the members of its nogoods before
  and after the move (`place-term`).  `:terms` adds each term of a placement that left,
  with the placement's members (`note-placement-left!`)."
  [kb]
  (let [[old _] (swap-vals! (reasoning/nogood-candidates kb) dissoc ::moved ::left)
        moved   (::moved old {})]
    {:terms (merge-with into moved (::left old {})) :members moved}))

(defn take-edge-moved!
  "`{:terms #{x} :lows #{t}}`, the terms queued since the last call because a `genl` edge
  moved with their nogoods unmoved, and the lower ends of the edges moved, with both
  emptied (`place-term`, `sync-memberships`).  Such a term's nogoods need placing again
  only where `reaches-lows?` holds."
  [kb]
  (let [[old _] (swap-vals! (reasoning/nogood-candidates kb) dissoc ::edge-moved ::edge-lows)]
    {:terms (::edge-moved old #{}) :lows (::edge-lows old #{})}))

(defn note-replan
  "Queue term `x`'s nogoods for the settle to place again (`take-moved!`), with the members
  they hold now, when it keeps a nogood.  Called when a justification arrives on a
  membership an edge reading alone concluded: the family places the nogood rather than
  undercut the reading once a second support stands (`chain/reading-led?`).  Reads the
  candidate index without syncing it, so a term the index does not hold yet is no work."
  [kb x]
  (let [c @(reasoning/nogood-candidates kb)]
    (when-let [ngs (seq (get-in c [::ngs x]))]
      (swap! (reasoning/nogood-candidates kb) update-in [::moved x] (fnil into #{})
             (into #{} (mapcat :members) ngs)))))

(defn terms-of
  "The terms of the memberships and denials among the handles `hs` that the candidate
  index `c` keeps."
  [kb c hs]
  (let [recs (:records kb)]
    (into #{} (comp (keep #(p/get-sentex recs %)) (keep membership-of) (map first)
                    (filter #(contains? (::mem c) %)))
          hs)))

(defn terms-under
  "The kept terms with a nogood (`::ngs`) holding a type at or below one of the types
  `ends` over the unscoped `genl` closure (`w`, `decide/unscoped-closures`), in a membership or a
  denial (`listed-under`): those whose nogoods a separation over `ends` arriving can give
  a route."
  [kb w c ends]
  (when (seq (::ngs c))
    (let [ngs (::ngs c)]
      (into #{} (mapcat (fn [[t xs]]
                          (filter #(and (contains? ngs %)
                                        (or (get (types-of c %) t) (get (denials-of c %) t)))
                                  xs)))
            (listed-under kb w ends [:kept :denied])))))

(defn terms-under-edges
  "The kept terms with a nogood whose routes climb a `genl` edge with its lower end at one
  of the types `lows`: those holding a type at or below one of them, and those holding a
  type at or below the whole of a cover with a part at or below one
  (`cover-wholes-under`).  An edge's defeat class moving moves which placements a cover
  refuted through a separation's denial reads (`chain/route-placements`), with no
  membership and no declaration moving."
  [kb w c lows]
  (when (seq lows)
    (terms-under kb w c (into (set lows) (cover-wholes-under w lows)))))

(defn nogoods-terms
  "The kept terms holding a nogood under the candidate index `c`."
  [c]
  (keys (::ngs c)))

(defn nogoods-of
  "Term `x`'s nogoods under the candidate index `c`, each `{:members #{h} :kind k}`."
  [c x]
  (get-in c [::ngs x]))

(defn diachronic-terms
  "The terms with a diachronically separated pair of types under the candidate index `c`,
  as `{x #{}}`.  `chain/place-memberships!` places each on every pass, so the time meet
  reads a time fact stored or removed since the last one."
  [c]
  (into {} (map (fn [x] [x #{}])) (keys (::dsep c))))

(defn- member-types
  "`[x positive negative]` for the member handles `ms` of one term's nogood: the term, the
  types it is held in and the types it is denied, or nil when some member is not a stored
  membership or denial of one term."
  [recs ms]
  (let [es (map #(some-> (p/get-sentex recs %) membership-of) ms)]
    (when (and (seq es) (every? some? es) (apply = (map first es)))
      [(ffirst es)
       (into (sorted-set) (keep (fn [[_ t pos]] (when pos t))) es)
       (into (sorted-set) (keep (fn [[_ t pos]] (when-not pos t))) es)])))

(defn kind-of
  "The kind of the membership nogood over the member handles `ms`, read off their
  sentences and the unscoped `genl` closure in `w` (`decide/unscoped-closures`):
  `:disjoint` for two memberships of one term in distinct types a declaration separates
  (`tax/pair-separated?`); `:diachronic` for two only a `diachronicallyDisjoint` one
  separates; `:supertype` for a membership beside a denial of a strict supertype of its
  type; `:cover` for a membership beside denials of it and for two or more memberships in
  distinct types (a cover refuted through a separation's denial), else nil."
  [w recs ms]
  (when-let [[_ pos neg] (member-types recs ms)]
    (cond
      (and (empty? neg) (= 2 (count pos) (count ms))
           (tax/pair-separated? (:tax w) (first pos) (second pos)))
      :disjoint
      (and (empty? neg) (= 2 (count pos) (count ms))
           (tax/diachronically-pair-separated? (:tax w) (first pos) (second pos)))
      :diachronic
      (and (= 1 (count pos) (count neg)) (= 2 (count ms))
           (not= (first pos) (first neg))
           ((:genl?-global w) (first pos) (first neg)))
      :supertype
      (and (= 1 (count pos)) (seq neg))               :cover
      (< 1 (count pos))                               :cover)))

(defn under-lows
  "`(fn [t])`: is the type `t` at or below one of the types `lows` over the unscoped closure
  in `w` (`decide/unscoped-closures`)?  Each type's answer is held for the life of the fn,
  which reads one still taxonomy."
  [w lows]
  (let [lows   (set lows)
        missed (volatile! #{})
        memo   (volatile! {})]
    (fn [t] (caches/get-or! memo t #((:genls-global-meets? w) t lows missed)))))

(defn reaches-lows?
  "Can a `genl` edge with its lower end at a type `under?` (`under-lows`) holds of move the
  routes or the placements of the nogood `ng` (`routes`, `chain/route-placements`): is a
  type of its members, or a part of a cover over a whole above a held type, one of them?
  Every route and link of `ng` reads only the upward closures of those types and of the
  types above them, and a path through an edge starts at or below its lower end, so an
  edge move changes no route, link witness or placement of a nogood this answers false
  of.  True when the members are not one term's."
  [w recs under? {:keys [members]}]
  (if-let [[_ pos neg] (member-types recs members)]
    (boolean (or (some under? pos) (some under? neg)
                 (some (fn [s] (some (fn [[_ parts]] (some under? parts))
                                     ((:covers-over-global w) s)))
                       pos)))
    true))

(defn- climbing-links
  "The links of the separation route `r` (`tax/separation-routes` of `a` and `b`) that
  climb from `a` to the pair's first type or from `b` to its second, a reflexive one
  being absent from `:links`."
  [a b {[x y] :pair links :links}]
  (filterv #(#{[a x] [b y]} %) links))

(defn- kept-combinations
  "`combinations` of the option lists `per`, less each product holding a `:subsumed?`
  option and no `:live?` one.  A prefix holding a subsumed option and no live one is
  dropped as soon as no later list holds a live option, so the product is not built."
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

(defn- cover-routes
  "The routes of a cover nogood over the held types `pos` and the denied types `neg`
  (`routes`), read off every stored cover: for each held type `s` and each cover over a
  whole above it, one route per choice of a denier for each part.  A part denied itself
  takes that denial.  Any other part takes each denial of a supertype of it, the
  subsumption a link and a `:strict-links` (a `:default` edge does not contrapose,
  docs/inference.md), and each route a declaration separates another held type from it
  through (`tax/separation-routes`): the route's keys and links join the cover's, its
  links are `:strict-links`, and its `[:member m y]` keys are `:strict-keys`.  The climbs
  from `s` to the whole and from a separated held type to its side of the pair are
  `:climbs` (`routes`).  A route is left out when a denier reads a type `y` at or above the
  whole that `w`'s `(route-covered? s whole y)` accepts and `:held-climb?` holds every
  climb of each denier reading no such `y`."
  [w pos neg]
  (let [tax   (:tax w)
        cov?  (:route-covered? w)
        held? (or (:held-climb? w) (constantly false))]
    (distinct
     (for [s         pos
           [whole parts] (distinct ((:covers-over-global w) s))
           [ps kind] (tax/covers-of tax whole)
           :when (= ps parts)
           :let [over (when cov? ((:genls-global w) whole))
                 cov  (fn [y] (boolean (and over (contains? over y) (cov? s whole y))))
                 per  (for [p parts
                            :let [qs (filter #(contains? ((:genls-global w) p) %) neg)]]
                        (if (some #{p} qs)
                          [{:links [[p p]]}]
                          ;; a denial above the part reads the edge's contrapositive
                          (concat
                           (for [q qs]
                             (cond-> {:links [[p q]] :strict-links [[p q]]}
                               (and (not= q s) (cov q)) (assoc :subsumed? true)))
                           (for [d pos
                                 :when (not= d s)
                                 r (tax/separation-routes-held tax d p)
                                 :let [cl     (climbing-links d nil r)
                                       above? (cov (second (:pair r)))]]
                             (cond-> {:keys   (:keys r) :links (:links r)
                                      :climbs cl
                                      :strict (filterv #(= :member (first %)) (:keys r))}
                               above?                                    (assoc :subsumed? true)
                               (and (not above?) (not-every? held? cl)) (assoc :live? true))))))]
           :when (every? seq per)
           combo (kept-combinations per)]
       (let [up     (when-not (= s whole) [[s whole]])
             strict (into (vec up) (mapcat #(or (:strict-links %) (when (:keys %) (:links %)))) combo)
             cl     (into (vec up) (mapcat :climbs) combo)]
         (cond-> {:keys  (into #{[:cover [whole parts] kind]} (mapcat :keys) combo)
                  :links (into [] (remove (fn [[a b]] (= a b)))
                               (cons [s whole] (mapcat :links combo)))}
           (seq strict)                  (assoc :strict-links strict)
           (seq cl)                      (assoc :climbs cl)
           (some (comp seq :strict) combo) (assoc :strict-keys (into #{} (mapcat :strict) combo))))))))

(defn routes
  "Each way the declarations convict the membership nogood `ng`, over the unscoped closures
  `w` (`decide/unscoped-closures`): `{:keys #{k} :links [[sub super]] :pair [x y]}`, the
  flat-cache keys read, the `genl` subsumptions climbed and the separated pair, as
  `tax/separation-routes` answers for a `:disjoint` one.  A `:diachronic` one takes
  `tax/diachronic-separation-routes` with `:diachronic true`; `chain/route-placements`
  places it only where the two memberships' contexts' times meet.  A `:cover` one takes
  `cover-routes`, and so do a `:disjoint` and a `:diachronic` one's pair of memberships,
  since `term-nogoods` keeps a cover they refute as the one nogood.  A `:supertype` one
  takes the subsumption from the held type to the denied type with no key, a
  `:strict-links` too, since a `:default` edge does not contrapose, and each cover route.
  A link climbing from a held type to the type the nogood reads it in is a `:climbs` and a `:strict-links` of its route (docs/inference.md, \"An edge's reading\")."
  [w recs {:keys [members kind]}]
  (when-let [[_ pos neg] (member-types recs members)]
    (case kind
      :disjoint
      (when (= 2 (count pos))
        (let [[a b] (seq pos)]
          (concat (for [r (tax/separation-routes (:tax w) a b)
                        :let [cl (climbing-links a b r)]]
                    (cond-> r (seq cl) (assoc :climbs cl :strict-links cl)))
                  (cover-routes w pos neg))))
      :diachronic
      (when (= 2 (count pos))
        (let [[a b] (seq pos)]
          (concat (for [r (tax/diachronic-separation-routes (:tax w) a b)
                        :let [cl (climbing-links a b r)]]
                    (cond-> (assoc r :diachronic true)
                      (seq cl) (assoc :climbs cl :strict-links cl)))
                  (cover-routes w pos neg))))
      :supertype
      (when (= 1 (count pos) (count neg))
        (let [s (first pos) q (first neg)]
          (cond->> (cover-routes w pos neg)
            ((:genl?-global w) s q) (cons {:keys #{} :links [[s q]] :strict-links [[s q]] :climbs [[s q]]}))))
      :cover
      (when (seq pos)
        (cover-routes w pos neg))
      nil)))

(defn membership-routes
  "`routes` of the nogood `ng` over the unscoped closures `w`, held to the placement's
  soundness rule.  A climb `[s t]` whose every edge on every path has only `:monotonic`
  supporters (`cls`, `res/holding-class`) leaves `:climbs` and `:strict-links`.  A cover
  route a two-member nogood of the term places at or above is left out (`cover-routes`'
  `:route-covered?`, docs/nmtms.md, \"The membership families\")."
  [_kb w recs ng cls]
  (let [tax   (:tax w)
        memo  (volatile! {})
        every-edge? (fn [s t ok?]
                      (let [below (tax/specs-global tax t)]
                        (loop [seen #{s} stack [s]]
                          (if-let [u (peek stack)]
                            (let [vs (when-not (= u t)
                                       (filterv #(contains? below %) (tax/direct-genls-global tax u)))]
                              (if (every? #(ok? (tax/genl-edge-supporters tax u % nil)) vs)
                                (let [fresh (remove seen vs)]
                                  (recur (into seen fresh) (into (pop stack) fresh)))
                                false))
                            true))))
        held? (fn [[s t :as k]]
                (caches/get-or! memo k #(every-edge? s t (fn [hs] (every? (fn [h] (= :monotonic (cls h))) hs)))))
        root? (fn [whole y]
                (caches/get-or! memo [:root whole y]
                                #(every-edge? whole y (fn [hs] (some (fn [h] (and (cls h) (= sx/root-context (:context (p/get-sentex recs h)))))
                                                                     hs)))))
        w     (assoc w
                     :held-climb?    held?
                     :route-covered? (fn [s whole y] (and (held? [s y]) (root? whole y))))
        less  (fn [r k d] (let [v (into [] (remove d) (get r k))]
                            (if (seq v) (assoc r k v) (dissoc r k))))]
    (mapv (fn [{cl :climbs :as r}]
            (let [d (into #{} (filter held?) cl)]
              (if (seq d) (-> r (less :climbs d) (less :strict-links d)) r)))
          (routes w recs ng))))

(defn- cover-convicted-at?
  "Does a reader read a cover refuted by the held types `pos` and the denied types `neg`
  of one term?  It does for a held type `s` under a cover's whole when each part is
  covered by a denial of it or of a supertype of it, or by another held type the reader
  separates from it (`apart?`)."
  [tax pos neg apart?]
  (boolean
   (some (fn [s]
           (some (fn [[_ parts]]
                   (every? (fn [p]
                             (or (some #(or (= p %) (tax/genl?-global tax p %)) neg)
                                 (some #(and (not= % s) (apart? % p)) pos)))
                           parts))
                 (distinct (tax/covers-over tax s nil))))
         pos)))

(defn exempt-at?
  "Does a `siblingDisjointException` exempt the membership nogood `members` at a reader
  with ancestor set `up`: does the reader read a separation without the exception and
  none with it?  Two memberships are exempted when `tax/disjointness-test` over `up`
  without an exemption separates their types and with the reader's exceptions it does
  not; a diachronic separation is not exempted.  Two or more memberships refuting a cover
  are exempted when `cover-convicted-at?` holds without the exception and not with it.
  An exception exempts a pair only where the reader believes and sees it
  (`tax/believed-exemption`); `hidden?` names the handles it does not believe or see."
  [tax recs members up hidden?]
  (boolean
   (and (tax/sib-exceptions? tax)
        (when-let [[_ pos neg] (member-types recs members)]
          (let [ex      (tax/believed-exemption tax up hidden?)
                apart?  (fn [a b] ((tax/disjointness-test tax a up ex) b))
                apart0? (fn [a b] ((tax/disjointness-test tax a up (constantly false)) b))]
            (cond
              (and (empty? neg) (= 2 (count pos) (count members))
                   (let [[a b] (seq pos)] (or (apart0? a b) (apart0? b a))))
              (let [[a b] (seq pos)]
                (and (not (or (apart? a b) (apart? b a)))
                     (not (let [f (tax/diachronic-test tax a up)] (and f (f b))))
                     (not (let [f (tax/diachronic-test tax b up)] (and f (f a))))))

              (< 1 (count pos))
              (and (cover-convicted-at? tax pos neg apart0?)
                   (not (cover-convicted-at? tax pos neg apart?)))

              :else false))))))

(def family
  "The membership family's entry in `decide/registry`.  Recover keeps the entries of the
  terms `recovered-terms` names that `held?` holds, with no separation read: the first
  read after it tests every pair once (`sync-memberships`)."
  {:note!     (fn [kb w sx stored?]
                (note-membership! kb w sx stored?)
                (when-not stored? (note-placement-left! kb sx)))
   :recovered (fn [kb _]
                (let [terms (recovered-terms kb)
                      ;; each chunk of terms hints the records `term-entries` reads for it
                      hint  (when-let [pf (cap/prefetcher (:records kb))]
                              (fn [xs] (pf (into [] (mapcat #(term-handles kb %)) xs))))
                      held  (with-open [r (progress/start ::recovered "recover: read the membership candidates"
                                                          (count terms))]
                              (into {} (comp (map (fn [x] [x (term-entries kb x)]))
                                             (filter #(held? (second %))))
                                    (cap/hinting hint cap/recovery-hint-chunk
                                                 (progress/each r (sort terms)))))]
                  (when (seq held)
                    (swap! (reasoning/nogood-candidates kb)
                           #(dissoc (reduce-kv add-held % held) ::sep-inputs ::genl-seen)))))
   :synced?   (fn [tax c] (or (empty? (::mem c)) (membership-synced? tax c)))
   :sync      (fn [kb w c] (sync-memberships kb w c))
   :handles   (fn [_ c] (:membership c))
   :holds?    (fn [_ c h] (contains? (:membership c) h))})

;; ---- derived state (docs/caches.md, "The derived-state register") ----------------

(caches/register-derived
 {:id :N5 :label "Membership candidates" :kind :cache :keyed-by :term
  :holds-content? false
  :reads [:index :records :T1 :T2 :J5]
  :retired-by {:stored :K :removed :K :respelled :K :edge :K :declared :S :edge-belief :K
               :settle-pass :K :recover :R :image-install :R}
  :computed :read :imaged? :state
  :at [[:nogood-candidates :membership]
       [:nogood-candidates ::mem]
       [:nogood-candidates ::sep] [:nogood-candidates ::dsep] [:nogood-candidates ::reach]
       [:nogood-candidates ::sep-inputs]
       [:nogood-candidates ::ngs]
       [:nogood-candidates ::genl-seen] [:nogood-candidates ::no-pos]
       [:nogood-candidates ::moved] [:nogood-candidates ::left]
       [:nogood-candidates ::edge-moved]
       [:nogood-candidates ::edge-lows]]
  :bound "the stored memberships and denials of each term holding two memberships, or a membership and a denial"
  :covered-by {:perf [:separation-beside-kept-terms :separated-membership-beside-held-types
                      :negation-load :standing-nogood-write
                      :context-edge-beside-membership-placements :taxonomy-edge-arbitration
                      :context-edge-beside-membership-nogoods :installed-image-reads
                      :membership-beside-held-types :membership-placement-over-a-fetch-cache
                      :cover-beside-kept-denials :cover-subsumed-by-a-separation]}
  :note "the unary members, each kept term's memberships and denials under `::mem`, and its separated and diachronically separated type pairs, read off a term's unary predicate set at its first write and at recover, and the kept terms under a type off the index; synced at a read by the separating declarations of `tax/separation-inputs` and the relation moves (J5). `:membership` holds the candidate handles for the journal's O(1) `:handles`/`:holds?` read; recomputing it from `::ngs` scans the whole index on every journaled handle, and no perf check fails without it."})
