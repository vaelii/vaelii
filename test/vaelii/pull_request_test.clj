;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.pull-request-test
  "The pull-request vocabulary of CxTra.  `(PullRequestFn ?repository ?number)` names a
  `pull_request` of a `forge_repository`, its status is its membership in the time-varying
  `open_pr`, `merged_pr`, `closed_pr`, `draft_pr` and `ready_pr` kinds, and a grant of `(MergeAccessFn ?repository)` is an access kind below `merge_access`, which
  entails write access over the same repository by default."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.checks :as checks]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private CPT 'CxTra)

(def ^:private terms
  '[forge_repository pull_request PullRequestFn pullRequestOf open_pr merged_pr closed_pr
    draft_pr ready_pr merge_access MergeAccessFn mergeAccessOf])

(defn- holds-ask  [s ctx]         (boolean (v/ask? tu/*kb* s ctx)))
(defn- holds-genl [sub super ctx] (boolean (v/genl? tu/*kb* sub super ctx)))

(defn- desk!
  [kb ctx]
  (v/assert kb (list 'genlCx ctx 'CxWell) 'CxUniverse)
  (v/assert kb (list 'genlCx ctx CPT) 'CxUniverse))

(tu/deftest-kb each-term-is-stated-in-the-theory-with-one-comment
  (doseq [t terms]
    (is (= 1 (count (v/sentexes-matching kb (list 'comment t '?c) CPT)))
        (str t " carries one comment in the theory")))
  (is (holds-genl 'forge_repository 'causal CPT))
  (is (holds-genl 'pull_request 'causal CPT))
  (is (holds-genl 'merge_access 'write_access CPT))
  (is (holds-genl 'merge_access 'resource_access CPT))
  (testing "pull_request is existence-bounded through hosted_object"
    (is (v/disjoint? kb 'pull_request 'sempiternal CPT))
    (is (= #{1} (checks/existence-bounded-positions kb 'pull_request CPT))))
  (testing "every position of a relation of two or more arguments is typed"
    (is (holds-ask '(arg pullRequestOf 3 pull_request) CPT))
    (is (holds-ask '(genlArg mergeAccessOf 2 merge_access) CPT)))
  (is (holds-ask '(functionCorrespondingPredicate PullRequestFn pullRequestOf 3) CPT))
  (is (holds-ask '(functionCorrespondingPredicate MergeAccessFn mergeAccessOf 2) CPT)))

;; A pull request and a repository are objects on a forge that people push to, review and
;; merge, so each can be a cause.  The diff and the description are information.
(tu/deftest-kb a-pull-request-and-its-repository-are-causal-and-not-information
  (doseq [k '[forge_repository pull_request open_pr merged_pr closed_pr draft_pr ready_pr]]
    (is (holds-genl k 'hosted_object CPT) (str k " is a hosted object"))
    (is (holds-genl k 'causal CPT) (str k " reaches causal"))
    (is (holds-genl k 'intangible CPT) (str k " reaches intangible"))
    (is (not (holds-genl k 'information CPT)) (str k " is not information"))
    (is (not (holds-genl k 'digital_artifact CPT)) (str k " is not a digital artifact"))
    (is (not (holds-genl k 'acausal CPT)) (str k " is not acausal"))
    (doseq [d '[situation running_software person organization]]
      (is (v/disjoint? kb k d CPT) (str k " is disjoint from " d))))
  (tu/with-entailing
    (tu/with-terms [CxDesk Repo]
      (desk! kb CxDesk)
      (let [pr (list 'PullRequestFn Repo 7)]
        (v/assert kb (list 'forge_repository Repo) CxDesk)
        (v/assert kb (list 'ready_pr pr) CxDesk)
        (is (holds-ask (list 'causal pr) CxDesk) "a pull request ready for review reads causal")
        (is (true? (tu/stored-in-clash? kb (list 'acausal Repo) CxDesk))
            "a repository stated acausal meets the derived causal across the partition of thing")
        (is (true? (tu/stored-in-clash? kb (list 'acausal pr) CxDesk))
            "a pull request stated acausal is a clash")))))

(tu/deftest-kb who-may-merge-pull-requests-of-a-repository
  (tu/with-terms [CxDesk Repo OtherRepo Maintainer Writer]
    (desk! kb CxDesk)
    (doseq [s [(list 'forge_repository Repo) (list 'forge_repository OtherRepo)
               (list 'human Maintainer) (list 'human Writer)
               (list 'able Maintainer (list 'MergeAccessFn Repo))
               (list 'able Writer (list 'WriteAccessFn Repo))]]
      (v/assert kb s CxDesk))
    (let [mergers (fn [repo]
                    (set (map #(get % '?p)
                              (v/query kb [(list 'mergeAccessOf repo '?k) '(able ?p ?k)]
                                       CxDesk))))]
      (is (= #{Maintainer} (mergers Repo))
          "the grant holder answers; a write grant is not a merge grant")
      (is (= #{} (mergers OtherRepo)) "a grant keeps its repository"))
    (is (holds-ask (list 'able Maintainer (list 'MergeAccessFn Repo)) CxDesk)
        "asked back through the function term")
    (is (holds-ask (list 'able Maintainer 'merge_access) CxDesk))
    (testing "merge access entails write access over the same repository only"
      (is (holds-ask (list 'able Maintainer (list 'WriteAccessFn Repo)) CxDesk))
      (is (not (holds-ask (list 'able Maintainer (list 'WriteAccessFn OtherRepo)) CxDesk))))
    (testing "write access does not entail merge access"
      (is (not (holds-ask (list 'able Writer 'merge_access) CxDesk))))))

;; A pull request waits on whoever may merge it: a ready one, not yet merged, of a
;; repository where (able ?merger (MergeAccessFn ?repository)) holds.
(defn- waiting-on
  [kb merger ctx]
  (set (map (juxt #(get % '?r) #(get % '?n))
            (v/query kb [(list 'able merger '(MergeAccessFn ?r))
                         '(pullRequestOf ?r ?n ?pr) '(ready_pr ?pr)]
                     ctx))))

(tu/deftest-kb which-pull-requests-wait-on-a-merger
  (tu/with-terms [CxDesk Repo OtherRepo Merger Other]
    (desk! kb CxDesk)
    (doseq [s [(list 'forge_repository Repo) (list 'forge_repository OtherRepo)
               (list 'human Merger) (list 'human Other)
               (list 'able Merger (list 'MergeAccessFn Repo))
               (list 'able Other (list 'MergeAccessFn OtherRepo))
               (list 'draft_pr (list 'PullRequestFn Repo 2))
               (list 'ready_pr (list 'PullRequestFn OtherRepo 3))]]
      (v/assert kb s CxDesk))
    (let [ready (v/assert kb (list 'ready_pr (list 'PullRequestFn Repo 1)) CxDesk)]
      (is (holds-ask (list 'pull_request (list 'PullRequestFn Repo 1)) CxDesk)
          "the function's result type, not an asserted membership")
      (is (= #{[Repo 1]} (waiting-on kb Merger CxDesk))
          "the ready pull request of the merger's repository; not the draft, not another repository's")
      (is (= #{[OtherRepo 3]} (waiting-on kb Other CxDesk)))
      (v/retract! kb ready)
      (v/assert kb (list 'merged_pr (list 'PullRequestFn Repo 1)) CxDesk)
      (is (= #{} (waiting-on kb Merger CxDesk)) "merged, it waits on no one"))))

(tu/deftest-kb a-pull-request-is-at-one-stage-at-a-time
  (testing "the status kinds partition pull_request, and open_pr into draft and ready"
    (is (holds-ask '(partition pull_request open_pr merged_pr closed_pr) CPT))
    (is (holds-ask '(partition open_pr draft_pr ready_pr) CPT))
    (doseq [k '[open_pr merged_pr closed_pr]]
      (is (holds-genl k 'pull_request CPT) (str k " is a kind of pull_request")))
    (doseq [k '[draft_pr ready_pr]]
      (is (holds-genl k 'open_pr CPT) (str k " is a kind of open_pr"))))
  (testing "each status kind is time-varying: a pull request changes status and stays itself"
    (doseq [k '[open_pr merged_pr closed_pr draft_pr ready_pr]]
      (is (holds-ask (list 'time_varying_relation k) CPT) (str k))))
  (tu/with-terms [CxDesk Repo]
    (desk! kb CxDesk)
    (v/assert kb (list 'forge_repository Repo) CxDesk)
    (v/assert kb (list 'draft_pr (list 'PullRequestFn Repo 7)) CxDesk)
    (testing "a draft is open, and so neither merged nor closed"
      (is (holds-ask (list 'open_pr (list 'PullRequestFn Repo 7)) CxDesk))
      (is (holds-ask (list 'not (list 'merged_pr (list 'PullRequestFn Repo 7))) CxDesk))
      (is (holds-ask (list 'not (list 'ready_pr (list 'PullRequestFn Repo 7))) CxDesk)))))

(defn- verdict
  "`argue`'s verdict for `s` read from `ctx`: `:true`, `:false`, `:unknown` or
  `:contradiction`."
  [kb s ctx]
  (:verdict (v/argue kb s ctx)))

(defn- status-verdicts
  [kb k ctx]
  {:open   (verdict kb (list 'open_pr k) ctx)
   :merged (verdict kb (list 'merged_pr k) ctx)
   :closed (verdict kb (list 'closed_pr k) ctx)})

(defn- pull-request-verdicts
  "The verdicts of `(pull_request k)` and of the status kinds in the slices `before` and
  `after`."
  [kb k before after]
  {:before {:member (verdict kb (list 'pull_request k) before)
            :status (status-verdicts kb k before)}
   :after  {:member (verdict kb (list 'pull_request k) after)
            :status (status-verdicts kb k after)}})

(tu/deftest-kb the-status-partition-answers-unknown-before-the-pull-request-exists
  (tu/with-terms [CxDesk Repo CxOther]
    (desk! kb CxDesk)
    (v/assert kb (list 'forge_repository Repo) CxDesk)
    (let [k      (list 'PullRequestFn Repo 1)
          before (list 'CxTimeFn CxDesk '(MonthFn 2023 6))
          after  (list 'CxTimeFn CxDesk '(MonthFn 2024 6))
          start  (list 'startDate k '(MonthFn 2024 1))]
      (v/assert kb start CxDesk)
      (v/assert kb (list 'draft_pr k) after)
      (testing "the membership is unknown before creation and true after"
        (is (= :unknown (verdict kb (list 'pull_request k) before))
            "the request exists from 2024, so it is not a pull_request in 2023")
        (is (= :true (verdict kb (list 'pull_request k) after))))
      (testing "the status partition answers unknown before creation and one status after"
        (is (= {:open :unknown :merged :unknown :closed :unknown}
               (status-verdicts kb k before))
            "the request exists from 2024, so no status holds in 2023")
        (is (= {:open :true :merged :false :closed :false}
               (status-verdicts kb k after))
            "a draft in 2024 is open, and neither merged nor closed"))
      (testing "the stored membership rests on the result declaration and the argument entailment"
        ;; The entailment is a declaration reading: draw it under the shipped reading so
        ;; this claim holds under VAELII_ASSERTIVE_ARG_TYPES=0 too.
        (tu/with-entailing (v/record-arg-types kb))
        (let [h        (v/handle-of kb (list 'pull_request k) CPT)
              supports (get-in (v/why kb h) [:nodes h :support])
              arg-h    (v/handle-of kb '(arg pullRequestOf 3 pull_request) CPT)]
          (is (some #(= 'result (:informant %)) supports)
              "the result declaration places the membership")
          (is (some #(and (:rule %) (some #{arg-h} (:because %))) supports)
              "the argument-type entailment derives the same membership")))
      (testing "the startDate is what hides the membership before creation"
        (v/retract! kb (v/handle-of kb start CxDesk))
        (is (= :true (verdict kb (list 'pull_request k) before))
            "without the startDate the membership holds in the before slice")
        (v/assert kb start CxDesk)
        (is (= :unknown (verdict kb (list 'pull_request k) before))))
      (testing "a sibling reader that does not see CxDesk's startDate is not restricted"
        (desk! kb CxOther)
        (is (= :true (verdict kb (list 'pull_request k)
                              (list 'CxTimeFn CxOther '(MonthFn 2023 6)))))))))

(tu/deftest-kb a-closed-extent-on-the-status-kinds-does-not-derive-a-status-before-creation
  ;; The closed extent in the before slice proves each status's negation, and the cover
  ;; derives none of them from the other two because `(pull_request K)` is unknown there.
  (tu/with-terms [CxDesk Repo]
    (desk! kb CxDesk)
    (v/assert kb (list 'forge_repository Repo) CxDesk)
    (let [k      (list 'PullRequestFn Repo 1)
          before (list 'CxTimeFn CxDesk '(MonthFn 2023 6))
          after  (list 'CxTimeFn CxDesk '(MonthFn 2024 6))]
      (v/assert kb (list 'startDate k '(MonthFn 2024 1)) CxDesk)
      (v/assert kb (list 'draft_pr k) after)
      (doseq [s '[open_pr merged_pr closed_pr]]
        (v/assert kb (list 'ist before (list 'closed_extent_predicate s)) 'CxUniverse))
      (is (= :unknown (verdict kb (list 'pull_request k) before)))
      (is (= {:open :false :merged :false :closed :false}
             (status-verdicts kb k before))
          "the closed extent proves each negation, so no status is derived true")
      (is (= {:open :true :merged :false :closed :false}
             (status-verdicts kb k after))
          "a draft in 2024 is open, and neither merged nor closed"))))

(def ^:private premise-order [:arg :fcp :res :start :app])

(defn- pull-request-premises
  "The five premises the pull-request membership and its partition rest on, as a map from
  key to `[context sentence]`: the argument declaration, the function correspondence, the
  result declaration, the creation bound and the application in the after slice."
  [CxDesk k after]
  {:arg   [CPT (list 'arg 'pullRequestOf 3 'pull_request)]
   :fcp   [CPT (list 'functionCorrespondingPredicate 'PullRequestFn 'pullRequestOf 3)]
   :res   [CPT (list 'result 'PullRequestFn 'pull_request)]
   :start [CxDesk (list 'startDate k '(MonthFn 2024 1))]
   :app   [after (list 'draft_pr k)]})

(defn- clear-premises!
  [kb premises]
  (doseq [kk (reverse premise-order)]
    (when-let [h (v/handle-of kb (second (premises kk)) (first (premises kk)))]
      (v/retract! kb h))))

(defn- assert-premises!
  [kb premises ks]
  (doseq [kk ks]
    (let [[ctx s] (premises kk)]
      (v/assert kb s ctx))))

(defn- assert-arrival-orders!
  "Assert the pull-request answers in each arrival order of the five premises, and, with
  `retractions?`, that retracting each premise leaves the answers the KB built without it
  gives."
  [orders retractions?]
  (tu/with-cleared-kb [iso #(tu/load-starter! (tu/isolated-fresh))]
    (tu/with-terms [CxDesk Repo]
      (desk! iso CxDesk)
      (v/assert iso (list 'forge_repository Repo) CxDesk)
      (let [k        (list 'PullRequestFn Repo 1)
            before   (list 'CxTimeFn CxDesk '(MonthFn 2023 6))
            after    (list 'CxTimeFn CxDesk '(MonthFn 2024 6))
            premises (pull-request-premises CxDesk k after)
            read     #(pull-request-verdicts iso k before after)
            expected {:before {:member :unknown
                               :status {:open :unknown :merged :unknown :closed :unknown}}
                      :after  {:member :true
                               :status {:open :true :merged :false :closed :false}}}]
        (doseq [order orders]
          (clear-premises! iso premises)
          (assert-premises! iso premises order)
          (is (= expected (read)) (str "arrival order " (pr-str order))))
        (when retractions?
          (doseq [kk premise-order]
            (clear-premises! iso premises)
            (assert-premises! iso premises (remove #{kk} premise-order))
            (let [without (read)]
              (clear-premises! iso premises)
              (assert-premises! iso premises premise-order)
              (v/retract! iso (v/handle-of iso (second (premises kk)) (first (premises kk))))
              (is (= without (read)) (str kk " retracted"))
              (when (contains? #{:arg :res} kk)
                (when (= kk :res)
                  ;; The entailment is a declaration reading: draw it under the shipped
                  ;; reading so this claim holds under VAELII_ASSERTIVE_ARG_TYPES=0 too.
                  (tu/with-entailing (v/record-arg-types iso)))
                (let [h        (v/handle-of iso (list 'pull_request k) CPT)
                      supports (get-in (v/why iso h) [:nodes h :support])]
                  (if (= kk :res)
                    (is (some #(:rule %) supports)
                        "the argument-type entailment row answers without the result declaration")
                    (is (some #(= 'result (:informant %)) supports)
                        "the result row answers without the argument declaration")))))))))))

(tu/deftest-kb ^:slow the-pull-request-membership-is-the-same-in-every-arrival-order
  (assert-arrival-orders! (tu/permutations premise-order) true))

(tu/deftest-kb the-pull-request-membership-is-the-same-in-sampled-arrival-orders
  ;; The full sweep is `^:slow`; this samples the boundary orders at default.
  (assert-arrival-orders!
   [[:arg :fcp :res :start :app]
    [:app :start :res :fcp :arg]
    [:start :app :arg :fcp :res]]
   false))

(tu/deftest-kb a-merge-only-role-keeps-its-push-exception
  (tu/with-terms [CxDesk Repo Merger]
    (desk! kb CxDesk)
    (doseq [s [(list 'forge_repository Repo) (list 'human Merger)
               (list 'able Merger (list 'MergeAccessFn Repo))
               (list 'set/monotonic (list 'not (list 'able Merger (list 'WriteAccessFn Repo))))]]
      (v/assert kb s CxDesk))
    (testing "a monotonic exception defeats the merge-to-write default for that repository"
      (is (not (holds-ask (list 'able Merger (list 'WriteAccessFn Repo)) CxDesk))))
    (is (holds-ask (list 'able Merger (list 'MergeAccessFn Repo)) CxDesk)
        "the merge grant itself stands")))

(tu/deftest-kb a-status-join-under-a-closed-watermark-answers-alike-in-either-conjunct-order
  ;; With the repository's relation first, the join asks the ground `(draft_pr K)` in the
  ;; slice, which recursed between ClosedExtentProver and CoveringProver (#304)
  (tu/with-terms [CxForge Repo Draft]
    (let [U     'CxUniverse
          slice #(list 'CxTimeFn CxForge %)
          at    (fn [d h] (list 'InstantFn 2026 10 d h 0 0))
          as-of (slice (list 'InstantFn 2026 10 5 23 59 59))
          pr    (list 'PullRequestFn Repo 14)]
      (v/assert kb (list 'context CxForge) U)
      (v/assert kb (list 'genlCx CxForge 'CxWell) U)
      (v/assert kb (list 'genlCx CxForge 'CxTra) U)
      (v/assert kb (list 'forge_repository Repo) CxForge)
      (v/assert kb (list 'time_interval Draft) U)
      (v/assert kb (list 'startOf Draft (at 7 0)) U)
      (v/assert kb (list 'draft_pr pr) (slice Draft))
      (doseq [k '[open_pr merged_pr closed_pr draft_pr ready_pr]]
        (v/assert kb (list 'ist (slice (list 'IntervalBeforeFn (at 6 0))) (list 'closed_extent_predicate k)) U))
      (is (= #{}
             (set (v/query kb [(list 'draft_pr pr)] as-of))
             (set (v/query kb [(list 'pullRequestOf Repo '?n '?pr) '(draft_pr ?pr)] as-of))
             (set (v/query kb ['(draft_pr ?pr) (list 'pullRequestOf Repo '?n '?pr)] as-of)))))))

;; A hosted object exists from its creation to its deletion; the information it carries
;; does not end with it.
(tu/deftest-kb a-deleted-message-ends-while-the-text-it-carried-stays
  (tu/with-terms [Msg Text CxLater]
    (let [U 'CxUniverse M {:strength :monotonic}]
      (v/assert kb (list 'context CxLater) U)
      (desk! kb CxLater)
      (v/assert kb (list 'cxTimeOf CxLater '(YearFn 2028)) U M)
      (v/assert kb (list 'startDate Msg '(YearFn 2026)) U M)
      (v/assert kb (list 'endDate Msg '(YearFn 2027)) U M)
      (v/assert kb (list 'carries Msg Text) U M)
      (v/assert kb (list 'discord_message Msg) CxLater)
      (v/assert kb (list 'information Text) CxLater)
      (testing "the deleted message is out after its end date"
        (is (= :unknown (:verdict (v/argue kb (list 'discord_message Msg) CxLater)))))
      (testing "the text it carried, quoted elsewhere, is still information"
        (is (= :true (:verdict (v/argue kb (list 'information Text) CxLater))))))))

;; Closing and reopening a pull request changes its status, not its existence.
(tu/deftest-kb a-pull-request-closed-reopened-and-closed-again-has-one-lifetime
  (tu/with-terms [Repo CxBetween CxAfter]
    (let [U 'CxUniverse M {:strength :monotonic}
          pr (list 'PullRequestFn Repo 9)]
      (doseq [[cx t] [[CxBetween '(MonthFn 2026 2)] [CxAfter '(MonthFn 2026 6)]]]
        (v/assert kb (list 'context cx) U)
        (desk! kb cx)
        (v/assert kb (list 'cxTimeOf cx t) U M))
      (v/assert kb (list 'forge_repository Repo) U M)
      (v/assert kb (list 'startDate pr '(MonthFn 2026 1)) U M)
      (v/assert kb (list 'pull_request pr) CxBetween)
      (v/assert kb (list 'closed_pr pr) CxBetween)
      (v/assert kb (list 'pull_request pr) CxAfter)
      (v/assert kb (list 'closed_pr pr) CxAfter)
      (testing "between the two open spells and after the last close, the pull request exists"
        (is (= :true (:verdict (v/argue kb (list 'pull_request pr) CxBetween))))
        (is (= :true (:verdict (v/argue kb (list 'pull_request pr) CxAfter)))))
      (testing "a pull request is existence-bounded, so only an end date would take it out"
        (is (= #{1} (checks/existence-bounded-positions kb 'pull_request CPT)))))))
