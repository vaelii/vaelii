;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.interval-signature
  "The Allen interval relations as endpoint orderings: each base relation's ordering of the
  four endpoint comparisons, the predicate denotations, and the four endpoint pairs an
  interval pair is decided by.  Pure data with no KB, required by `stp` and `point-order`;
  `point`, `interval`, `calendar` and `duration` read it through `stp`'s aliases.  See
  docs/stp.md.")

(def endpoint-signature
  "Each Allen base relation as the ordering it forces on each of the four endpoint
  comparisons, keyed `[which-of-A which-of-B]`.  The thirteen signatures are distinct."
  {:before        {[:start :start] :before [:start :end] :before
                   [:end :start]   :before [:end :end]   :before}
   :meets         {[:start :start] :before [:start :end] :before
                   [:end :start]   :equal  [:end :end]   :before}
   :overlaps      {[:start :start] :before [:start :end] :before
                   [:end :start]   :after  [:end :end]   :before}
   :finished-by   {[:start :start] :before [:start :end] :before
                   [:end :start]   :after  [:end :end]   :equal}
   :contains      {[:start :start] :before [:start :end] :before
                   [:end :start]   :after  [:end :end]   :after}
   :starts        {[:start :start] :equal  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :before}
   :equal         {[:start :start] :equal  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :equal}
   :started-by    {[:start :start] :equal  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :after}
   :during        {[:start :start] :after  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :before}
   :finishes      {[:start :start] :after  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :equal}
   :overlapped-by {[:start :start] :after  [:start :end] :before
                   [:end :start]   :after  [:end :end]   :after}
   :met-by        {[:start :start] :after  [:start :end] :equal
                   [:end :start]   :after  [:end :end]   :after}
   :after         {[:start :start] :after  [:start :end] :after
                   [:end :start]   :after  [:end :end]   :after}})

(def allen-relations
  "The thirteen Allen base relations, read off `endpoint-signature`."
  (set (keys endpoint-signature)))

(def interval-denotation
  "Every interval predicate, the thirteen base ones and the seven derived ones, mapped to
  the set of Allen base relations it denotes.  A goal `(P i j)` is entailed exactly when
  the relations still possible between i and j are a subset of P's denotation."
  '{before        #{:before}        after         #{:after}
    meets         #{:meets}         metBy         #{:met-by}
    overlaps      #{:overlaps}      overlappedBy  #{:overlapped-by}
    starts        #{:starts}        startedBy     #{:started-by}
    during        #{:during}        contains      #{:contains}
    finishes      #{:finishes}      finishedBy    #{:finished-by}
    intervalEqual #{:equal}
    precedes            #{:before :meets}
    precededBy          #{:after :met-by}
    subintervalOf       #{:during :starts :finishes :equal}
    properSubintervalOf #{:during :starts :finishes}
    hasSubinterval      #{:contains :started-by :finished-by :equal}
    sharesTimeWith      #{:overlaps :overlapped-by :starts :started-by :during :contains
                          :finishes :finished-by :equal}
    temporallyDisjoint  #{:before :after :meets :met-by}})

(defn endpoint-gaps
  "The four instant pairs an Allen relation between intervals `[a-start a-end]` and
  `[b-start b-end]` is decided by, keyed as `endpoint-signature` keys them.  The narrowing
  and its support both read these."
  [[a-start a-end] [b-start b-end]]
  {[:start :start] [a-start b-start]
   [:start :end]   [a-start b-end]
   [:end :start]   [a-end b-start]
   [:end :end]     [a-end b-end]})
