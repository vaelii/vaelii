;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.file-paths-test
  "The file-path vocabulary of CxTra.  A reference is a filesystem namespace and an
  absolute path taken together, so one path in two namespaces is two references, and a
  grant of lookup in a namespace is an access kind that entails no read access.  A
  filesystem stores filesystem objects, a mount namespace is a filesystem namespace whose
  mounts determine its tree, an execution environment sees one mount namespace, and a
  mount is a fluent functional at an instant."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private CPT 'CxTra)

(def ^:private terms
  '[filesystem_namespace file_path_reference file_lookup FilePathRefFn filePathRefOf
    pathNamespace pathText FileLookupFn fileLookupOf
    filesystem filesystem_object mount_namespace execution_environment
    inFilesystem namesObject seesMount MountedAtFn mountedAtOf])

(defn- holds-ask  [s ctx]         (boolean (v/ask? tu/*kb* s ctx)))
(defn- holds-genl [sub super ctx] (boolean (v/genl? tu/*kb* sub super ctx)))
(defn- same-class? [a b]          (boolean (v/same-class? tu/*kb* a b)))

(defn- problem-types
  "The `:type` of each problem `check` reports for `sentence` in `ctx`, or of the argument
  conviction `assert` holds it inert under, under the constraint-only reading."
  [sentence ctx]
  (tu/without-entailing
   (mapv :type (tu/check-or-conviction tu/*kb* sentence ctx))))

(defn- desk!
  [kb ctx]
  (v/assert kb (list 'genlCx ctx 'CxWell) 'CxUniverse)
  (v/assert kb (list 'genlCx ctx CPT) 'CxUniverse))

(tu/deftest-kb each-term-is-stated-in-the-theory-with-one-comment
  (doseq [t terms]
    (is (= 1 (count (v/sentexes-matching kb (list 'comment t '?c) CPT)))
        (str t " carries one comment in the theory")))
  (is (holds-genl 'file_lookup 'resource_access CPT))
  (is (holds-genl 'file_path_reference 'linguistic CPT))
  (is (holds-genl 'filesystem_namespace 'intangible CPT))
  (is (holds-genl 'filesystem 'intangible CPT))
  (is (holds-genl 'filesystem_object 'intangible CPT))
  (is (holds-genl 'execution_environment 'intangible CPT))
  (is (holds-genl 'mount_namespace 'filesystem_namespace CPT))
  (is (holds-genl 'mount_namespace 'intangible CPT))
  (doseq [k '[seat software_container virtual_machine]]
    (is (holds-genl k 'execution_environment CPT) (str k " is an execution environment"))))

(tu/deftest-kb the-filesystem-kinds-are-separated-and-the-relations-marked
  (doseq [[a b] '[[filesystem filesystem_object] [filesystem mount_namespace]
                  [filesystem execution_environment] [filesystem filesystem_namespace]
                  [filesystem_object mount_namespace] [filesystem_object execution_environment]
                  [filesystem_object filesystem_namespace]
                  [mount_namespace execution_environment]
                  [execution_environment filesystem_namespace]]]
    (is (v/disjoint? kb a b CPT) (str a " and " b)))
  (is (holds-ask '(functional inFilesystem) CPT))
  (is (holds-ask '(functionalInArg namesObject 3) CPT))
  (is (holds-ask '(functional seesMount) CPT))
  (is (holds-ask '(functional_at_instant MountedAtFn) CPT))
  (is (holds-ask '(time_invariant_relation MountedAtFn) CPT))
  (is (holds-ask '(time_varying_relation namesObject) CPT))
  (is (not (holds-ask '(functional MountedAtFn) CPT))
      "a mount moves, so its functionality is per instant"))

(tu/deftest-kb the-filesystem-relations-declare-their-arguments
  (doseq [q '[(arg inFilesystem 1 filesystem_object)
              (arg inFilesystem 2 filesystem)
              (arg namesObject 1 filesystem_namespace)
              (quotedArg namesObject 2 string)
              (arg namesObject 3 filesystem_object)
              (arg seesMount 1 execution_environment)
              (arg seesMount 2 mount_namespace)
              (arg MountedAtFn 1 file_path_reference)
              (arg MountedAtFn 2 filesystem)
              (result MountedAtFn fluent)
              (arg mountedAtOf 1 file_path_reference)
              (arg mountedAtOf 2 filesystem)
              (arg mountedAtOf 3 fluent)]]
    (is (holds-ask q CPT) (pr-str q)))
  (tu/with-terms [CxDesk Fs Obj Mns]
    (desk! kb CxDesk)
    (v/assert kb (list 'filesystem Fs) CxDesk)
    (v/assert kb (list 'filesystem_object Obj) CxDesk)
    (v/assert kb (list 'mount_namespace Mns) CxDesk)
    (is (= [:arg-type] (problem-types (list 'inFilesystem Fs Obj) CxDesk)))
    (is (= [:arg-type] (problem-types (list 'seesMount Mns Fs) CxDesk)))
    (is (= [:quoted-arg-type] (problem-types (list 'namesObject Mns 5 Obj) CxDesk)))))

(tu/deftest-kb a-reference-is-read-back-as-its-namespace-and-its-path
  (tu/with-terms [CxDesk Inside Outside]
    (desk! kb CxDesk)
    (v/assert kb (list 'filesystem_namespace Inside) CxDesk)
    (v/assert kb (list 'filesystem_namespace Outside) CxDesk)
    (v/assert kb (list 'filePathRefOf Inside "/etc/hosts" (list 'FilePathRefFn Inside "/etc/hosts")) CxDesk)
    (v/assert kb (list 'filePathRefOf Outside "/etc/hosts" (list 'FilePathRefFn Outside "/etc/hosts")) CxDesk)
    ;; `ask` answers one literal, so the two readings are joined here
    (let [with-path (into #{} (map #(get % '?r))
                          (v/ask kb (list 'pathText '?r "/etc/hosts") CxDesk))
          refs      (fn [ns] (into #{} (comp (map #(get % '?r)) (filter with-path))
                                   (v/ask kb (list 'pathNamespace '?r ns) CxDesk)))]
      (testing "each namespace's reference reads back its namespace and its path"
        (is (= 1 (count (refs Inside))))
        (is (= 1 (count (refs Outside)))))
      (testing "one path in two namespaces is two references"
        (is (not= (refs Inside) (refs Outside)))))))

(tu/deftest-kb lookup-is-an-access-kind-that-entails-no-read
  (tu/with-terms [CxDesk Ann Inside]
    (desk! kb CxDesk)
    (v/assert kb (list 'human Ann) CxDesk)
    (v/assert kb (list 'filesystem_namespace Inside) CxDesk)
    (v/assert kb (list 'able Ann (list 'FileLookupFn Inside)) CxDesk)
    (is (holds-ask (list 'able Ann 'file_lookup) CxDesk))
    (is (holds-ask (list 'able Ann 'resource_access) CxDesk))
    (is (not (holds-ask (list 'able Ann 'read_access) CxDesk)))
    (is (seq (v/ask kb (list 'fileLookupOf Inside '?kind) CxDesk)))))

(tu/deftest-kb one-path-names-one-object-and-one-object-lives-in-one-filesystem
  (tu/with-terms [CxDesk Mns Mns2 ObjA ObjB ObjC ObjD FsA FsB]
    (desk! kb CxDesk)
    (v/assert kb (list 'mount_namespace Mns) CxDesk)
    (v/assert kb (list 'mount_namespace Mns2) CxDesk)
    (v/assert kb (list 'filesystem FsA) CxDesk)
    (v/assert kb (list 'filesystem FsB) CxDesk)
    (let [assert-names (fn [first-obj second-obj]
                         (let [h1 (v/assert kb (list 'namesObject Mns "/etc/hosts" first-obj)
                                            CxDesk {:strength :monotonic})
                               h2 (v/assert kb (list 'namesObject Mns "/etc/hosts" second-obj)
                                            CxDesk {:strength :monotonic})]
                           (is (same-class? ObjA ObjB))
                           (v/retract! kb h2)
                           (is (not (same-class? ObjA ObjB)))
                           (v/retract! kb h1)))
          assert-in-fs (fn [first-fs second-fs]
                         (let [h1 (v/assert kb (list 'inFilesystem ObjA first-fs)
                                            CxDesk {:strength :monotonic})
                               h2 (v/assert kb (list 'inFilesystem ObjA second-fs)
                                            CxDesk {:strength :monotonic})]
                           (is (same-class? FsA FsB))
                           (v/retract! kb h2)
                           (is (not (same-class? FsA FsB)))
                           (v/retract! kb h1)))]
      (testing "one namespace and one path name one object, ObjA first then ObjB"
        (assert-names ObjA ObjB))
      (testing "one namespace and one path name one object, ObjB first then ObjA"
        (assert-names ObjB ObjA))
      (testing "a different path is another slot"
        (v/assert kb (list 'namesObject Mns "/etc/hosts" ObjA) CxDesk {:strength :monotonic})
        (v/assert kb (list 'namesObject Mns "/etc/group" ObjC) CxDesk {:strength :monotonic})
        (is (not (same-class? ObjA ObjC))))
      (testing "another namespace is another slot"
        (v/assert kb (list 'namesObject Mns "/etc/hosts" ObjA) CxDesk {:strength :monotonic})
        (v/assert kb (list 'namesObject Mns2 "/etc/hosts" ObjD) CxDesk {:strength :monotonic})
        (is (not (same-class? ObjA ObjD))))
      (testing "one object is stored in one filesystem, FsA first then FsB"
        (assert-in-fs FsA FsB))
      (testing "one object is stored in one filesystem, FsB first then FsA"
        (assert-in-fs FsB FsA)))))

(tu/deftest-kb an-execution-environment-sees-the-path-its-mount-namespace-resolves
  (tu/with-terms [CxDesk Ctr Host MnsCtr MnsHost FsHost FsCtr HostsHost HostsCtr T]
    (desk! kb CxDesk)
    (v/assert kb (list 'software_container Ctr) CxDesk)
    (v/assert kb (list 'execution_environment Host) CxDesk)
    (v/assert kb (list 'mount_namespace MnsCtr) CxDesk)
    (v/assert kb (list 'mount_namespace MnsHost) CxDesk)
    (v/assert kb (list 'seesMount Ctr MnsCtr) CxDesk)
    (v/assert kb (list 'seesMount Host MnsHost) CxDesk)
    (v/assert kb (list 'filesystem FsHost) CxDesk)
    (v/assert kb (list 'filesystem FsCtr) CxDesk)
    (v/assert kb (list 'inFilesystem HostsHost FsHost) CxDesk)
    (v/assert kb (list 'inFilesystem HostsCtr FsCtr) CxDesk)
    (v/assert kb (list 'namesObject MnsHost "/etc/hosts" HostsHost) CxDesk)
    (v/assert kb (list 'namesObject MnsCtr "/etc/hosts" HostsCtr) CxDesk)
    (is (not (same-class? HostsHost HostsCtr))
        "the host and the container name two distinct objects")
    (v/assert kb (list 'time_point T) CxDesk)
    (let [ref (list 'FilePathRefFn MnsHost "/etc")
          fl  (list 'MountedAtFn ref FsHost)]
      (v/assert kb (list 'filePathRefOf MnsHost "/etc" ref) CxDesk)
      (v/assert kb (list 'mountedAtOf ref FsHost fl) CxDesk)
      (v/assert kb (list 'initially fl) CxDesk)
      (testing "both environments see the path, each as its own object"
        (is (= #{[Host HostsHost] [Ctr HostsCtr]}
               (into #{}
                     (map (fn [row] [(get row '?env) (get row '?obj)]))
                     (v/query kb '[(seesMount ?env ?ns)
                                   (namesObject ?ns "/etc/hosts" ?obj)]
                              CxDesk)))))
      (testing "only the host sees the path as the host's object"
        (is (= #{Host}
               (into #{} (map #(get % '?env))
                     (v/query kb ['(seesMount ?env ?ns)
                                  (list 'namesObject '?ns "/etc/hosts" HostsHost)]
                              CxDesk)))))
      (testing "only the host's path lies in the host's filesystem"
        (is (= #{Host}
               (into #{} (map #(get % '?env))
                     (v/query kb ['(seesMount ?env ?ns)
                                  '(namesObject ?ns "/etc/hosts" ?obj)
                                  (list 'inFilesystem '?obj FsHost)]
                              CxDesk)))))
      (testing "the host's namespace mounts its filesystem at /etc at T"
        (is (= #{[Host FsHost]}
               (into #{}
                     (map (fn [row] [(get row '?env) (get row '?fs)]))
                     (v/query kb ['(seesMount ?env ?ns)
                                  '(filePathRefOf ?ns "/etc" ?ref)
                                  '(mountedAtOf ?ref ?fs ?fl)
                                  (list 'holdsAt '?fl T)]
                              CxDesk {:max-depth 3}))))))))

(tu/deftest-kb mounted-at-reads-back-through-mounted-at-of-and-holds-at
  (tu/with-terms [CxDesk Mns Fs T]
    (desk! kb CxDesk)
    (v/assert kb (list 'mount_namespace Mns) CxDesk)
    (v/assert kb (list 'filesystem Fs) CxDesk)
    (v/assert kb (list 'time_point T) CxDesk)
    (let [ref (list 'FilePathRefFn Mns "/mnt")
          fl  (list 'MountedAtFn ref Fs)]
      (v/assert kb (list 'filePathRefOf Mns "/mnt" ref) CxDesk)
      (v/assert kb (list 'mountedAtOf ref Fs fl) CxDesk)
      (v/assert kb (list 'initially fl) CxDesk)
      (is (holds-ask (list 'pathNamespace ref Mns) CxDesk))
      (is (holds-ask (list 'pathText ref "/mnt") CxDesk))
      (is (holds-ask (list 'mountedAtOf ref Fs fl) CxDesk))
      (is (v/query? kb (list 'holdsAt fl T) CxDesk {:max-depth 3})))))

(tu/deftest-kb a-mount-at-one-reference-is-one-filesystem-at-an-instant
  (tu/with-terms [CxDesk Ref FsA FsB T1 T2 T3 MountA MountB]
    (desk! kb CxDesk)
    (v/assert kb (list 'file_path_reference Ref) CxDesk)
    (v/assert kb (list 'filesystem FsA) CxDesk)
    (v/assert kb (list 'filesystem FsB) CxDesk)
    (doseq [t [T1 T2 T3]] (v/assert kb (list 'time_point t) CxDesk))
    (v/assert kb (list 'instantBefore T1 T2) CxDesk)
    (v/assert kb (list 'instantBefore T2 T3) CxDesk)
    (let [expected  #{{:function 'MountedAtFn :subject Ref :instant T3
                       :values #{FsA FsB} :kind :merge}}
          narrative (fn [event-a fs-a time-a event-b fs-b time-b]
                      (let [h1 (v/assert kb (list 'happens event-a time-a) CxDesk)
                            h2 (v/assert kb (list 'initiates event-a
                                                  (list 'MountedAtFn Ref fs-a) time-a) CxDesk)
                            h3 (v/assert kb (list 'happens event-b time-b) CxDesk)
                            h4 (v/assert kb (list 'initiates event-b
                                                  (list 'MountedAtFn Ref fs-b) time-b) CxDesk)]
                        (is (= expected (v/functional-at-instant-violations kb 'MountedAtFn CxDesk)))
                        (v/retract! kb h4)
                        (is (empty? (v/functional-at-instant-violations kb 'MountedAtFn CxDesk))
                            "retracting one fluent returns to the KB without it")
                        (v/retract! kb h3)
                        (v/retract! kb h2)
                        (v/retract! kb h1)))]
      (testing "MountA and its fluent arrive first, then MountB's"
        (narrative MountA FsA T1 MountB FsB T2))
      (testing "MountB and its fluent arrive first, then MountA's"
        (narrative MountB FsB T2 MountA FsA T1)))))

(tu/deftest-kb a-mount-that-moves-does-not-clash-at-one-instant
  (tu/with-terms [CxDesk Ref FsA FsB T1 T2 T3 MountA Unmount MountB]
    (desk! kb CxDesk)
    (v/assert kb (list 'file_path_reference Ref) CxDesk)
    (v/assert kb (list 'filesystem FsA) CxDesk)
    (v/assert kb (list 'filesystem FsB) CxDesk)
    (doseq [t [T1 T2 T3]] (v/assert kb (list 'time_point t) CxDesk))
    (v/assert kb (list 'instantBefore T1 T2) CxDesk)
    (v/assert kb (list 'instantBefore T2 T3) CxDesk)
    (let [assert-narrative! (fn [forms]
                              (let [hs (mapv #(v/assert kb % CxDesk) forms)]
                                (is (empty? (v/functional-at-instant-violations kb 'MountedAtFn CxDesk)))
                                (is (v/query? kb (list 'holdsAt (list 'MountedAtFn Ref FsB) T3)
                                              CxDesk {:max-depth 3}))
                                (is (not (v/query? kb (list 'holdsAt (list 'MountedAtFn Ref FsA) T3)
                                                   CxDesk {:max-depth 3})))
                                (doseq [h (reverse hs)] (v/retract! kb h))))
          forms [(list 'happens MountA T1)
                 (list 'initiates MountA (list 'MountedAtFn Ref FsA) T1)
                 (list 'happens Unmount T2)
                 (list 'terminates Unmount (list 'MountedAtFn Ref FsA) T2)
                 (list 'happens MountB T2)
                 (list 'initiates MountB (list 'MountedAtFn Ref FsB) T2)]]
      (testing "the first mount's facts arrive before the second's"
        (assert-narrative! forms))
      (testing "the second mount's facts arrive before the first's"
        (assert-narrative! (reverse forms))))))
