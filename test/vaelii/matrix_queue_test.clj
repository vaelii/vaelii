;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.matrix-queue-test
  "The matrix's shared state and the gate slots in `scripts/lib/slots.sh`, and the refusal
  `scripts/test-matrix.sh` gives during the cooldown after a red run.

  Each test runs the shell in a scratch git repository of its own, so the lock, the
  queue and the `red` file it writes land in that repository's `.git/vaelii-matrix`, and
  the gate slots in its `.git/box-state`, never where a live matrix or `lein gate` reads
  them."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [vaelii.test-util :as tu])
  (:import [java.io File]
           [java.lang ProcessHandle]
           [java.nio.file Files StandardCopyOption]
           [java.nio.file.attribute FileAttribute]))

(def ^:private checkout (.getCanonicalPath (io/file ".")))

(def ^:private env
  "This JVM's environment less the variables the scripts read, so a caller's session
  id, cooldown or git directory cannot reach the scratch repository."
  (apply dissoc (into {} (System/getenv))
         "EDIT_SESSION" "MATRIX_RED_COOLDOWN" "MATRIX_REQUESTED_BY" "MATRIX_OWED_MAX"
         "MATRIX_YIELD" "MATRIX_JOBS" "TEST_MATRIX_OUT" "GIT_DIR" "GIT_WORK_TREE"
         "GIT_INDEX_FILE" "GATE_MAX_CONCURRENT" "GATE_NO_WAIT" "PERF_NO_WAIT"))

(defn- box-state
  "The scratch repository's `VAELII_BOX_STATE_DIR`, in place of the box's."
  [^File dir]
  (tu/posix-path (io/file dir ".git" "box-state")))

(defn- run [^File dir extra & args]
  ;; `MEMORY_SETTLE_MAX` low: the stand-in `lein` these runs install starts no JVM, so the
  ;; settle's `vaelii_jvms_below` never reaches the launched count and would wait the whole
  ;; hold.  A short hold keeps each simulated matrix seconds long, not minutes.
  (apply shell/sh (concat args [:dir dir :env (merge env {"VAELII_BOX_STATE_DIR" (box-state dir)
                                                          "MEMORY_SETTLE_MAX" "2"}
                                                     extra)])))

(defn- git! [^File dir & args]
  (let [{:keys [exit err out]} (apply run dir {} "git" "-c" "user.name=t" "-c" "user.email=t@t"
                                      "-c" "commit.gpgsign=false" args)]
    (assert (zero? exit) err)
    (str/trim out)))

(defn- with-repo
  "Call `f` with a scratch repository holding two commits, and delete it after."
  [f]
  (tu/with-requirement @tu/host-bash? "the bash on PATH is WSL's, which sees neither this checkout nor the scratch repository"
    (let [dir (.toFile (Files/createTempDirectory "vaelii-matrix-" (into-array FileAttribute [])))]
      (try (git! dir "init" "-q")
           (git! dir "commit" "-q" "--allow-empty" "-m" "one")
           (git! dir "commit" "-q" "--allow-empty" "-m" "two")
           (f dir)
           (finally (doseq [^File x (reverse (file-seq dir))] (.delete x)))))))

(defn- slots
  "Run `body` in `dir` with `scripts/lib/slots.sh` sourced; its trimmed stdout."
  ([dir body] (slots dir {} body))
  ([dir extra body]
   (let [{:keys [exit out err]} (run dir extra tu/bash "-c"
                                     (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh && " body))]
     (assert (zero? exit) err)
     (str/trim out))))

(def ^:private bash-path
  "The absolute path of `tu/bash`, for a stub's `#!`: Termux has no `/usr/bin/env`."
  (delay (:out (shell/sh tu/bash "-c" "printf %s \"$BASH\""))))

(defn- live-holder
  "A shell fragment that starts a process whose command line names `script` as `$h`, and
  kills it on exit.  `exec -a` cannot rename `sleep`: a multi-call coreutils (Termux,
  busybox) dispatches on argv[0]."
  [^File dir script]
  (spit (io/file dir script) "trap 'kill $! 2>/dev/null; exit' TERM\nsleep 300 &\nwait\n")
  (str "{ \"$BASH\" " script " & h=$!; trap 'kill $h' EXIT; }"))

(deftest a-queue-take-merges-the-requests-and-empties-the-queue
  (with-repo
    (fn [dir]
      (let [one (git! dir "rev-parse" "HEAD~1")
            two (git! dir "rev-parse" "HEAD")]
        (testing "the commit every baseline descends from, the selector, the requesters joined"
          ;; a line queued before requesters were recorded has two fields, and adds none
          (slots dir (str "printf '%s :default\\n' " two " >>\"$(matrix_state_dir)/queue\""))
          (slots dir (str "matrix_queue_add " two " :default user:b"))
          (slots dir (str "matrix_queue_add " one " :default session:a"))
          (is (= (str one " :default session:a,user:b") (slots dir "matrix_queue_take"))))
        (testing "a take empties the queue"
          (is (= "" (slots dir "matrix_queue_take"))))
        (testing "requests under different selectors run at :all"
          (slots dir (str "matrix_queue_add " two " :default user:b"))
          (slots dir (str "matrix_queue_add " two " :slow user:b"))
          (is (= (str two " :all user:b") (slots dir "matrix_queue_take"))))))))

(deftest the-requester-is-the-session-else-the-login
  (with-repo
    (fn [dir]
      (is (= "session:s1" (slots dir {"EDIT_SESSION" "s1"} "matrix_requester")))
      (is (= "user:someone" (slots dir {"USER" "someone"} "matrix_requester"))))))

(deftest a-stale-lock-is-broken-only-while-it-holds-the-line-read
  (with-repo
    (fn [dir]
      (let [lock (fn [] (slots dir "cat \"$(matrix_state_dir)/lock\" 2>/dev/null || true"))]
        (slots dir "printf 'stale\\n' >|\"$(matrix_state_dir)/lock\"")
        (slots dir "lock_break_stale \"$(matrix_state_dir)/lock\" stale")
        (is (= "" (lock)) "the stale line is removed")
        (slots dir "printf 'live\\n' >|\"$(matrix_state_dir)/lock\"")
        (slots dir "lock_break_stale \"$(matrix_state_dir)/lock\" stale")
        (is (= "live" (lock)) "a lock taken since the read stays")
        (slots dir "rm \"$(matrix_state_dir)/lock\" && : >\"$(matrix_state_dir)/lock\"")
        (slots dir "lock_break_stale \"$(matrix_state_dir)/lock\" ''")
        (is (true? (.exists (io/file dir ".git/vaelii-matrix/lock")))
            "an empty lock under a minute old is a take in progress, and stays")
        (slots dir "touch -t 202001010000 \"$(matrix_state_dir)/lock\"")
        (slots dir "lock_break_stale \"$(matrix_state_dir)/lock\" ''")
        (is (false? (.exists (io/file dir ".git/vaelii-matrix/lock")))
            "an empty lock a minute old is a taker killed before its write, and is broken")
        (is (= "" (slots dir "ls \"$(matrix_state_dir)\" | grep -F .stale. || true"))
            "no renamed copy is left behind")))))

(defn- sysctl-stub
  "A shell `sysctl` that answers `hw.<k>` with v for each entry of `sysctls`."
  [sysctls]
  (str "sysctl() { case \"$2\" in "
       (str/join (for [[k v] sysctls] (str "hw." k ") echo " v ";; ")))
       "*) return 1;; esac; }; "))

(defn- jvms-stub
  "A shell `running_vaelii_jvms` that reports `running` JVMs each holding `gib` GiB."
  [running gib]
  (str "running_vaelii_jvms() { for ((i = 0; i < " running "; i++)); do echo "
       (* gib 1048576) "; done; }; "))

(deftest the-slot-rule-counts-every-tier-but-efficiency
  (with-repo
    (fn [dir]
      (doseq [[box sysctls running expected]
              [["8P + 2E, idle" {"nperflevels" 2 "perflevel0.logicalcpu" 8 "perflevel0.name" "Performance"
                                 "perflevel1.logicalcpu" 2 "perflevel1.name" "Efficiency" "ncpu" 10}
                0 "6 6"]
               ["8P + 2E, full" {"nperflevels" 2 "perflevel0.logicalcpu" 8 "perflevel0.name" "Performance"
                                 "perflevel1.logicalcpu" 2 "perflevel1.name" "Efficiency" "ncpu" 10}
                9 "1 3"]
               ["12S + 24P, idle" {"nperflevels" 2 "perflevel0.logicalcpu" 12 "perflevel0.name" "Super"
                                   "perflevel1.logicalcpu" 24 "perflevel1.name" "Performance" "ncpu" 36}
                0 "27 18"]
               ["12S + 24P, a matrix up" {"nperflevels" 2 "perflevel0.logicalcpu" 12 "perflevel0.name" "Super"
                                          "perflevel1.logicalcpu" 24 "perflevel1.name" "Performance" "ncpu" 36}
                16 "11 11"]
               ["12S + 24P, full" {"nperflevels" 2 "perflevel0.logicalcpu" 12 "perflevel0.name" "Super"
                                   "perflevel1.logicalcpu" 24 "perflevel1.name" "Performance" "ncpu" 36}
                30 "1 9"]
               ["unnamed tiers" {"nperflevels" 2 "perflevel0.logicalcpu" 8 "perflevel1.logicalcpu" 4 "ncpu" 12}
                0 "6 6"]
               ["no tiers" {"ncpu" 4} 0 "2 3"]]]
        (is (= expected
               (slots dir {"TEST_MIN_JOBS" ""}
                      (str (sysctl-stub sysctls) (jvms-stub running 0)
                           "available_kib() { :; }; "
                           "echo \"$(default_slots) $(suite_shards)\"")))
            box)))))

(deftest the-slot-rule-admits-only-the-test-jvms-memory-holds
  (with-repo
    (fn [dir]
      ;; a 12S + 24P box, base 27, with 16 GiB held back and a 5g heap, so 4.75 GiB charged per test JVM
      (doseq [[box available-gib running gib expected]
              [["memory to spare" 400 0 0 "27 18"]
               ["a model server holds most of it" 64 0 0 "10 10"]
               ["running JVMs still growing" 100 10 1 "9 9"]
               ["running JVMs at their charge" 100 10 6 "17 17"]
               ["none left" 10 0 0 "3 3"]]]
        (is (= expected
               (slots dir {"TEST_MIN_JOBS" "" "VAELII_TEST_HEAP" "5g"}
                      (str (sysctl-stub {"nperflevels" 2 "perflevel0.logicalcpu" 12 "perflevel0.name" "Super"
                                         "perflevel1.logicalcpu" 24 "perflevel1.name" "Performance" "ncpu" 36})
                           (jvms-stub running gib)
                           "available_kib() { echo " (* available-gib 1048576) "; }; "
                           "echo \"$(default_slots) $(suite_shards)\"")))
            box)))))

(deftest the-memory-term-reads-compressed-pages-as-taken
  (with-repo
    (fn [dir]
      ;; `vm_stat`'s lines at 16 KiB pages: free + file-backed + purgeable − compressor
      (doseq [[box lines expected]
              [["no compressor" ["Pages free: 100." "File-backed pages: 50." "Pages purgeable: 10."] "2560"]
               ["a compressed model server" ["Pages free: 100." "File-backed pages: 50." "Pages purgeable: 10."
                                             "Pages occupied by compressor: 40."] "1920"]
               ["more compressed than free" ["Pages free: 10." "Pages occupied by compressor: 40."] "0"]]]
        (is (= expected
               (slots dir (str "printf '%s\\n' 'Mach Virtual Memory Statistics: (page size of 16384 bytes)' "
                               (str/join " " (map #(str "'" % "'") lines))
                               " | vm_stat_available_kib")))
            box)))))

(deftest a-memory-claim-charges-what-its-process-does-not-hold-yet
  (with-repo
    (fn [dir]
      ;; this shell claims 10 GiB; the stub puts its footprint at `held` GiB
      (let [claims (fn [held body]
                     (slots dir {"VAELII_TEST_HEAP" "5g"}
                            (str "footprint_kib() { echo " (* held 1048576) "; }; "
                                 "c=\"$(box_state_dir)/memory-claims\" && mkdir -p \"$c\""
                                 " && printf '%s 10\\n' $$ >|\"$c/live\""
                                 " && printf '9999999 10\\n' >|\"$c/gone\" && " body)))]
        (is (= (str (* 6 1048576)) (claims 4 "memory_claims_kib"))
            "a live claim is charged its GiB less the footprint, and a gone pid's claim nothing")
        (is (= "0" (claims 12 "memory_claims_kib")) "a process past its claim is charged nothing")
        ;; 100 GiB available, 16 held back, 4.75 GiB per test JVM: 17 JVMs, 16 beside the claim
        (is (= "16" (claims 4 (str "available_kib() { echo " (* 100 1048576) "; }; memory_slots ''")))
            "the memory term subtracts the claims")))))

(deftest a-suite-reads-the-memory-term-only-while-it-holds-mem-admit
  (with-repo
    (fn [dir]
      (let [{:keys [exit err]} (run dir {"GATE_NO_WAIT" "1"} tu/bash "-c"
                                    (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh"
                                         " && " (live-holder dir "test-parallel.sh")
                                         " && printf '%s\\n' \"$h abc 0 user:a lein test-parallel\""
                                         " >|\"$(box_state_dir)/mem-admit\""
                                         " && memory_admit_take lein test-parallel"))]
        (is (= 75 exit) "GATE_NO_WAIT exits 75 while a live suite holds mem-admit")
        (is (str/includes? err "user:a") "the refusal names the holder"))
      (doseq [[holder take expected why]
              [["test-matrix.sh" "GATE_NO_WAIT=1 memory_admit_take lein gate; echo $?" "75"
                "a live matrix holds mem-admit against a suite"]
               ["test-parallel.sh" "memory_admit_try lein test-matrix; echo $?" "1"
                "a matrix's try returns 1 at once while a live suite holds mem-admit"]]]
        (is (= expected
               (str/trim (:out (run dir {} tu/bash "-c"
                                    (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh"
                                         " && " (live-holder dir holder)
                                         " && printf '%s\\n' \"$h abc 0 user:a lein x\""
                                         " >|\"$(box_state_dir)/mem-admit\""
                                         " && " take " 2>/dev/null")))))
            why))
      (is (= "taken"
             (slots dir (str "printf '9999999 abc 0 user:c lein gate\\n' >|\"$(box_state_dir)/mem-admit\""
                             " && memory_admit_try lein test-matrix"
                             " && [[ \"$(cut -d' ' -f1 \"$(box_state_dir)/mem-admit\")\" == $$ ]] && printf taken")))
          "a matrix's try breaks a dead holder's line and takes mem-admit")
      (is (= "taken released"
             (slots dir (str "memory_admit_take lein test-parallel && f=$(box_state_dir)/mem-admit"
                             " && [[ -e $f ]] && printf 'taken '"
                             " && memory_admit_settle 9999999 && [[ ! -e $f ]] && printf released")))
          "a suite whose shards have all ended releases mem-admit without waiting"))))

(deftest a-suite-counts-the-jvms-below-its-shell
  (with-repo
    (fn [dir]
      (let [own (ProcessHandle/current)
            parent (.pid ^ProcessHandle (.get (.parent own)))
            cmd (slots dir (str "ps -o command= -p " (.pid own)))]
        (tu/with-requirement (and (re-find #"^\S*java\s" cmd) (str/includes? cmd "vaelii"))
          "this JVM's command line names no `java` executable and no vaelii path"
          (is (<= 1 (parse-long (slots dir (str "vaelii_jvms_below " parent))))
              "this test JVM runs below its parent")
          (is (<= 1 (parse-long (slots dir (str "vaelii_jvms_below 9999999 " parent))))
              "a JVM below any one of several pids counts")
          (is (= "0" (slots dir "vaelii_jvms_below $$"))
              "no JVM runs below a shell that started none"))))))

(deftest a-gate-slot-is-taken-only-while-one-is-free-or-stale
  (with-repo
    (fn [dir]
      ;; `gate_slot_take` reads a slot as held while its pid is alive and runs gate.sh or
      ;; test-parallel.sh. The shell starts that holder itself as `$h`, so this test forks no
      ;; JVM (multi_jvm_test).
      (let [take-slot (fn [slot-2]
                        (run dir {"GATE_NO_WAIT" "1"} tu/bash "-c"
                             (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh"
                                  " && " (live-holder dir "gate.sh")
                                  " && d=$(box_state_dir)"
                                  " && printf '%s\\n' \"$h abc 0 user:a lein gate\" >|\"$d/gate-lock.1\""
                                  " && printf '%s\\n' \"" slot-2 "\" >|\"$d/gate-lock.2\""
                                  " && gate_slot_take lein gate && basename \"$GATE_SLOT\"")))]
        (let [{:keys [exit err]} (take-slot "$h abc 0 user:b lein gate")]
          (is (= 75 exit) "GATE_NO_WAIT exits 75 while both slots are held")
          (is (and (str/includes? err "user:a") (str/includes? err "user:b"))
              "the refusal names every holder"))
        ;; above macOS's and Linux's default pid ceilings, so no process holds it
        (let [{:keys [exit out]} (take-slot "9999999 abc 0 user:c lein gate")]
          (is (= 0 exit))
          (is (= "gate-lock.2" (str/trim out)) "a dead holder's slot is broken and taken"))
        (is (= "" (slots dir {"GATE_MAX_CONCURRENT" "0" "GATE_NO_WAIT" "1"}
                         "gate_slot_take lein gate && printf %s \"$GATE_SLOT\""))
            "a cap of 0 takes no slot")))))

(deftest a-gate-slot-taken-in-one-clone-is-held-in-every-clone
  (with-repo
    (fn [^File a]
      (with-repo
        (fn [^File b]
          ;; `a` takes the one slot from a live test-parallel.sh, as a `lein test-parallel`
          ;; outside `lein gate` does, and writes `taken`; `b` reads the same box state.
          (spit (io/file a "test-parallel.sh")
                (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh\n"
                     "gate_slot_take lein test-parallel :default && : >taken\n"
                     "trap 'kill $! 2>/dev/null; exit' TERM\nsleep 300 &\nwait\n"))
          (let [a-path (tu/posix-path a)
                {:keys [exit err]}
                (run b {"VAELII_BOX_STATE_DIR" (box-state a) "GATE_MAX_CONCURRENT" "1"
                        "GATE_NO_WAIT" "1"}
                     tu/bash "-c"
                     (str ". " (tu/posix-path checkout) "/scripts/lib/slots.sh"
                          " && { (cd " a-path " && exec \"$BASH\" test-parallel.sh) & h=$!;"
                          " trap 'kill $h' EXIT; }"
                          " && for _ in $(seq 200); do [[ -e " a-path "/taken ]] && break; sleep 0.1; done"
                          " && gate_slot_take lein gate"))]
            (is (= 75 exit) "GATE_NO_WAIT exits 75 in `b` while `a` holds the slot")
            (is (str/includes? err "lein test-parallel :default") "the refusal names the command")
            (is (str/includes? err (.getName a)) "and the checkout the holder runs in")))))))

(deftest the-locks-take-and-restore-without-hard-links
  (with-repo
    (fn [^File dir]
      ;; Android refuses link(2); this `ln` refuses every call the same way
      (let [stub (io/file dir "nolink/ln")
            env' {"PATH" (str (tu/posix-path (.getParentFile stub)) ":" (get env "PATH"))}]
        (io/make-parents stub)
        (spit stub (str "#!" @bash-path "\nexit 1\n"))
        (.setExecutable stub true)
        (slots dir env' "printf 'live\\n' >|\"$(matrix_state_dir)/lock\"")
        (slots dir env' "lock_break_stale \"$(matrix_state_dir)/lock\" stale")
        (is (= "live" (slots dir "cat \"$(matrix_state_dir)/lock\""))
            "a lock taken since the read goes back")
        (is (= "" (slots dir env' (str "matrix_lock_take abc /r"
                                       " && [[ \"$(cut -d' ' -f2 \"$(matrix_state_dir)/lock\")\" == abc ]]"
                                       " || printf refused")))
            "the matrix lock breaks a dead holder's line and is taken")
        ;; the take runs beside a watchdog, so a take that never succeeds fails in 20s
        ;; rather than waiting forever on the dead holder it keeps breaking
        (is (= "gate-lock"
               (slots dir (assoc env' "GATE_MAX_CONCURRENT" "1")
                      (str "printf '9999999 abc 0 user:c lein gate\\n' >|\"$(box_state_dir)/gate-lock\""
                           " && { gate_slot_take lein gate && basename \"$GATE_SLOT\"; } & p=$!"
                           "; { sleep 20; kill $p; } 2>/dev/null & w=$!"
                           "; wait $p; kill $w 2>/dev/null; true")))
            "a dead holder's slot is broken and taken")))))

(deftest the-configurations-a-yield-stopped-are-listed-until-a-run-takes-them
  (with-repo
    (fn [dir]
      (slots dir "matrix_yield_stopped_add rete disk-log")
      (slots dir "matrix_yield_stopped_add rete")
      (is (= "disk-log\nrete" (slots dir "matrix_yield_stopped")) "each listed once")
      (slots dir "matrix_yield_stopped_take rete memory")
      (is (= "disk-log" (slots dir "matrix_yield_stopped")) "a take removes what it names")
      (slots dir "matrix_yield_stopped_take disk-log")
      (is (= "" (slots dir "matrix_yield_stopped"))))))

(deftest the-cooldown-holds-from-a-red-until-it-expires-or-a-green
  (with-repo
    (fn [dir]
      (let [red (fn [age] (slots dir (str "printf '%s /r\\n' $(( $(date +%s) - " age " ))"
                                          " >|\"$(matrix_state_dir)/red\"")))]
        (slots dir "matrix_red_mark /r")
        (is (str/ends-with? (slots dir "matrix_red_recent") " /r") "a red just marked holds")
        (is (= "" (slots dir {"MATRIX_RED_COOLDOWN" "0"} "matrix_red_recent"))
            "a cooldown of 0 turns it off")
        (red 1801)
        (is (= "" (slots dir "matrix_red_recent")) "past the default 1800 seconds it lapses")
        (is (not= "" (slots dir {"MATRIX_RED_COOLDOWN" "3600"} "matrix_red_recent"))
            "a longer cooldown still holds it")
        (red 0)
        (slots dir "matrix_red_clear")
        (is (= "" (slots dir "matrix_red_recent")) "a green clears it")))))

(defn- copy-scripts! [^File dir]
  (doseq [rel (cons "scripts/test-matrix.sh"
                    (for [^File f (.listFiles (io/file checkout "scripts/lib"))]
                      (str "scripts/lib/" (.getName f))))]
    (let [to (io/file dir rel)]
      (io/make-parents to)
      (Files/copy (.toPath (io/file checkout rel)) (.toPath to)
                  ^"[Ljava.nio.file.CopyOption;" (into-array [StandardCopyOption/REPLACE_EXISTING])))))

(deftest a-matrix-in-the-cooldown-refuses-and-names-the-red-run
  (with-repo
    (fn [^File dir]
      (copy-scripts! dir)
      (let [run-dir (io/file dir "logs/test-matrix/run-1")
            t       "vaelii.some-test/a-failing-test"]
        (.mkdirs run-dir)
        (spit (io/file run-dir "summary.tsv")
              (str "config\tkind\trevision\tstate\tseconds\tsummary\tcounts\n"
                   "rete\tsweep\tabc12345\tfailed\t60\t\t\n"
                   "disk-snapshot\tbackend\tabc12345\tfailed\t60\t\t\n"
                   "overlay\tbackend\tabc12345\tfailed\t60\t\t\n"))
        (spit (io/file run-dir "failures.tsv") (str t "\tdisk-snapshot\n" t "\trete\n"))
        (spit (io/file run-dir "requested-by") "session:s1\n")
        (spit (io/file run-dir "queue-dropped") "0123456789ab :default session:s2,user:u\n")
        (slots dir (str "matrix_red_mark " (tu/posix-path run-dir)))
        (let [{:keys [exit out]} (run dir {} tu/bash "scripts/test-matrix.sh" "--no-tty" "memory")]
          (is (= 75 exit) "the refusal is exit 75, the not-started status")
          (testing "the notice names the red run and whose it was"
            (is (str/includes? out (tu/posix-path run-dir)))
            (is (str/includes? out "revision:   abc12345"))
            (is (str/includes? out "in charge:  session:s1")))
          (testing "the requests the red run dropped are named"
            (is (str/includes? out "session:s2, user:u (--owed=01234567 :default), not run")))
          (testing "each failing test with its configurations and a one-configuration re-run"
            (is (str/includes? out (str t " — disk-snapshot rete")))
            (is (str/includes? out (str "env VAELII_TEST_BACKEND=disk-snapshot lein test :only " t))))
          (testing "a configuration that failed without naming a test points at its log"
            (is (str/includes? out "overlay — no failing test named")))
          (is (not (.exists (io/file dir ".git/vaelii-matrix/lock"))) "no lock was taken"))))))

(def ^:private fake-lein
  "The body of a `lein`, below its `#!`: its first call commits when `$FAKE_MOVE` is set
  and exits `$FAKE_FIRST`, its second and third sleep until killed, and later calls pass.
  `mkdir` numbers the calls atomically."
  (str "k=1; until mkdir \"$FAKE/s$k\" 2>/dev/null; do k=$((k + 1)); done\n"
       "(( k == 1 )) && [[ -n \"${FAKE_MOVE:-}\" ]] && git -C \"$FAKE/..\" -c user.name=t"
       " -c user.email=t@t -c commit.gpgsign=false commit -q --allow-empty -m moved\n"
       "(( k == 1 )) && exit \"${FAKE_FIRST:-0}\"\n"
       "(( k <= 3 )) && exec sleep 300\n"
       "exit 0\n"))

(defn- owing-the-disk-configurations!
  "Copy the scripts into `dir` and commit a file that owes the three disk configurations."
  [^File dir]
  (copy-scripts! dir)
  (spit (io/file dir ".gitignore") "scripts/\nlogs/\ntestbench/\nfake/\n")
  (io/make-parents (io/file dir "src/vaelii/impl/disk/x.clj"))
  (spit (io/file dir "src/vaelii/impl/disk/x.clj") "x\n")
  (git! dir "add" ".")
  (git! dir "commit" "-q" "-m" "three"))

(defn- run-owed-behind-a-request
  "In a fresh repository whose last commit owes the three disk configurations, queue a
  request and run `--owed` over a fake `lein`; the run's result and the repository."
  [^File dir first-exit & [extra]]
  (owing-the-disk-configurations! dir)
  (let [fake (io/file dir "fake")
        lein (io/file fake "bin/lein")
        base (git! dir "rev-parse" "HEAD~1")]
    (io/make-parents lein)
    (spit lein (str "#!" @bash-path "\n" fake-lein))
    (.setExecutable lein true)
    (slots dir (str "matrix_queue_add " base " :default session:waiting"))
    (run dir (merge {"FAKE" (tu/posix-path fake) "FAKE_FIRST" (str first-exit) "MATRIX_JOBS" "3"
                     "PATH" (str (tu/posix-path (io/file fake "bin")) ":" (get env "PATH"))}
                    extra)
         tu/bash "scripts/test-matrix.sh" "--no-tty" (str "--owed=" base))))

(defn- run-dirs [^File dir]
  ;; `run-*` only: `latest` links to one of them
  (filter #(str/starts-with? (.getName ^File %) "run-") (.listFiles (io/file dir "logs/test-matrix"))))

(defn- summaries [^File dir]
  (keep #(let [f (io/file % "summary.tsv")] (when (.exists f) (slurp f))) (run-dirs dir)))

(deftest ^:slow an-owed-run-behind-a-queued-request-ends-at-its-first-verdict
  (testing "a green first verdict yields: the rest stop, and the next matrix runs them"
    (with-repo
      (fn [^File dir]
        (let [{:keys [exit out]} (run-owed-behind-a-request dir 0)
              ;; the yield starts the next matrix detached; wait for it to release the lock
              done? #(and (= 2 (count (summaries dir)))
                          (not (.exists (io/file dir ".git/vaelii-matrix/lock"))))
              _     (loop [n 0] (when (and (not (done?)) (< n 300)) (Thread/sleep 200) (recur (inc n))))
              rows  (summaries dir)]
          (is (= 75 exit) "a yield exits 75, the queued status")
          (is (str/includes? out "yielded to a queued request"))
          (is (= [0 2] (sort (map #(count (re-seq #"\tstopped\t" %)) rows)))
              "the yielding run stopped two, and the next matrix stopped none")
          (is (= "" (slots dir "matrix_yield_stopped"))
              "the next matrix took the two stopped configurations off `yield-stopped`")
          (is (= 0 (:exit (run dir {} tu/bash "scripts/test-matrix.sh" "--no-tty"
                               "--covered=HEAD~1..HEAD")))
              "the next matrix covers every configuration the yielding run stopped")))))
  (testing "a red first verdict halts the run and drops the queue"
    (with-repo
      (fn [^File dir]
        (let [{:keys [exit]} (run-owed-behind-a-request dir 1)]
          (is (= 1 exit))
          (is (= 1 (count (summaries dir))) "no next matrix starts")
          (is (= 2 (count (re-seq #"\tstopped\t" (first (summaries dir))))))
          (is (not= "" (slots dir "matrix_red_recent")) "the cooldown holds")))))
  (testing "a red first verdict under a moving HEAD starts no cooldown and queues itself again"
    (with-repo
      (fn [^File dir]
        (let [{:keys [exit out]} (run-owed-behind-a-request dir 1 {"FAKE_MOVE" "1"})
              done? #(and (= 2 (count (summaries dir)))
                          (not (.exists (io/file dir ".git/vaelii-matrix/lock"))))
              _     (loop [n 0] (when (and (not (done?)) (< n 300)) (Thread/sleep 200) (recur (inc n))))]
          (is (= 75 exit) "the run queued itself, the queued status")
          (is (str/includes? out "red under a moving tree"))
          (is (= 1 (count (filter #(.exists (io/file ^File % "tree-moved")) (run-dirs dir)))))
          (is (= "" (slots dir "matrix_red_recent")) "no cooldown")
          (is (= 2 (count (summaries dir))) "the queue started the next matrix")
          (is (= 0 (:exit (run dir {} tu/bash "scripts/test-matrix.sh" "--no-tty"
                               "--covered=HEAD~2..HEAD~1")))
              "the next matrix covers the commit the moved run owed"))))))

(deftest covered-passes-over-a-failure-of-a-run-whose-tree-moved
  (with-repo
    (fn [^File dir]
      (owing-the-disk-configurations! dir)
      (let [run-dir (io/file dir "logs/test-matrix/run-1")
            rev     (git! dir "rev-parse" "--short" "HEAD")
            covered #(:exit (run dir {} tu/bash "scripts/test-matrix.sh" "--no-tty" "--covered=HEAD"))]
        (.mkdirs run-dir)
        (spit (io/file run-dir "summary.tsv")
              (apply str "config\tkind\trevision\tstate\tseconds\tsummary\tcounts\n"
                     (for [c ["disk-log" "disk-memory" "disk-snapshot"]]
                       (str c "\tbackend\t" rev "\tfailed\t60\t\t\n"))))
        (is (= 1 (covered)) "a failure at a revision holding the commit is red")
        (spit (io/file run-dir "tree-moved") "")
        (is (= 75 (covered)) "the same failure under a moved tree leaves the commit not yet run")))))

(deftest ^:slow a-signal-during-the-interrupt-stop-does-not-cut-it-short
  ;; The fake `lein` ignores SIGTERM, so the stop waits its 5 s before SIGKILL, and the
  ;; second signal lands inside that wait.  `set -m` keeps SIGINT trappable in the job.
  (with-repo
    (fn [^File dir]
      (copy-scripts! dir)
      (let [fake (io/file dir "fake")
            lein (io/file fake "bin/lein")
            wait-for "for _ in $(seq 300); do %s && break; sleep 0.1; done\n"]
        (io/make-parents lein)
        (spit lein (str "#!" @bash-path "\ntrap '' TERM\n: >\"$FAKE/started\"\nexec sleep 300\n"))
        (.setExecutable lein true)
        (let [{:keys [out]} (run dir {"FAKE" (tu/posix-path fake)
                                      "PATH" (str (tu/posix-path (io/file fake "bin")) ":" (get env "PATH"))}
                                 tu/bash "-c"
                                 (str "set -m\n"
                                      "bash scripts/test-matrix.sh --no-tty memory >fake/out 2>&1 &\n"
                                      "m=$!\n"
                                      (format wait-for "[ -e fake/started ]")
                                      "kill -INT $m\n"
                                      (format wait-for "grep -q 'stopping every running suite' fake/out")
                                      "kill -TERM $m\n"
                                      "wait $m; echo \"exit $?\"\n"))]
          (is (= "exit 130" (str/trim out)) "the stop ran to its own exit")
          (is (not (.exists (io/file dir ".git/vaelii-matrix/lock"))) "the stop released the lock")
          (is (some #(str/includes? % "\tinterrupted\t") (summaries dir))
              "the stop wrote the summary"))))))
