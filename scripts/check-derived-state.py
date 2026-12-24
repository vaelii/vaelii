#!/usr/bin/env python3
"""scripts/check-derived-state.py — every piece of state the engine keeps has a register row.

`vaelii.impl.caches/register-derived` is the derived-state register (docs/caches.md):
each row declares its key, what it reads and the write events that retire it.  A
structure without a row is one no test checks against the writes that move it.  This
check fails on two kinds of unregistered state:

  - a top-level `defonce` under `src/vaelii/impl/`, or a top-level `def` whose value is
    an atom, a volatile or a `java.util.concurrent` structure, that no
    `register-derived` or `register-cache` form in the same file names as `#'name`;
  - a field of the `Reasoning` record (`vaelii.impl.types.reasoning`) that no
    `register-derived` form locates with `:at [[:field …]]`;
  - a row id in `scripts/derived-state-features.edn` that no `register-derived` form
    declares, or one that two features name;
  - a `register-derived` form with no `:holds-content? true|false`, or one declaring
    true that `HOLDS_CONTENT` does not name: such a row holds a sentence the KB holds or
    would hold outside every store (docs/nmtms.md, "3. Separated state");
  - a row of kind `:index` or `:cache`, computed at the write or the settle, whose
    `:reads` do not reach M1 and whose namespace does not implement `IndexStore`, that
    `OUTSIDE_INDEX` does not name: such a row keeps a belief-free index outside the
    IndexStore (the same section);
  - a row with no `:covered-by`, unless `COVERAGE_OWED` names it, or a `:covered-by`
    naming a `lein perf` check (`bench/vaelii/bench/perf.clj`) or a perf-ab probe
    (`bench/vaelii/bench/ab.clj`) that does not exist: the check names the measurement
    that fails when the structure is replaced by a recompute at its read (docs/caches.md,
    "The derived-state register");
  - an entry in `COVERAGE_OWED` naming a row that declares `:covered-by`, a row the
    register does not declare, or a row not present at the freeze: the frozen list only
    shrinks, so an addition fails.

The keys inside a field that holds several rows' entries (`:taxonomy`,
`:nogood-candidates`) are written from many namespaces under keys that
are partly data (a reader), so `derived_state_test` checks them at run time instead.

State that is not derived from the KB's knowledge (instrumentation, storage spaces,
locks, configuration, warning flags, native handles) is named in `NOT_DERIVED` below
with the reason.  An entry there that names no stateful def, or one that is registered,
fails too, so the list cannot go stale.

    scripts/check-derived-state.py     # exit 1 on a finding
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
IMPL = ROOT / "src" / "vaelii" / "impl"
REASONING = IMPL / "types" / "reasoning.clj"
FEATURES = ROOT / "scripts" / "derived-state-features.edn"
PERF = ROOT / "bench" / "vaelii" / "bench" / "perf.clj"
AB = ROOT / "bench" / "vaelii" / "bench" / "ab.clj"

# `(file relative to src/vaelii/impl, var or Reasoning field) -> reason`.
NOT_DERIVED: dict[tuple[str, str], str] = {
    ("asp/clingo.clj", "lib"): "the native clingo library handle",
    ("asp/solver.clj", "clasp-usable"): "a probe of the environment for the clasp binary",
    ("asp/solver.clj", "clingo-verdict"): "whether the native clingo library loads",
    ("asp/solver.clj", "clingo-vm-error-logged?"): "a one-time warning flag",
    ("budget.clj", "running"): "a count of the metered reads running",
    ("caches.clj", "derived"): "the derived-state register itself",
    ("caches.clj", "registry"): "the cache register itself",
    ("caches.clj", "the-profile"): "configuration: the cache scale, pressure and overrides",
    ("caches.clj", "guard"): "the memory-pressure guard's listener state",
    ("caches.clj", "critical"): "the heap mark's and the guard's reading of the last collection",
    ("caches.clj", "heap-mark"): "the heap mark's armed pool: JVM-wide listener state",
    ("caches.clj", "guard-lifecycle"): "a lock",
    ("caches.clj", "tallying"): "instrumentation: the derived-state event instrument's state",
    ("call_cap.clj", "caps"): "instrumentation: the cap of each named counted call",
    ("call_cap.clj", "counts"): "instrumentation: per-KB counts of named counted calls",
    ("columnar.clj", "state-spaces"): "storage: the columnar index spaces",
    ("dense_kv.clj", "index-spaces"): "storage: the dense index spaces",
    ("disk/backend.clj", "stores"): "storage: the open disk stores by directory",
    ("disk/durability.clj", "registry"): "storage lifecycle: the stores the daemon syncs",
    ("disk/durability.clj", "next-id"): "storage lifecycle: a registration counter",
    ("disk/durability.clj", "scheduler"): "storage lifecycle: the sync executor",
    ("disk/durability.clj", "shutdown-hook"): "storage lifecycle: the JVM shutdown hook",
    ("disk/durability.clj", "compaction-executor"): "storage lifecycle: the compaction executor",
    ("disk/durability.clj", "compaction-in-flight"): "storage lifecycle: the stores compacting",
    ("disk/durability.clj", "last-compact-check-ms"): "storage lifecycle: the compaction throttle",
    ("disk/durability.clj", "compaction-paused"): "storage lifecycle: the pause count",
    ("disk/durability.clj", "compaction-stopped"): "storage lifecycle: the stop flag",
    ("disk/durability.clj", "lifecycle"): "a lock",
    ("disk/durability.clj", "quiescence"): "a lock",
    ("disk/durability.clj", "writes-in-flight"): "storage lifecycle: the public writes running",
    ("disk/durability.clj", "abort-requested"): "storage lifecycle: a shutdown's stop request",
    ("progress.clj", "timer"): "the executor that logs the progress lines no tick does",
    ("disk/files.clj", "dir-fsync-warned"): "a one-time warning flag",
    ("disk/index_snapshot.clj", "image-state"): "the write cadence of the index image",
    ("disk/index_snapshot.clj", "mmap"): "a delay over the optional JDK 22+ mmap functions",
    ("disk/lock.clj", "held"): "the directory locks this process holds",
    ("disk/record_store.clj", "rewrite-barrier"): "a test hook inside compaction",
    ("feed.clj", "dispatch"): "the renderer `vaelii.core` installs",
    ("foreign.clj", "registered"): "configuration: the reader formats registered in code",
    ("io/frames.clj", "open-readers"): "resource lifecycle: the frame readers to close",
    ("io/thaw.clj", "installed"): "the thaw allowlist hook",
    ("io/thaw.clj", "original-read-record"): "the thaw allowlist hook",
    ("io/thaw.clj", "original-read-deftype"): "the thaw allowlist hook",
    ("kb.clj", "default-ram-space-opens"): "a one-time warning counter",
    ("logging.clj", "dial"): "configuration: the log level",
    ("memory.clj", "record-spaces"): "storage: the in-memory record spaces",
    ("memory.clj", "record-counters"): "storage: the in-memory handle counters",
    ("memory.clj", "record-reserved"): "storage: the handle ranges each in-memory space skips for its forks",
    ("memory.clj", "space-reasoners"): "storage: the reasoner set each in-memory record space records",
    ("memory.clj", "index-spaces"): "storage: the in-memory index spaces",
    ("memory.clj", "engine-space-seq"): "a private space id counter",
    ("naming.clj", "advised"): "a one-time warning set",
    ("observe.clj", "neighbour-hits"): "instrumentation: R7's process counters",
    ("observe.clj", "neighbour-misses"): "instrumentation: R7's process counters",
    ("observe.clj", "on-add"): "the store observer hooks R9 installs",
    ("overlay/follow.clj", "registry"): "storage: the weak registry of mounted forks each base record store notifies",
    ("overlay/follow.clj", "id-counter"): "a monotonic id counter for follower registry keys",
    ("overlay/follow.clj", "token-counter"): "a monotonic token counter for retained old sentexes",
    ("observe.clj", "store-registry"): "storage: the change counts each open store's values share, held weakly",
    ("observe.clj", "on-remove"): "the store observer hooks R9 installs",
    ("profile.clj", "tally"): "instrumentation: the profiler",
    ("rete.clj", "reg-queue"): "the reference queue R9's weak keys are purged through",
    ("settle_phases.clj", "clock"): "instrumentation: the settle phase clock",
    ("types/reasoning.clj", "violations"): "a report ledger of what writes exposed, read by no derivation",
    ("types/reasoning.clj", "settle-stats"): "instrumentation: settle pass counts",
    ("types/reasoning.clj", "chain-stats"): "instrumentation: chaining run counts",
}

# `row id -> what its entries hold`: the rows still holding KB content outside the KB.
# An entry leaves when its row's content becomes stored sentexes; an entry naming a row
# that does not declare `:holds-content? true` fails, so the list only shrinks.
HOLDS_CONTENT: dict[str, str] = {
    "S5": "closed-extent and separation refusals",
}

# `row id -> what it indexes`: the rows still holding a belief-free index outside the
# IndexStore.  Same shrink-only rule as HOLDS_CONTENT.
OUTSIDE_INDEX: dict[str, str] = {
    "R9": "the rete matcher's facts by functor and argument, held only under "
          "`VAELII_RETE=1` or `rete/track!`",
}

# The rows the register declares at the freeze this list records.  `COVERAGE_OWED` names
# only these, so an addition to it fails.
ROWS_AT_COVERAGE_FREEZE: frozenset[str] = frozenset({
    "S5", "S7", "T1", "T2", "T3", "T4", "T5", "T7", "T10", "T11", "T12", "T13",
    "M1", "M2", "M3", "M4", "M5",
    "J1", "J2", "J4", "J5", "J6",
    "N1", "N2", "N3", "N5", "N6", "N7", "N8", "N9", "N10",
    "X1", "X3", "X4", "X5", "D3",
    "Q1", "Q2", "Q3", "Q4", "Q5", "Q6", "Q7", "Q8", "Q9", "Q10", "Q11", "Q12",
    "R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10", "R11", "R12", "R13",
    "R14",
    "K1", "K2", "K3", "K4", "K5", "K6", "K7", "K8", "K9", "K10", "K11", "K12", "K13",
    "K14",
})

# The frozen list: the rows present at the freeze that name no perf check or perf-ab
# probe.  It may only shrink: a row leaves it when it gains `:covered-by` or is deleted,
# and an entry not in `ROWS_AT_COVERAGE_FREEZE` fails as an addition.
COVERAGE_OWED: frozenset[str] = frozenset({
    "S5", "S7", "T1", "T2", "T3", "T4", "T5", "T7", "T10", "T11", "T13",
    "M1", "M2", "M3", "M4", "M5",
    "J1", "J2", "J4", "J5", "J6",
    "N1", "N2", "N6", "N7", "N10",
    "X1", "X3", "X4", "X5", "D3",
    "Q1", "Q2", "Q3", "Q4", "Q5", "Q6", "Q7", "Q8", "Q9", "Q10", "Q11", "Q12",
    "R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10", "R11", "R12", "R13",
    "R14",
    "K1", "K2", "K3", "K4", "K5", "K6", "K7", "K8", "K9", "K10", "K11", "K12", "K13",
    "K14",
})

# The row whose entries are the beliefs; a row reading it, directly or through other
# rows, reads belief.
BELIEF_ROW = "M1"

STATEFUL_DEF_BODY = re.compile(
    r"^\s*\((?:atom|volatile!|observe/held-atom|held-atom|ref|agent)\b"
    r"|^\s*\((?:java\.util\.concurrent\.[\w.$]+|Atomic\w+|ConcurrentHashMap|WeakHashMap|"
    r"java\.util\.WeakHashMap|java\.util\.LinkedHashMap|LinkedHashMap)\.")
REGISTER = re.compile(r"\((?:caches/)?register-(?:derived|cache)\b")
DERIVED = re.compile(r"\((?:caches/)?register-derived\s+\{:id\s+:([A-Z]+\d+)\b")
HOLDS = re.compile(r":holds-content\?\s+(true|false)\b")
READS = re.compile(r":reads\s+\[([^\]]*)\]")
KIND = re.compile(r":kind\s+:([\w-]+)")
COMPUTED = re.compile(r":computed\s+:([\w-]+)")
INDEX_STORE_IMPL = re.compile(r"^\s*p/IndexStore\s*$", re.M)
COVERED_BY = re.compile(r":covered-by\s+\{([^}]*)\}")


def top_level_forms(text: str):
    """Yield `(start, end)` spans of the top-level forms in `text`, skipping strings,
    character literals and comments when counting brackets."""
    i, n, depth, start = 0, len(text), 0, None
    while i < n:
        c = text[i]
        if c == ";":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if c == "\\" and i + 1 < n:
            i += 2
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if c in "([{":
            if depth == 0:
                start = i
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0 and start is not None:
                yield start, i + 1
                start = None
        i += 1


def skip_meta(s: str, i: int) -> int:
    """The index past whitespace and any `^meta` forms at `i`."""
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i < len(s) and s[i] == "^":
            i += 1
            if i < len(s) and s[i] == "{":
                for a, b in top_level_forms(s[i:]):
                    i += b
                    break
            else:
                while i < len(s) and not s[i].isspace():
                    i += 1
            continue
        return i


def def_name_and_body(form: str):
    """`(head, name, body)` of a top-level `def`/`defonce`, or None."""
    m = re.match(r"\((defonce|def)\s", form)
    if not m:
        return None
    i = skip_meta(form, m.end())
    j = i
    while j < len(form) and not form[j].isspace() and form[j] not in "()":
        j += 1
    name = form[i:j]
    body = form[j:]
    # a docstring between the name and the value
    k = skip_meta(body, 0)
    if body[k:k + 1] == '"':
        k += 1
        while k < len(body) and body[k] != '"':
            k += 2 if body[k] == "\\" else 1
        body = body[k + 1:]
    return m.group(1), name, body


def covered_by(form: str) -> dict[str, list[str]] | None:
    """`{"perf": [check …], "perf-ab": [probe …]}` of a `register-derived` form's
    `:covered-by` map, or None when the form has none."""
    m = COVERED_BY.search(form)
    if not m:
        return None
    out: dict[str, list[str]] = {}
    for k, vec in re.findall(r":(perf-ab|perf)\s+\[([^\]]*)\]", m.group(1)):
        out.setdefault(k, []).extend(re.findall(r":([\w-]+)", vec))
    return out


def coverage_findings(rel: str, line: int, rid: str, form: str, checks: set[str],
                      probes: set[str], owed: frozenset[str]) -> list[str]:
    """The findings on row `rid`'s `:covered-by`, registered at `rel:line`: one for a row
    with no `:covered-by` that `owed` does not name, for an empty one, and for each name
    no check or probe carries."""
    cov = covered_by(form)
    if cov is None:
        return [] if rid in owed else [
            f"{rel}:{line}: row {rid} names no `:covered-by` perf check or perf-ab probe, "
            f"and is not in COVERAGE_OWED"]
    out = []
    if not any(cov.values()):
        out.append(f"{rel}:{line}: row {rid}'s `:covered-by` names no check or probe")
    out.extend(f"{rel}:{line}: row {rid}'s `:covered-by` names `:{c}`, no `lein perf` check"
               for c in cov.get("perf", []) if c not in checks)
    out.extend(f"{rel}:{line}: row {rid}'s `:covered-by` names `:{c}`, no perf-ab probe"
               for c in cov.get("perf-ab", []) if c not in probes)
    return out


def frozen_list_findings(owed: frozenset[str], frozen: frozenset[str],
                         rows: dict[str, tuple], covered: set[str]) -> list[str]:
    """The findings on the frozen `COVERAGE_OWED` list: an entry naming a row outside
    `frozen` (an addition), a row the register does not declare (deleted), or a row that
    declares `:covered-by` (it leaves the list when it gains one)."""
    out = []
    for rid in sorted(owed):
        if rid not in frozen:
            out.append(f"COVERAGE_OWED names {rid}, which is not a row present at the "
                       f"freeze: an addition to the frozen list fails")
        elif rid not in rows:
            out.append(f"COVERAGE_OWED names {rid}, which no row is: drop it from the list")
        elif rid in covered:
            out.append(f"{rows[rid][0]}: row {rid} declares `:covered-by` and "
                       f"COVERAGE_OWED still names it")
    return out


# The coverage rule's own fixture.  A row with no `:covered-by` outside the frozen list
# fails, in any file, as do an empty `:covered-by` and a name no check or probe carries.
# A covered row and a frozen row pass.  The frozen list fails on an addition, a deleted
# row and a row declaring `:covered-by`.
COVERAGE_FIXTURE = [
    ("decide/arity.clj", "Z1", "(caches/register-derived {:id :Z1 :kind :cache})"),
    ("decide/arity.clj", "Z2", "(caches/register-derived {:id :Z2 "
                               ":covered-by {:perf [:ok-check] :perf-ab [:no-probe]}})"),
    ("decide/arity.clj", "Z3", "(caches/register-derived {:id :Z3 "
                               ":covered-by {:perf [:no-check] :perf-ab [:ok-probe]}})"),
    ("decide/arity.clj", "Z4", "(caches/register-derived {:id :Z4 :kind :cache})"),
    ("decide/arity.clj", "Z5", "(caches/register-derived {:id :Z5 "
                               ":covered-by {:perf [:ok-check] :perf-ab [:ok-probe]}})"),
    ("decide/arity.clj", "Z6", "(caches/register-derived {:id :Z6 :covered-by {}})"),
    ("decide/tuple.clj", "Z7", "(caches/register-derived {:id :Z7 "
                               ":covered-by {:perf [:ok-check] :perf-ab [:ok-probe]}})"),
    ("decide/tuple.clj", "Z8", "(caches/register-derived {:id :Z8 :kind :cache})"),
]
COVERAGE_FROZEN = frozenset({"Z1", "Z2", "Z3", "Z4", "Z6", "Z7"})
COVERAGE_ROWS = {"Z1": ("a:1",), "Z2": ("a:1",), "Z3": ("a:1",), "Z4": ("a:1",),
                 "Z5": ("a:1",), "Z6": ("a:1",)}
COVERAGE_OWED_FIXTURE = frozenset({"Z4", "Z5", "Z6", "Z7"})
COVERAGE_COVERED = {"Z2", "Z3", "Z6"}


def main() -> int:
    findings: list[str] = []
    checks = set(re.findall(r"\{:name\s+:([\w-]+)", PERF.read_text()))
    ab = re.search(r"\(def probes\b(.*?)\]\)", AB.read_text(), re.S)
    probes = set(re.findall(r"#'([\w-]+)", ab.group(1))) if ab else set()
    fixture = [f.split(": ")[1] for rel, rid, form in COVERAGE_FIXTURE
               for f in coverage_findings(rel, 1, rid, form, {"ok-check"}, {"ok-probe"},
                                         frozenset({"Z4"}))]
    if fixture != ["row Z1 names no `:covered-by` perf check or perf-ab probe, and is not "
                   "in COVERAGE_OWED", "row Z2's `:covered-by` names `:no-probe`, no perf-ab "
                   "probe", "row Z3's `:covered-by` names `:no-check`, no `lein perf` check",
                   "row Z6's `:covered-by` names no check or probe",
                   "row Z8 names no `:covered-by` perf check or perf-ab probe, and is not "
                   "in COVERAGE_OWED"]:
        findings.append(f"scripts/check-derived-state.py: the coverage rule's own fixture "
                        f"no longer reads as it should: {fixture}")
    list_fixture = frozen_list_findings(COVERAGE_OWED_FIXTURE, COVERAGE_FROZEN,
                                        COVERAGE_ROWS, COVERAGE_COVERED)
    if list_fixture != [
            "COVERAGE_OWED names Z5, which is not a row present at the freeze: an addition "
            "to the frozen list fails",
            "a:1: row Z6 declares `:covered-by` and COVERAGE_OWED still names it",
            "COVERAGE_OWED names Z7, which no row is: drop it from the list"]:
        findings.append(f"scripts/check-derived-state.py: the frozen-list rule's own "
                        f"fixture no longer reads as it should: {list_fixture}")
    covered_rows: set[str] = set()
    stateful: dict[tuple[str, str], str] = {}
    registered_vars: set[tuple[str, str]] = set()
    located_fields: set[str] = set()
    row_ids: set[str] = set()
    content_rows: set[str] = set()
    # row id -> (file:line, reads, kind, computed, owner implements IndexStore)
    rows: dict[str, tuple[str, list[str], str, str, bool]] = {}

    for path in sorted(IMPL.rglob("*.clj")):
        rel = str(path.relative_to(IMPL))
        text = path.read_text()
        index_store = bool(INDEX_STORE_IMPL.search(text))
        for a, b in top_level_forms(text):
            form = text[a:b]
            line = text.count("\n", 0, a) + 1
            d = def_name_and_body(form)
            if d:
                head, name, body = d
                if head == "defonce" or STATEFUL_DEF_BODY.search(body):
                    stateful[(rel, name)] = f"{rel}:{line}"
            for rid in DERIVED.findall(form):
                row_ids.add(rid)
                reads, kind, computed = READS.search(form), KIND.search(form), COMPUTED.search(form)
                rows[rid] = (f"{rel}:{line}",
                             re.findall(r":([\w-]+)", reads.group(1)) if reads else [],
                             kind.group(1) if kind else "", computed.group(1) if computed else "",
                             index_store)
                findings.extend(coverage_findings(rel, line, rid, form, checks, probes,
                                                  COVERAGE_OWED))
                if covered_by(form) is not None:
                    covered_rows.add(rid)
                h = HOLDS.search(form)
                if not h:
                    findings.append(f"{rel}:{line}: row {rid} declares no "
                                    f"`:holds-content? true|false`")
                elif h.group(1) == "true":
                    content_rows.add(rid)
                    if rid not in HOLDS_CONTENT:
                        findings.append(f"{rel}:{line}: row {rid} holds KB content outside "
                                        f"the KB (`:holds-content? true`), and is not in "
                                        f"HOLDS_CONTENT")
            if REGISTER.search(form):
                for v in re.findall(r"#'([\w.*+!?<>=/-]+)", form):
                    registered_vars.add((rel, v.split("/")[-1]))
                for at in re.finditer(r":at\s*\[", form):
                    span = next(top_level_forms(form[at.end() - 1:]), None)
                    if span:
                        vec = form[at.end() - 1:at.end() - 1 + span[1]]
                        located_fields.update(re.findall(r"\[\s*:([\w-]+)", vec[1:]))

    rec = re.search(r"\(defrecord\s+Reasoning\s+\[([^\]]*)\]", REASONING.read_text())
    fields = rec.group(1).split() if rec else []
    if not fields:
        findings.append("types/reasoning.clj: no `defrecord Reasoning` field vector found")

    for key, where in sorted(stateful.items()):
        if key in registered_vars or key in NOT_DERIVED:
            continue
        findings.append(f"{where}: `{key[1]}` holds state and has no register row "
                        f"(`caches/register-derived` naming #'{key[1]}), and is not in "
                        f"NOT_DERIVED")
    for f in fields:
        if f in located_fields or ("types/reasoning.clj", f) in NOT_DERIVED:
            continue
        findings.append(f"types/reasoning.clj: Reasoning field `{f}` has no register row "
                        f"locating it (`:at [[:{f} …]]`), and is not in NOT_DERIVED")
    for key in sorted(NOT_DERIVED):
        if key[0] == "types/reasoning.clj":
            if key[1] not in fields:
                findings.append(f"NOT_DERIVED names `{key[1]}`, which is no Reasoning field")
            elif key[1] in located_fields:
                findings.append(f"NOT_DERIVED names `{key[1]}`, which a register row locates")
        elif key not in stateful:
            findings.append(f"NOT_DERIVED names {key[0]} `{key[1]}`, which is no stateful def")
        elif key in registered_vars:
            findings.append(f"NOT_DERIVED names {key[0]} `{key[1]}`, which is registered")

    findings.extend(f"HOLDS_CONTENT names {r}, which no row declaring "
                    f"`:holds-content? true` is" for r in sorted(HOLDS_CONTENT)
                    if r not in content_rows)

    findings.extend(frozen_list_findings(COVERAGE_OWED, ROWS_AT_COVERAGE_FREEZE,
                                         rows, covered_rows))

    def reads_belief(rid: str, seen: frozenset = frozenset()) -> bool:
        return rid == BELIEF_ROW or (rid in rows and rid not in seen and any(
            reads_belief(r, seen | {rid}) for r in rows[rid][1]))

    outside: set[str] = set()
    for rid, (where, reads, kind, computed, index_store) in sorted(rows.items()):
        if (kind in ("index", "cache") and computed in ("write", "settle")
                and rid not in content_rows and not index_store
                and not reads_belief(rid)):
            outside.add(rid)
            if rid not in OUTSIDE_INDEX:
                findings.append(f"{where}: row {rid} keeps a belief-free index at the write "
                                f"outside the IndexStore, and is not in OUTSIDE_INDEX "
                                f"(docs/nmtms.md, \"3. Separated state\")")
    findings.extend(f"OUTSIDE_INDEX names {r}, which is no belief-free index kept outside "
                    f"the IndexStore" for r in sorted(OUTSIDE_INDEX) if r not in outside)

    featured: dict[str, int] = {}
    for vec in re.findall(r":rows\s*\[([^\]]*)\]", re.sub(r";[^\n]*", "", FEATURES.read_text())):
        for r in re.findall(r":([\w-]+)", vec):
            featured[r] = featured.get(r, 0) + 1
            if r not in row_ids:
                findings.append(f"{FEATURES.relative_to(ROOT)}: `:{r}` is no register row")
    findings.extend(f"{FEATURES.relative_to(ROOT)}: `:{r}` is in {n} features"
                    for r, n in sorted(featured.items()) if n > 1)

    for f in findings:
        print(f)
    regd = sum(1 for k in stateful if k in registered_vars)
    allowed = sum(1 for k in stateful if k in NOT_DERIVED)
    print(f"derived-state: {len(stateful)} stateful defs ({regd} registered, "
          f"{allowed} not derived), {len(fields)} Reasoning fields, "
          f"{len(row_ids)} rows ({len(content_rows)} holding content, "
          f"{len(outside)} indexing outside the IndexStore, "
          f"{len(covered_rows)} covered by perf, {len(COVERAGE_OWED)} on the frozen list), "
          f"{len(featured)} in a feature, "
          f"{len(findings)} findings")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
