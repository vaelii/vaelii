#!/usr/bin/env python3
"""Check that doc claims about the code still match the code.

Scans README.md and docs/**.md for the drift classes that
actually bite. Two checks reach wider than that, because the prose outside docs/ rots the same way
and nothing else reads it: the LINK check (E4) and ARCHAEOLOGY (E7/W7) also read
CHANGELOG.md, CONTRIBUTING.md, CLAUDE.md and .claude/rules/*.md — see
`extra_md_files`. The rest stay on docs/: they check claims about the engine,
and those files describe the project around it.

  E1  defrecord/defprotocol snippets whose name or field list no longer
      matches the definition under src/ (the Atomic/Rule/Deduction class).
  E2  Backticked var refs — `vaelii.x.y/fn` or `alias/fn` for a known
      alias — whose definition is missing from the resolved namespace.  Reads
      every .clj under src/, test/ and bench/ as well as the docs, since a
      comment cites a fn as a doc does and goes stale when the fn is renamed.
      In a .clj the alias resolves through the file's own `:as` and through
      `ALIASES`, and the ref passes when either namespace defines the name.
  E3  VAELII_* env vars that appear nowhere in src/, scripts/, resources/,
      or project.clj.
  E4  The link check: backticked repo paths (docs/x.md, scripts/x,
      src/.../y.clj, resources/...) that do not exist, and — in the markdown
      outside docs/ — relative `[text](path)` targets that resolve to nothing.
      check-doc-links.py resolves markdown links across docs/ and the
      contributor scaffolding; the files here are the ones it does not read.
  E5  A reference from inside the repo to an agent instruction file
      (`CLAUDE.md`, `.claude/...`).  Those are stow-linked from a separate
      dotfiles repo and gitignored here, so a reader who clones this repo
      does not have them: a pointer at one is a dead end, and the knowledge
      belongs in docs/ instead.  Scans source and scripts as well as docs.
  E6  A doc under docs/ that nothing links to — docs/README.md is the map, so
      a doc it does not reach is one nobody finds.
  E7  Archaeology: prose narrating the project's own past ("there used to be",
      "was previously", "the old behaviour", "before the fix").  A doc and a
      comment describe what the code does now; a diff already records how it
      got here.  Only the unambiguous phrasings are errors — plain "X used to
      Y" collides with "used to" meaning *employed to* ("the key used to diff
      against what is stored"), so it is W7 and the hook catches it at the
      keystroke instead.  A phrasing joins E7 only when every sentence that can
      carry it states the project's past: "was the one" stays out, because
      "whether it was the one that closed the subscription" is a live hypothetical,
      and so does "has since moved", because evidence moves at run time.  Scans
      source and scripts as well as docs, plus the markdown in `extra_md_files`.  Two of those files STATE this rule and so
      quote its phrasings in order to ban them; they are exempt by name, the
      same way this checker excludes itself.  Review talk is E7 too: a reviewer
      named as the source of a constraint, a pointer into review notes, a pull
      request as where a fact lives, chat (`REVIEW_TALK`), and `ruled` or
      `ruling` outside the logical sense, docs/defenses.md and koinii (`RULING`).
      The text states the constraint.  An issue number told as an event is E7
      as well ("#59 closed …", "added in #14", "merged (#44)", "before #54"),
      and so is "PR #33" (`ISSUE_EVENT`); an issue number beside a present-tense
      claim passes.
  E8  `(requiring-resolve 'ns/var)` on a literal symbol anywhere under src/
      except vaelii.impl.wiring — a layering cut left at its call site, where
      nothing counts it and nothing stops the next one.  A computed symbol (a
      keyword->var registry) and the optional dependencies E8_OK_TARGETS names are
      exempt.
  E9  Futurology: prose naming work as forthcoming ("on the roadmap", "is the
      next step", "left for a future pass", a `## TODO` section, an `@todo`), in the
      repository text and the shipped ontology's `resources/kb/` files.  E7's mirror
      image and the same argument — the present is the only tense a doc has.
      Stating an ABSENCE is not futurology and is wanted ("there is no beta
      network", "## What is not built"): an absence is a fact about the engine.
      What this bans is the promise attached to one.  Narrower than E7 by
      design, and NOT extended to the files E7 gained: a changelog's whole job
      is to say what a released version does, which is indistinguishable from a commitment in
      every tense the patterns match, and CONTRIBUTING.md carries a forward
      statement about licensing that is a promise on purpose.  Scoping the
      check to the docs that describe the engine keeps it a check about the
      engine.
  E10 A `declare` with no comment above it saying which cycle forces it, or one
      whose every use is below its own definition (so it does nothing).  The
      preferred fix is a reordering; the comment is where "an ordering cannot
      fix this" gets written down.
  E11 Borrowed vocabulary: another system's word for something this engine
      already names.  Cyc's microtheory is our context; its NART and NAUT are
      our reified and structural NAT.  Reads as vaelii's own vocabulary while
      belonging to somebody else, and for a coinage found in no general KR
      literature it also implies a provenance nobody claimed.  Quoting the
      other system is not borrowing — `genlMt` and `BaseKB` are identifiers
      IN OpenCyc, not words for anything here, and go untouched.  Scans the
      sources, the docs, `extra_md_files` and the shipped ontology under
      `resources/kb/`; the allowlist excuses a token where a doc needs the
      borrowed word to explain the borrowing.
  E12 A doc under docs/ whose title is not followed by the three orientation
      bullets — **Covers**, **Not here**, **Assumes**.  They are what lets a
      reader (or a model routing on minimum context) spend one sentence rather
      than one section discovering the page is the wrong one, and they are only
      worth reading if every page has them.  The two README.md files are maps
      and dependencies.md is generated, so none of them carries the bullets.
  E13 A ```clojure or ```edn block that is not a whole s-expression.  A snippet
      missing its last paren looks like a snippet, so the reader who pastes it
      reads the error as theirs.  A real scan rather than a bracket count —
      comments, strings and `\\(` char literals all carry brackets that close
      nothing.  Reads `extra_md_files` too: a broken example in the changelog
      misleads exactly as one under docs/ does.
  E14 A `.clj` under src/, test/ or bench/ that does not open with the two
      licence-header lines, in order: `SPDX-License-Identifier: SSPL-1.0` then
      the copyright.  The identifier is FIXED, not merely required — the engine
      is SSPL-1.0 and the adapter siblings are Apache-2.0, so a file carrying the
      sibling's identifier is a licensing defect a presence check waves through.
  E15 A **Breaking** changelog entry in the unreleased section with no `*Breaks:*`
      line; and, in every section, a `*Breaks:*` token split across two lines.  `scripts/check-breaking-siblings.sh` greps the siblings for that
      line's tokens, so an entry without one is swept and reports nothing —
      indistinguishable from a sibling that is fine.  The unreleased section only:
      the convention is newer than the released sections, and rewriting those to
      satisfy it is archaeology.
  E16 A raw `IndexStore` read (`p/sentexes-with-functor`, `p/sentexes-with-args`,
      `p/count-at`, …) anywhere under src/ but the implementers.  The index answers
      what is STORED, and a stored sentex is not a believed one — so every read
      carries a question, and read straight off the protocol nothing says which
      answer the caller wanted: a forgotten belief filter and a deliberate as-stored
      read look identical.  `vaelii.impl.reads` asks it in the name of the read, and
      the allowlist (`E16_OK_FILES`) is the one place an exception is written down.
      `RecordStore` is outside the check by design — a record IS the storage.  The
      `family-*` reads and the trie's `count-at` / `leaf-at` are narrower still:
      only `reads`, `kv` and `columnar` call them.  A `reads/…-global` entry point
      (one that passes `p/every-context`) is called only from a `(file, top-level
      def)` pair on `E16_GLOBAL_ALLOW`, an allowlist entry whose definition calls no
      such entry point fails, and a `reads` def passing the sentinel is named
      `…-global`.
  E17 A `tax/…-global` taxonomy read, or a flat-cache read (`has-prop?`, `inverse-of`,
      `disjoint?`, …) called with no context, from a `(file, top-level def)` pair not in
      `E17_ALLOW`; and an allowlist entry whose definition makes no such read.  A read
      sees what its context sees, and on a KB where no edge is context-restricted the
      global closure and the scoped one are the same object — so a caller that meant to
      scope and did not is right on every KB but the one it is wrong on.  The allowlist
      records THAT a caller has a reason; the reason itself lives in that definition's
      own docstring.
  E18 A `.clj` under src/ that docs/namespaces.md neither glosses in its file map nor
      names in its "Not glossed above" block — or a name in either list that is no
      longer a file, or a count in that section's first sentence that disagrees with
      the two lists.  The map's claim is arithmetic ("covers N of the M namespaces"),
      and nothing else reads it, so a namespace added without a line goes on being
      unmapped silently while the number beside it keeps asserting otherwise.
  E19 A `(requiring-resolve 'ns/var)` in vaelii.impl.wiring whose target is not one of
      the five the layering allows: the four genuine mutual recursions
      (`vaelii.core/assert`, `vaelii.impl.provers/solve-goal`,
      `vaelii.impl.inherit/second-route`, `vaelii.core/replay-dispatch`) and the teardown
      entry point (`vaelii.core/retract!`), which a below-core solver reaches because the
      teardown orchestration is core-private.  E8 forces every literal
      requiring-resolve into that one file; E19 caps what it holds.  A sixth target is a
      layering inversion — a below-core reader reached from core through a delay here
      rather than relocated below core so the call points down (docs/namespaces.md, "The
      layering").  Reuses E8's literal matcher, so a computed requiring-resolve is
      as invisible to it as to E8.
  E20 A top-level form under src/ that installs a function into another namespace's
      slot: a call to `alias/install…!` or `alias/set-…-fn!`, or a `reset!` /
      `alter-var-root` of `alias/var`.  That is an up-call with no requiring-resolve
      in it, so E8 and E19 cannot see it, and the lower namespace answers wrongly
      until the higher one loads.  Route it through vaelii.impl.wiring.  A call made
      inside a fn body (a listener a caller registers) is not top-level and passes.
  E22 A release's renames file (`resources/renames/<version>.edn`) that does not
      hold.  `unreleased.edn` must read as one map.  The changelog's newest
      section answers to its own file, `unreleased.edn` until the cut dates it
      and `<version>.edn` after: that file must carry a row for each qualified
      name or keyword on the `*Breaks:*` line of a Breaking entry there whose
      title renames, merges, drops or retires.  `unreleased.edn` must name a
      new spelling the shipped KB or the API goldens hold.  In every file, a
      renamed-away, merged or retired symbol is absent from the shipped KB, and
      no rename lands on a symbol any file renames away or retires.
  E23 A tracked file at the repository root that `ROOT_ENTRIES` does not list, or
      a tracked .md outside `MD_DIRS`.  A proposal list, a review aid or a
      handoff note committed beside the code ships in the public squash and
      states the tree as it stood when the note was written.  Adding a top-level
      entry is a row in `ROOT_ENTRIES`.  Reads `git ls-files`, so a tree that is
      not a git checkout skips it.
  E24 A read of the IN label (`jtms/in?`, `jtms/in-datums`, `jtms/defeat-class`, the
      `Tms` protocol's `-believed?`, `-believed` and `-defeat-class`, `reads/in-…`,
      `res/rule-believed?`) or of the withdrawal reading (`exc/withdrawn-fn`,
      `exc/own-withdrawn-fn`, `exc/unwithdrawn-own?`) from a definition that
      `E24_ALLOW` does not list under a reason, or an entry whose definition reads
      neither or reads them a number of times other than the entry states.  A
      `defeat` moves no label, and the withdrawal reading applies no except, so
      neither is belief.

  W1  Line-number citations into .clj files (`foo.clj:123`): cite the var name
      instead, line numbers always rot.
  W2  Backticked `alias/name` for an UNKNOWN alias whose name is defined
      nowhere under src/ or test/ — a likely renamed alias.
  W3  A bare backticked name ending in `!` or `?`, or of three or more kebab segments,
      that no symbol or keyword under src/, test/ or bench/ spells.  E2 reads only a
      name with a namespace part, so a bare one a rename left behind passes it.
  W6  Backticked KB symbols (`set/forwardRule`, `do/label` — namespaced KB
      performatives/markers, NOT Clojure vars) absent from the KB corpus.
  W7  The ambiguous half of E7 — see above.

Not flagged: MIME types (`application/json`), Maven coordinates / java
packages (dotted group ids not starting with `vaelii`).

vaelii is self-contained (no sibling checkouts), so every reference must
resolve within the repo — missing env vars and paths are hard errors, not
"unverifiable" warnings.

A finding in any class exits 1.  A W class is a heuristic that can flag correct
prose.  A false positive in any class goes in scripts/check-doc-drift-allowlist.txt
(one literal token per line, matched against the flagged token; # comments allowed).
An allowlist entry that matches nothing exits 1 too, and so does one that matches only
in CLAUDE.md or .claude/, which a clone lacks.
"""
import itertools
import os
import re
import subprocess
import sys

# Every path this script builds is spelled with `/`, which Python accepts on Windows
# too.  Left to `os.path` there, a path joined from a namespace (`src\vaelii/impl`)
# and the same file found by `os.walk` (`src\vaelii\impl`) are two keys, and every
# lookup between them misses; spelled one way, the checks read the same everywhere.
def _slash(p):
    return p.replace(os.sep, "/")


def pjoin(*parts):
    return _slash(os.path.join(*parts))


def prel(path, start):
    return _slash(os.path.relpath(path, start))


def pnorm(path):
    return _slash(os.path.normpath(path))


def pabs(path):
    return _slash(os.path.abspath(path))


def pwalk(top):
    for dirpath, dirs, names in os.walk(top):
        yield _slash(dirpath), dirs, names


ROOT = os.path.dirname(os.path.dirname(pabs(__file__)))
SRC = pjoin(ROOT, "src")
TEST_SRC = pjoin(ROOT, "test")
RESOURCES = pjoin(ROOT, "resources")
FENCE = re.compile(r"^\s*(```|~~~)")

# Conventional alias -> namespace map (harvested from the `:as` requires across
# src/ and test/). Aliases not listed fall back to a global any-namespace
# name-existence check (W2).
ALIASES = {
    "v": "vaelii.core", "core": "vaelii.core",
    "aspif": "vaelii.impl.asp.aspif", "atoms": "vaelii.impl.asp.atoms",
    "clasp": "vaelii.impl.asp.clasp", "clingo": "vaelii.impl.asp.clingo",
    "edge": "vaelii.impl.asp.edge", "label": "vaelii.impl.asp.label",
    "solver": "vaelii.impl.asp.solver",
    "budget": "vaelii.impl.budget",
    "cap": "vaelii.impl.capabilities", "capabilities": "vaelii.impl.capabilities",
    "chain": "vaelii.impl.chain",
    "checks": "vaelii.impl.checks", "core-context": "vaelii.host.core-context",
    "backend": "vaelii.impl.disk.backend", "disk": "vaelii.impl.disk.backend",
    "dur": "vaelii.impl.disk.durability", "f": "vaelii.impl.disk.files",
    "dkv": "vaelii.impl.disk.kv", "lock": "vaelii.impl.disk.lock",
    "drs": "vaelii.impl.disk.record-store",
    "infer": "vaelii.impl.infer",
    "integrate": "vaelii.impl.integrate", "jtms": "vaelii.impl.jtms",
    "kb": "vaelii.impl.kb", "kv": "vaelii.impl.kv",
    "levels": "vaelii.impl.levels", "lvl": "vaelii.impl.levels",
    "mem": "vaelii.impl.memory", "nm": "vaelii.impl.naming",
    "nat": "vaelii.impl.nat", "observe": "vaelii.impl.observe",
    "plan": "vaelii.impl.plan", "p": "vaelii.impl.protocols",
    "provers": "vaelii.impl.provers", "quasiquote": "vaelii.impl.quasiquote",
    "recovery": "vaelii.impl.recovery", "reindex": "vaelii.impl.reindex",
    "rete": "vaelii.impl.rete", "rewrite": "vaelii.impl.rewrite",
    "rw": "vaelii.impl.rewrite", "rules": "vaelii.impl.rules",
    "vr": "vaelii.impl.rules", "seed": "vaelii.host.seed",
    "sentex": "vaelii.impl.sentex", "sx": "vaelii.impl.sentex",
    "settle": "vaelii.impl.settle", "solve": "vaelii.impl.solve",
    "special": "vaelii.impl.special", "starter": "vaelii.host.starter",
    "strength": "vaelii.impl.strength", "tax": "vaelii.impl.taxonomy",
    "taxonomy": "vaelii.impl.taxonomy", "web": "vaelii.browser.web",
    "wff": "vaelii.impl.wff",
}

# `deftest` (clojure.test), `deftest-kb` (vaelii.test-util) and `defroutes`
# (reitit/ring) define vars too, and docs cite them by their test-ns / browser-ns
# alias; include so those refs resolve instead of warning.
#
# The optional alias prefix is what admits the QUALIFIED spellings, and it is
# `deftest-kb` that needs it: `tu/deftest-kb` is the repo's primary test form
# (`.claude/rules/testing.md`) and outnumbers bare `deftest` in the suite, so a
# pattern anchored at `(def` sees only the minority of the tests and every
# citation of the rest is indistinguishable from a missing definition.  `test-kb` precedes `test`
# in the alternation so the longer name wins without backtracking.
#
# A `^{…}` metadata map is read before `^\S+`, and a string inside it is read whole, so
# a `:doc` holding a brace (`#{functor}`) does not end the map early.
DEF_RE = (r"\((?:[a-z][\w.-]*/)?"
          r"def(?:n|n-|macro|multi|method|protocol|record|type|once|test-kb|test|routes)?"
          r'\s+(?:\^\{(?:[^{}"]|"(?:[^"\\]|\\.)*"|\{[^{}]*\})*\}\s+|\^\S+\s+)*')

# Namespaced KB SYMBOLS (performatives, work-state markers, aggregate operators,
# answer-set cardinality forms) — not Clojure vars. Checked for existence against
# the source + resources corpus (W6), never against the def index. `set/*Rule`,
# `do/label`, `agg/count`, `asp/atMost`, ...
KB_SYMBOL_PREFIXES = {"set", "do", "agg", "asp"}

# MIME types in API docs (`application/json`, `application/nippy`).
MIME_PREFIXES = {"application", "text", "multipart", "image", "audio", "video"}


def load_allowlist():
    allow = set()
    p = pjoin(ROOT, "scripts", "check-doc-drift-allowlist.txt")
    if os.path.exists(p):
        for line in open(p):
            line = line.strip()
            if line and not line.startswith("#"):
                allow.add(line)
    return allow


def md_files():
    p = pjoin(ROOT, "README.md")
    if os.path.exists(p):
        yield p
    for top in ("docs",):
        for dirpath, _, names in pwalk(pjoin(ROOT, top)):
            for n in sorted(names):
                if n.endswith(".md"):
                    yield pjoin(dirpath, n)


def extra_md_files():
    """The markdown outside README/docs that the repo's own rules still bind.

    Three checks read these and no others do: the link check (E4), archaeology
    (E7/W7) and the s-expression check (E13). The first two are rules about
    prose, and prose here rots exactly as it does under docs/ — a link into a
    directory that is not there is indistinguishable from a live one either way. E13 joins them
    on the same footing: whether an example parses is a fact about the example,
    not about which file carries it.

    CHANGELOG.md and CONTRIBUTING.md ship. CLAUDE.md and .claude/rules/ do not:
    they are stow-linked from a dotfiles repo and gitignored here, so a clone has
    neither and each is scanned only if it is present. That is also why they get
    three checks rather than all of them — the var, env and record checks verify
    claims about the engine, and these files describe the project around it.
    """
    for rel in ("CHANGELOG.md", "CONTRIBUTING.md", "CLAUDE.md"):
        p = pjoin(ROOT, rel)
        if os.path.exists(p):
            yield p
    rules = pjoin(ROOT, ".claude", "rules")
    if os.path.isdir(rules):
        for n in sorted(os.listdir(rules)):
            if n.endswith(".md"):
                yield pjoin(rules, n)


def clj_files():
    for dirpath, _, names in pwalk(SRC):
        for n in names:
            if n.endswith(".clj"):
                yield pjoin(dirpath, n)


# The opening line of a fence, with its info string. Separate from FENCE (which
# only asks "is this a fence line") because E13 needs the language and the line
# number, and the flat fenced/prose split above throws both away.
FENCE_OPEN = re.compile(r"^\s*(```|~~~)\s*([A-Za-z0-9_+-]*)")


def fenced_blocks(path):
    """Yield `(lang, start_line, body)` for each fenced block in `path`.

    The closing fence must use the SAME marker that opened it, so a ``` inside a
    ~~~ block is content rather than a terminator. The flat toggle used elsewhere
    in this file cannot tell those apart; it does not need to, and this does.
    """
    marker = lang = start = None
    buf = []
    for i, line in enumerate(open(path, errors="replace").read().splitlines(), 1):
        m = FENCE_OPEN.match(line)
        if marker is None:
            if m:
                marker, lang, start, buf = m.group(1), m.group(2).lower(), i, []
        elif m and m.group(1) == marker:
            yield lang, start, "\n".join(buf)
            marker = None
        else:
            buf.append(line)


def sexp_imbalance(src):
    """`None` if `src` is balanced, else a sentence saying how it is not.

    A real scan and not a bracket count: `;` comments, `"strings"` with their
    escapes, and `\\(` character literals all carry brackets that close nothing,
    and every one of them appears in these docs. Counting naively reports each as
    a broken example, which is how a check like this gets switched off.
    """
    close = {"(": ")", "[": "]", "{": "}"}
    stack, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c == "\\":                       # \( \; \" — one char literal
            i += 2
        elif c == ";":
            while i < n and src[i] != "\n":
                i += 1
        elif c == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
        else:
            if c in close:
                stack.append(close[c])
            elif c in ")]}":
                if not stack:
                    return f"a stray `{c}` closes nothing"
                want = stack.pop()
                if want != c:
                    return f"a `{c}` closes what a `{want}` should"
            i += 1
    if stack:
        return f"{len(stack)} unclosed — the block needs `{''.join(reversed(stack))}`"
    return None


def ns_to_path(ns):
    return pjoin(SRC, ns.replace(".", "/").replace("-", "_") + ".clj")


def parse_field_vector(text, start):
    """Symbols inside the [...] starting at text[start]; ;; comments dropped."""
    depth, i, buf = 0, start, []
    while i < len(text):
        c = text[i]
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                break
        buf.append(c)
        i += 1
    body = re.sub(r";[^\n]*", " ", "".join(buf))
    return re.findall(r"[A-Za-z_*+!?<>=-][\w*+!?<>=.'-]*", body)


def record_fields_in(text, name):
    m = re.search(r"\(def(?:record|protocol)\s+" + re.escape(name) + r"\b", text)
    if m is None:
        return None
    bracket = text.find("[", m.end())
    if bracket == -1:
        return []  # defprotocol: no field vector
    return parse_field_vector(text, bracket)


# Build the code-side indexes once.
src_text = {}
all_def_names = set()
for path in clj_files():
    text = open(path).read()
    src_text[path] = text
    for m in re.finditer(DEF_RE + r"([\w*+!?<>=.'-]+)", text):
        all_def_names.add(m.group(1))
    if "defprotocol" in text:  # protocol method signatures are definitions too
        for m in re.finditer(r"^\s+\(([a-z][\w*+!?<>=.'-]*)\s+\[", text, re.M):
            all_def_names.add(m.group(1))

# Test definitions count as "defined under the repo" for the W2 existence check:
# docs cite test vars by their test-ns alias. clj_files() only walks src/, so
# harvest the test tree's def names separately.
if os.path.isdir(TEST_SRC):
    for dirpath, _, names in pwalk(TEST_SRC):
        for n in names:
            if n.endswith(".clj"):
                try:
                    t = open(pjoin(dirpath, n)).read()
                except (UnicodeDecodeError, OSError):
                    continue
                for m in re.finditer(DEF_RE + r"([\w*+!?<>=.'-]+)", t):
                    all_def_names.add(m.group(1))

# W3's vocabulary: every symbol and keyword name the code under src/, test/ and bench/
# spells, docstrings and comments included, so a parameter or a local named in prose
# passes and a name that occurs nowhere does not.
W3_SYM = re.compile(r"(?<![\w:./*+!?<>='-])([a-z][\w*+!?<>='-]*)")
W3_KW = re.compile(r":([a-z][\w-]*[\w?!])")
W3_BARE = re.compile(r"`([a-z][a-z0-9]*(?:-[a-z0-9]+)*[!?]|[a-z][a-z0-9]*(?:-[a-z0-9]+){2,})`")
code_names = set()
for sub in ("src", "test", "bench"):
    for dirpath, _, names in pwalk(pjoin(ROOT, sub)):
        for n in names:
            if n.endswith(".clj"):
                t = open(pjoin(dirpath, n), errors="replace").read()
                code_names.update(m.group(1) for m in W3_SYM.finditer(t))
                code_names.update(m.group(1) for m in W3_KW.finditer(t))

# KB corpus for W6: every .clj/.txt/.edn under src + resources. Built lazily —
# only docs that mention KB symbols pay.
_kb_corpus = None


def kb_corpus():
    global _kb_corpus
    if _kb_corpus is None:
        chunks = list(src_text.values())
        for root in (RESOURCES,):
            for dirpath, _, names in pwalk(root):
                for n in names:
                    if n.endswith((".clj", ".txt", ".edn")):
                        try:
                            chunks.append(open(pjoin(dirpath, n)).read())
                        except (UnicodeDecodeError, OSError):
                            pass
        _kb_corpus = "\n".join(chunks)
    return _kb_corpus


allow = load_allowlist()
allow_used = {}  # allowlist token -> the files where it suppressed a finding
errors, warnings = [], []


def excused(token, doc):
    """Is `token` on the allowlist?  Records the file it suppressed a finding in."""
    if token not in allow:
        return False
    allow_used.setdefault(token, set()).add(prel(doc, ROOT))
    return True


def flag(kind, doc, token, msg):
    if excused(token, doc):
        return
    (errors if kind.startswith("E") else warnings).append(
        f"{kind} {prel(doc, ROOT)}: {msg}")


# nsish words that are directory/language names, not aliases.
NS_STOP = {"docs", "scripts", "src", "resources", "test", "target", "logs",
           "checkouts", "bench", "vaelii"}

VAR_REF = re.compile(r"`([A-Za-z][\w.-]*)/([\w*+!?<>=.'-]+)`")


def not_a_var_ref(nsish, name):
    """Is a backticked `nsish/name` a directory, a number, a placeholder, a pattern or a
    file name, which E2 never resolves?"""
    return bool(nsish in NS_STOP or name.isdigit() or "<" in name or ">" in name
                or ("*" in name and not re.fullmatch(r"\*[^*]+\*", name))
                or re.search(r"\.(md|sh|clj|cljs|cljc|edn|txt|py|svg|yml|yaml|json|csv|log|idx)$",
                             name))


def defines(text, name):
    """Does namespace source `text` define `name`, as a def form or a protocol method?"""
    return bool(re.search(DEF_RE + re.escape(name) + r"(?![\w*+!?<>=.'-])", text)
                or ("defprotocol" in text
                    and re.search(r"^\s+\(" + re.escape(name) + r"\s+\[", text, re.M)))

# Docs whose markdown TABLE ROWS may carry `file.clj:NNN` citations without a W1
# warning, because a test resolves each one (see the W1 loop below). Prose in the
# same file is still warned about — the exemption is the checked citations.
W1_CHECKED_BY_TEST = {"docs/operations.md"}

for doc in md_files():
    lines = open(doc).read().split("\n")

    # Split into fenced and unfenced lines.
    in_fence, fence_lines, prose_lines = False, [], []
    for line in lines:
        if FENCE.match(line):
            in_fence = not in_fence
            continue
        (fence_lines if in_fence else prose_lines).append(line)
    fenced, prose = "\n".join(fence_lines), "\n".join(prose_lines)
    whole = "\n".join(lines)

    # E1: defrecord/defprotocol snippets in fenced blocks.
    for m in re.finditer(r"\(def(record|protocol)\s+([A-Za-z][\w.-]*)", fenced):
        kind, name = m.groups()
        hits = [p for p, t in src_text.items()
                if re.search(r"\(def" + kind + r"\s+" + re.escape(name) + r"(?![\w.-])", t)]
        if not hits:
            flag("E1", doc, name, f"doc shows (def{kind} {name} ...) but no such "
                 f"def{kind} exists under src/")
            continue
        if kind == "record":
            doc_fields = parse_field_vector(fenced, fenced.find("[", m.end()))
            real_fields = record_fields_in(src_text[hits[0]], name)
            if doc_fields and real_fields and doc_fields != real_fields:
                flag("E1", doc, name,
                     f"(defrecord {name}) fields drifted: doc {doc_fields} "
                     f"vs code {real_fields} ({prel(hits[0], ROOT)})")

    # E2: backticked var refs.
    for m in VAR_REF.finditer(whole):
        nsish, name = m.groups()
        token = f"{nsish}/{name}"
        if not_a_var_ref(nsish, name):
            continue
        if "." in nsish and nsish.startswith("vaelii"):
            ns = nsish
        elif nsish in ALIASES:
            ns = ALIASES[nsish]
        else:
            ns = None
        if ns:
            path = ns_to_path(ns)
            if os.path.exists(path):
                if not defines(src_text.get(path, ""), name):
                    flag("E2", doc, token,
                         f"`{token}` not defined in {prel(path, ROOT)}")
            # ns file absent: skip (nothing to verify against).
        else:
            if nsish in MIME_PREFIXES:
                continue
            if "." in nsish and not nsish.startswith("vaelii"):
                continue  # Maven coordinate / java package, not an alias
            if nsish in KB_SYMBOL_PREFIXES:
                if token not in kb_corpus():
                    flag("W6", doc, token,
                         f"KB symbol `{token}` not found anywhere in src/ or "
                         f"resources/")
                continue
            # Unknown alias: any-namespace existence check.
            if re.fullmatch(r"[a-z][\w.-]*", nsish) and name not in all_def_names \
               and not name.startswith("*"):
                flag("W2", doc, token,
                     f"`{token}` — `{name}` not found as a definition anywhere "
                     f"under src/ or test/ (unknown alias `{nsish}`; rename?)")

    # W3: a bare backticked name no code spells.
    for m in W3_BARE.finditer(whole):
        n = m.group(1)
        if n not in code_names and not n.endswith("-test"):
            flag("W3", doc, n,
                 f"`{n}` — a bare name that no symbol or keyword under src/, test/ or "
                 f"bench/ spells (renamed or removed?)")

    # E3: env vars.
    for var in set(re.findall(r"\bVAELII_[A-Z0-9_]+\b", whole)):
        if excused(var, doc):
            continue
        kw = ":" + var.lower().replace("_", "-")
        found = any(var in t or kw in t for t in src_text.values())
        if not found:
            # test/ carries the VAELII_TEST_* knobs; scan it too.
            roots = [pjoin(ROOT, "project.clj"), pjoin(ROOT, "project-env.clj"),
                     pjoin(ROOT, "scripts"), RESOURCES, TEST_SRC]
            for p in roots:
                if os.path.isfile(p):
                    t = open(p).read()
                    if var in t or kw in t:
                        found = True
                        break
                    continue
                if os.path.isdir(p):
                    for dp, _, ns in pwalk(p):
                        for n in ns:
                            try:
                                t = open(pjoin(dp, n)).read()
                                if var in t or kw in t:
                                    found = True
                                    break
                            except (UnicodeDecodeError, IsADirectoryError, OSError):
                                pass
                        if found:
                            break
                if found:
                    break
        if not found:
            flag("E3", doc, var,
                 f"env var {var} appears in docs but nowhere in code")

    # E4: backticked repo paths.
    for m in re.finditer(r"`((?:docs|scripts|src|resources)/[\w./-]+)`", prose):
        rel = m.group(1)
        if any(ch in rel for ch in "*<>{") or rel.endswith("/") \
           or "..." in rel or re.search(r"/[A-Z]($|/)", rel):
            continue
        if not os.path.exists(pjoin(ROOT, rel)):
            flag("E4", doc, rel, f"path `{rel}` does not exist")

    # W1: line-number citations into clj files.
    #
    # The configuration table is the one place a line number is wanted, and the
    # reason is that something checks it: config_surface_test reads every
    # `file:line` cell out of that table and fails when the cited line does not
    # name the switch. W1's argument is that line numbers rot silently, and a
    # citation a test resolves does not — so the exemption is the rows of that
    # table, not the file around them.
    exempt_rows = prel(doc, ROOT) in W1_CHECKED_BY_TEST
    for pline in prose_lines:
        if exempt_rows and pline.lstrip().startswith("|"):
            continue
        for m in re.finditer(r"[\w/-]+\.clj:\d+", pline):
            flag("W1", doc, m.group(0),
                 f"line-number citation `{m.group(0)}` — cite the var name instead")


# ── E2 over the sources: a backticked var ref in a .clj comment or docstring ──
# The alias resolves through the file's own `:as` and through ALIASES, and the ref
# passes when either namespace defines the name: `v` is `vaelii.browser.access` in
# the browser, whose wrappers a macro defines (`defreads`), so only `vaelii.core`'s
# def is visible to DEF_RE.  A KB symbol, a MIME type and a non-vaelii dotted name
# are not refs; a namespace with no file under src/, test/ or bench/ is not checked.
REQUIRE_AS = re.compile(r"\[(vaelii[\w.-]*)\s+:as\s+([\w.-]+)")
DEF_NAME = re.compile(DEF_RE + r"([\w*+!?<>=.'-]+)")
METHOD_NAME = re.compile(r"^\s+\(([\w*+!?<>=.'-]+)\s+\[", re.M)
_ns_defs = {}


def ns_defs(ns):
    """The names the .clj for `ns` under src/, test/ or bench/ defines, as `defines` reads
    them, or None when no such file exists."""
    if ns not in _ns_defs:
        rel = ns.replace(".", "/").replace("-", "_") + ".clj"
        path = next((p for p in (pjoin(top, rel) for top in (SRC, TEST_SRC, pjoin(ROOT, "bench")))
                     if os.path.isfile(p)), None)
        names = None
        if path:
            text = open(path, errors="replace").read()
            names = {m.group(1) for m in DEF_NAME.finditer(text)}
            if "defprotocol" in text:
                names.update(METHOD_NAME.findall(text))
        _ns_defs[ns] = names
    return _ns_defs[ns]


for top in (SRC, TEST_SRC, pjoin(ROOT, "bench")):
    for dirpath, _, names in pwalk(top):
        for n in sorted(names):
            if not n.endswith(".clj"):
                continue
            path = pjoin(dirpath, n)
            text = open(path, errors="replace").read()
            local = {a: ns for ns, a in REQUIRE_AS.findall(text)}
            for i, line in enumerate(text.split("\n"), 1):
                for m in VAR_REF.finditer(line):
                    nsish, name = m.groups()
                    if not_a_var_ref(nsish, name) or nsish in KB_SYMBOL_PREFIXES \
                       or nsish in MIME_PREFIXES:
                        continue
                    if "." in nsish:
                        if not nsish.startswith("vaelii"):
                            continue
                        owners = [nsish]
                    else:
                        owners = list(dict.fromkeys(o for o in (local.get(nsish), ALIASES.get(nsish)) if o))
                    known = [d for d in map(ns_defs, owners) if d is not None]
                    if known and not any(name in d for d in known):
                        token = f"{nsish}/{name}"
                        flag("E2", path, token,
                             f"{prel(path, ROOT)}:{i} `{token}` is not defined in "
                             f"{' or '.join(owners)}; name the var the code has now")

# ── E23: what the repository root and the markdown directories hold ─────────
# A top-level entry is a decision, so it is a row here.  Read from the index rather
# than the disk, so an untracked scratch file beside a checkout fails nobody's lint.
ROOT_ENTRIES = {
    ".clj-kondo", ".dockerignore", ".github", ".gitignore", ".leinrc", "CHANGELOG.md",
    "CONTRIBUTING.md", "CONTRIBUTORS.md", "DCO", "Dockerfile", "LICENSE", "README.md",
    "bench", "docker-compose.yml", "docs", "legal", "licenses",
    "project-env.clj", "project.clj", "resources", "scripts", "src", "test"}
MD_DIRS = ("docs/", ".github/", "legal/", "licenses/", "resources/")


def tracked_paths():
    """Every path `git ls-files` lists, or None where the tree is not a git checkout."""
    if not os.path.exists(pjoin(ROOT, ".git")):
        return None
    try:
        out = subprocess.run(["git", "-C", ROOT, "ls-files", "-z"],
                             capture_output=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return [p for p in out.decode("utf-8", "replace").split("\0") if p]


tracked = tracked_paths() or []
for entry in sorted({p.split("/")[0] for p in tracked} - ROOT_ENTRIES):
    flag("E23", pjoin(ROOT, entry), entry,
         f"`{entry}` is a top-level entry ROOT_ENTRIES does not list; move what it "
         f"states to its subsystem page or a commit message, or add a row")
for p in tracked:
    if p.endswith(".md") and "/" in p and not p.startswith(MD_DIRS):
        flag("E23", pjoin(ROOT, p), p,
             f"`{p}` is markdown outside {', '.join(MD_DIRS)}; move what it states to "
             f"its subsystem page")


# ── E5: no reference from inside the repo to an agent instruction file ──────
# They are gitignored here (stow-linked from a dotfiles repo), so a pointer at
# one is a dead end for anyone who clones this repo.  This file names them to
# check for them, so it excludes itself.
AGENT_FILE = re.compile(r"CLAUDE(\.local)?\.md|\.claude/")
SELF = pabs(__file__)


def repo_text_files():
    yield from md_files()
    for sub in ("src", "test", "bench"):
        for dirpath, _, names in pwalk(pjoin(ROOT, sub)):
            for n in sorted(names):
                if n.endswith(".clj"):
                    yield pjoin(dirpath, n)
    scripts = pjoin(ROOT, "scripts")
    for dirpath, _, names in pwalk(scripts):
        for n in sorted(names):
            if n.endswith((".sh", ".py", ".clj")):
                yield pjoin(dirpath, n)
    yield pjoin(ROOT, "project.clj")
    yield pjoin(ROOT, "project-env.clj")


for path in repo_text_files():
    if pabs(path) == SELF or not os.path.exists(path):
        continue
    for i, line in enumerate(open(path, errors="replace"), 1):
        m = AGENT_FILE.search(line)
        if m:
            rel = prel(path, ROOT)
            flag("E5", path, m.group(0),
                 f"{rel}:{i} references `{m.group(0)}` — an agent instruction "
                 f"file, gitignored here; state the fact in docs/ instead")

# ── E6: every doc under docs/ is linked from another doc ───────────────────
# docs/README.md is the map, so it needs no inbound link; dependencies.md is
# generated.
UNLINKED_OK = {"docs/README.md", "docs/dependencies.md"}
MD_LINK = re.compile(r"\[[^\]]*\]\(([^)#]+)")

linked = set()
for doc in md_files():
    for m in MD_LINK.finditer(open(doc).read()):
        target = m.group(1).strip()
        if target.startswith(("http:", "https:", "mailto:")):
            continue
        resolved = pnorm(pjoin(os.path.dirname(doc), target))
        linked.add(prel(resolved, ROOT))

for doc in md_files():
    rel = prel(doc, ROOT)
    if rel == "README.md" or rel in UNLINKED_OK or rel in linked:
        continue
    flag("E6", doc, rel, f"`{rel}` is linked from no other doc — add it to the "
                         f"map so a reader can find it")

# ── E4 (extended): the link check over the markdown beside docs/ ────────────
# The same two rots as inside docs/ — a backticked repo path that no longer
# exists, and a relative markdown link that resolves to nothing — read over the
# files in extra_md_files(). A pointer into a directory that was removed reads
# exactly like a live one, and the reader who finds out is the one who followed
# it.
#
# Fenced blocks are skipped: an example link is not a claim about the tree.
for doc in extra_md_files():
    rel_doc = prel(doc, ROOT)
    in_fence = False
    for i, line in enumerate(open(doc, errors="replace"), 1):
        if FENCE.match(line):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        for m in MD_LINK.finditer(line):
            target = m.group(1).strip().split("?")[0]
            if not target or target.startswith(("http:", "https:", "mailto:")):
                continue
            resolved = pjoin(os.path.dirname(doc), target)
            if not os.path.exists(resolved):
                flag("E4", doc, target,
                     f"{rel_doc}:{i} link `{target}` resolves to nothing")
        for m in re.finditer(r"`((?:docs|scripts|src|resources)/[\w./-]+)`", line):
            p = m.group(1)
            if any(ch in p for ch in "*<>{") or p.endswith("/") \
               or "..." in p or re.search(r"/[A-Z]($|/)", p):
                continue
            if not os.path.exists(pjoin(ROOT, p)):
                flag("E4", doc, p, f"{rel_doc}:{i} path `{p}` does not exist")

# ── E7/W7: no archaeology — the present is the only tense ──────────────────
# Split by how ambiguous the phrasing is.  ARCHAEOLOGY is unambiguous: nothing
# but the project's own past reads that way, so it fails the build.  AMBIGUOUS
# is the "X used to Y" family, which collides with "used to" meaning *employed
# to* — a warning here, and the write-time hook is where it pays for itself.
# This file names the phrases to look for them, so it excludes itself.
# The banned repo name is assembled from halves: the checker must not itself
# contain the name it bans, or it would be the tree's one occurrence.
_BANNED_REPO = "vaelii-" + "shell"
ARCHAEOLOGY = re.compile(
    r"\b(there|it|which|that|this) used to\b"
    r"|\bwe used to\b"
    r"|\b(was|were) previously\b"
    r"|\bpreviously (wrong|broken|answerable|detected|named|called|stored|"
    r"written|done|built|required|the case)\b"
    r"|\bthe old (way|approach|code|version|behaviou?r|implementation|scheme"
    r"|form|rule|check|path|semantics)\b"
    r"|\bbefore (the|this|that) fix\b|\bprior to the fix\b"
    r"|\bthe point of the change\b"
    r"|\b(formerly|renamed from|was renamed|used to be called)\b"
    r"|\bhistorically\b|\bat one point\b"
    r"|\ban earlier (version|form|implementation|shape)\b"
    r"|\bthe earlier (code|version|form|rule|check|behaviou?r)\b"
    r"|\bsince (renamed|removed|deleted|dropped)\b"
    r"|\bno longer (a|an|the) (parameter|argument|var|function|namespace|field|key"
    r"|option)\b"
    r"|\b" + _BANNED_REPO + r"\b",
    re.I)
# Review talk: a reviewer named as the source of a constraint, a pointer into review
# notes outside the tree, a pull request as the place a fact lives, and chat.  The text
# states the constraint instead.  Case-sensitive, so a capitalized word is a name; the
# banned name is assembled from halves for the reason `_BANNED_REPO` is.
REVIEW_TALK = re.compile(
    r"\b(?:" + "Ir" + "is" + r")\b"
    r"|\bdesign call\b"
    r"|\b[A-Z][a-z]+'s (?:request|specification|matrix|packet|example"
    r"|list|acceptance test)\b"
    r"|\bas [A-Z][a-z]+ (?:ruled|agreed|requested|asked|put it|specified)\b"
    r"|\bat [A-Z][a-z]+'s request\b"
    r"|\([A-Z][a-z]+, \d{4}-\d\d-\d\d\b"
    r"|\bdesign\.md\b|\[\d\d\] item \d"
    r"|\b(?:[Uu]n-?)?(?:punted|PUNTED)\b"
    r"|\b(?i:in the PR|the PR that|this PR|vocabulary-only PR)\b"
    r"|\bdo NOT delete\b"
    r"|\b(?:kinda|sorta|lol|tbh|fwiw|imho|skolems suck)\b")
# An issue or pull-request number told as an event.  Every phrasing holds a `#`, so the
# loop below runs this only on a line that does: in ARCHAEOLOGY's alternation the common
# verbs it opens with ("added", "before") made every line's search four times slower.
ISSUE_EVENT = re.compile(
    r"(?i:#\d+ (?:then )?(?:closed|fixed|found|missed|landed|introduced|broke)\b"
    r"|\b(?:added|merged|landed|introduced|fixed|closed) (?:in |\()(?:vaelii/)?(?:vaelii)?#\d+"
    r"|\b(?:before|after|since|until) (?:vaelii/)?(?:vaelii)?#\d+\b)"
    r"|\bPR #\d+\b")
# `ruled` and `ruling` point at who decided, except in the logical sense ("ruled
# out", "ruling two parts out", a phrase wrapped onto the next line).  The reasoning
# behind a decision is stated as a defense in docs/defenses.md, without the word.
# koinii's arbiter issues rulings as its API (`adj/rule`, `who-ruled`), so its files,
# an arbiter row and the changelog's koinii entries are exempt.  Only the files that
# ship are read: the working rules `extra_md_files` adds describe the review itself.
RULING = re.compile(r"(?i)\b(?:ruled|rulings?)\b(?!(?:\s+\w+)?\s+out\b)(?![-?])")
RULING_SHIPPED = {pabs(p) for p in repo_text_files()} | {pabs(os.path.join(ROOT, f))
                                                        for f in ("CHANGELOG.md", "CONTRIBUTING.md")}
# "<lowercase word> used to <verb>", excluding the auxiliary ("be used to") and
# the appositive (", used to …") — both of which are the *employed to* sense.
AMBIGUOUS = re.compile(r"(?<!be )(?<!,)\b[a-z0-9`)\]*]+ used to [a-z]")
# Two files STATE this rule, so they quote its phrasings in order to ban them —
# the same reason this checker excludes itself. Exempting the file is the only
# defensible option available: the allowlist matches a TOKEN, so excusing
# "there used to" there would disarm the check in every other file too.
E7_STATES_THE_RULE = {"CONTRIBUTING.md", ".claude/rules/conventions.md"}

for path in itertools.chain(repo_text_files(), extra_md_files()):
    if pabs(path) == SELF or not os.path.exists(path):
        continue
    rel = prel(path, ROOT)
    if rel.startswith("docs/design/complete/") or rel.startswith("resources/") \
       or rel in E7_STATES_THE_RULE:
        continue          # dated reviews quote as-of; resources/ is third-party
    # W7 is prose-only: in a docstring "used to" is usually the *employed to*
    # sense ("the content used to diff against what is stored"), which would
    # make it permanent noise.  E7 still reads every file, and the write-time
    # hook covers the ambiguous half of a comment as it is typed.
    soft_ok = rel.endswith(".md")
    ruling_ok = (pabs(path) not in RULING_SHIPPED or rel == "CHANGELOG.md"
                 or "koinii" in rel)
    lines = open(path, errors="replace").read().split("\n")
    for i, line in enumerate(lines, 1):
        m = (ARCHAEOLOGY.search(line) or REVIEW_TALK.search(line)
             or ("#" in line and ISSUE_EVENT.search(line)))
        if not m and not ruling_ok and "arbiter" not in line:
            # the next line's first word joins, so a wrapped "ruled / out" reads whole
            nxt = lines[i].lstrip(" \t;#*\"/") if i < len(lines) else ""
            r = RULING.search(line.rstrip() + " " + nxt[:24])
            m = r if r and r.start() < len(line.rstrip()) else None
        kind = "E7"
        if not m and soft_ok:
            m, kind = AMBIGUOUS.search(line), "W7"
        if m:
            flag(kind, path, m.group(0).strip(),
                 f"{rel}:{i} `{m.group(0).strip()}` — archaeology; say what "
                 f"the code does now, not what it did")

# ── E9: no futurology — the other direction of the same rule ────────────────
# E7 bans narrating the project's past; this bans announcing its future. A doc
# that names work as forthcoming is making a commitment on behalf of whoever
# reads it next, and what gets built is not knowable in advance.
#
# The distinction to keep: an ABSENCE is a fact and belongs in the docs — "there is no
# beta network", "## What is not built", "nothing reads the `:out` slot". A
# PROMISE about that absence does not. So the patterns below match the promise
# ("on the roadmap", "left for a future pass", "is the next step"), never the
# bare statement that something does not exist.
#
# Deliberately narrow, for the reason E7 is: "a future handle", "a future
# channel" and "a future change to this test" are all ordinary present-tense
# prose, and a check that flags them is a check people learn to route around.
#
# Narrow in SCOPE as well, and this is the one place the two rules part company:
# E7 reads extra_md_files() and E9 does not. A changelog exists to say what a
# released version does, and it says it in the tense these patterns match, so
# every entry would read as a commitment; CONTRIBUTING.md carries a licensing
# statement about later versions that is a promise deliberately made. Both are
# writing about the project rather than about the engine, and E9 is a rule about
# what the ENGINE docs may claim.
FUTUROLOGY = re.compile(
    r"^#{2,}\s*TODO\b"
    r"|\bon the roadmap\b|\bthe roadmap (files|names|calls|has)\b|\broadmap\.md\b"
    r"|\bis the next step\b|\bthe natural next (step|variant)\b"
    r"|\bleft for a (future|someday|later)\b"
    r"|\ba future (pass|release|version|variant|revision)\b"
    r"|\bwe (plan|intend) to\b|\bis planned for\b"
    r"|\bcoming soon\b|\bfor now, until\b"
    r"|\bthe remaining (step|work|win)\b"
    r"|\bis a follow-on\b|\bseparate follow-ons?\b"
    r"|\bwould replace it (later|eventually)\b"
    r"|@todo\b",
    re.I | re.M)


def shipped_kb_files():
    """The shipped ontology's text files, `resources/kb/**/*.txt`: authored here and
    shipped in the jar, so their comments are held to the same rule as the docs."""
    for dirpath, _, names in pwalk(pjoin(ROOT, "resources", "kb")):
        for n in sorted(names):
            if n.endswith(".txt"):
                yield pjoin(dirpath, n)


for path in itertools.chain(repo_text_files(), shipped_kb_files()):
    if pabs(path) == SELF or not os.path.exists(path):
        continue
    rel = prel(path, ROOT)
    # docs/design/ briefs unbuilt work by definition — that whole tree is the
    # place plans are allowed to live, and it does not ship. resources/ outside kb/ is
    # third-party. CONTRIBUTING.md states this rule, so it quotes the
    # phrasings in order to ban them.
    if (rel.startswith("docs/design/")
            or (rel.startswith("resources/") and not rel.startswith("resources/kb/"))
            or rel == "CONTRIBUTING.md"):
        continue
    for i, line in enumerate(open(path, errors="replace"), 1):
        m = FUTUROLOGY.search(line)
        if m:
            flag("E9", path, m.group(0).strip(),
                 f"{rel}:{i} `{m.group(0).strip()}` — futurology; say what the "
                 f"engine does now. An absence is a fact and may be stated; a "
                 f"plan to remove it may not")

# ── E8: a layering cut belongs in the wiring inventory, not at its call site ─
# `(requiring-resolve 'ns/var)` on a *literal* symbol is an edge the require graph
# could express but does not — a layering cut.  Left at its call site it is
# invisible: nothing counts them and nothing stops the next one.  So they live in
# vaelii.impl.wiring, one file, each owing the reason it cannot be an ordinary
# require (see that namespace's docstring).  Two shapes are not cuts:
#
#   - a *computed* symbol — `(requiring-resolve sym)` read off a keyword->var
#     registry (core's reasoners / calculi / solvers, imperative's `do/` handlers,
#     foreign's plugins).  Deferral is the feature: the table is
#     the public way to ask for a subsystem, and naming one must not load eight.
#   - an optional dependency whose entire point is not being loaded — the clingo
#     bridge (JNA, libclingo), the
#     embedded-SQLite and Postgres record stores (the Apache-2.0 `com.vaelii/sqlite`
#     and `com.vaelii/postgres` siblings the SSPL engine does not depend on), the
#     sampling profiler, and tools.namespace's dependency graph for the hot-reload dev
#     server (`vaelii.browser.reload`, which resolves it through a computed symbol) —
#     the last two shipping in the `:repl`/`:dev` profiles and therefore absent from a
#     served process by design.  A
#     require of one of those is not a layering cut this repo could straighten out:
#     it is a namespace that is not on the classpath, so the require would fail the
#     load rather than defer it.
#     Listed here by target, so adding one is a deliberate edit rather than a habit.
#
# What this does NOT see, stated so nobody over-trusts it: only the literal form
# is matched, so binding the symbol first — `(let [s 'a.b/c] (requiring-resolve s))`
# — is a cut this rule takes for a registry, and it passes.  Closing that would mean
# banning the computed form outright, which is the form the four legitimate
# registries above are built from.  So the rule catches the cut somebody writes
# without thinking, not the one somebody hides; the inventory is a convention the
# check defends, not a sandbox it enforces.
E8_OK_FILES = {"src/vaelii/impl/wiring.clj"}
E8_OK_TARGETS = {"vaelii.sqlite.record-store/sqlite-record-store",
                 "vaelii.postgres.record-store/pg-record-store",
                 "vaelii.impl.asp.clingo/solve",
                 "vaelii.impl.asp.clingo/classify-both",
                 "vaelii.impl.asp.clingo/available?",
                 "clj-async-profiler.core/serve-ui"}
E8_LITERAL = re.compile(r"\(requiring-resolve\s+'([^\s()]+)")

for path in clj_files():
    rel = prel(path, ROOT)
    if rel in E8_OK_FILES:
        continue
    for i, line in enumerate(open(path, errors="replace"), 1):
        m = E8_LITERAL.search(line)
        if not m or m.group(1) in E8_OK_TARGETS:
            continue
        flag("E8", path, m.group(1),
             f"{rel}:{i} `requiring-resolve '{m.group(1)}` — a layering cut at its "
             f"call site; give it a real fix, or move it to vaelii.impl.wiring "
             f"with the reason it cannot be a require")

# ── E19: wiring.clj holds only the layering's up-calls ──────────────────────
# E8 forces every literal `(requiring-resolve 'ns/var)` into vaelii.impl.wiring,
# but nothing caps what that one file holds.  A layering inversion surfaces there
# as one more upward requiring-resolve: a below-core reader reached from core
# through a delay here, rather than relocated below core so the call points down
# (docs/namespaces.md, "The layering").  So fix the inventory at the three the
# layering allows — the four genuine mutual recursions and the teardown entry point a
# below-core solver reaches while the teardown orchestration stays core-private; a
# sixth target is an inversion to relocate, not to add here.  Reuses E8_LITERAL, so a
# computed `(requiring-resolve sym)` is invisible to it exactly as it is to E8.
E19_WIRING = pjoin(ROOT, "src/vaelii/impl/wiring.clj")
E19_OK_TARGETS = {"vaelii.core/assert",
                  "vaelii.impl.provers/solve-goal",
                  "vaelii.impl.inherit/second-route",
                  "vaelii.core/replay-dispatch",
                  "vaelii.core/retract!"}
if os.path.exists(E19_WIRING):
    for i, line in enumerate(open(E19_WIRING, errors="replace"), 1):
        m = E8_LITERAL.search(line)
        if m and m.group(1) not in E19_OK_TARGETS:
            flag("E19", E19_WIRING, m.group(1),
                 f"src/vaelii/impl/wiring.clj:{i} `requiring-resolve "
                 f"'{m.group(1)}` — a target beyond the five wiring holds "
                 f"({', '.join(sorted(E19_OK_TARGETS))}); relocate the callee below "
                 f"vaelii.core so the call points down, rather than adding an inversion "
                 f"here")

# ── E20: no load-time install into a lower namespace's slot ─────────────────
# A higher namespace that fills a lower one's atom or dynamic var at load reaches up
# without a requiring-resolve, so E8 and E19 never see the edge, and the lower
# namespace reads the empty slot (and answers as if nothing were there) whenever the
# higher one has not loaded yet.  wiring.clj's delay loads the callee on first use
# instead.  Only a top-level form is matched — column 0, or the init of a top-level
# def — so a listener a caller registers from inside a fn body (`feed/install-dispatch!`
# from `vaelii.core/watch`) passes.  `caches/register-*` is a registry rather than a
# slot: each registrant owns the state it registers, and an unloaded registrant
# has no state to read.
E20_INSTALL = re.compile(
    r"^\((?:def\w*\s+(?:\^\S+\s+)*[\w*?!<>=+-]+\s+(?:\"(?:\\.|[^\"\\])*\"\s+)?\()?"
    r"(?:([\w.-]+)/(install[\w-]*!|set-[\w-]*-fn!)"
    r"|(reset!|alter-var-root)\s+(?:#')?([\w.-]+)/([\w*?!<>=+-]+))")
for path in clj_files():
    rel = prel(path, ROOT)
    for i, line in enumerate(open(path, errors="replace"), 1):
        m = E20_INSTALL.match(line)
        if not m:
            continue
        target = f"{m.group(1)}/{m.group(2)}" if m.group(1) else f"{m.group(4)}/{m.group(5)}"
        flag("E20", path, target,
             f"{rel}:{i} `{target}` at load — an install into another namespace's slot, "
             f"which E8 and E19 cannot see; reach the callee through vaelii.impl.wiring")

# ── E10: a declare owes a reason, and a dead one owes nothing ───────────────
# `declare` is how a file admits its definitions do not fall in dependency
# order.  Two things go wrong with one, and both are mechanical:
#
#   - it carries no reason.  A genuine cycle (`cmp-term` descends to `cmp-seq`,
#     which compares with `cmp-term`) and a mere ordering accident read exactly
#     alike at the declare, and only one of them is allowed to stay — so the
#     comment above it is what says which, and without it the next reader has to
#     re-derive the call graph to find out.
#   - it is dead.  A name whose every use is below its own definition needs no
#     forward reference at all; `defn` interns the var before compiling the body,
#     so even self-recursion does not need one.  A dead declare makes a claim
#     about the file that is not true.
#
# Reordering is the preferred fix and this rule does not know when one is
# possible — it asks for the reason, and the reason is where "an ordering cannot
# fix this" gets written down.
DECLARE = re.compile(r"^\s*\(declare\s+(.+?)\)\s*$")
DEFINES = r"^\s*\((?:defn-?|def|defmacro|defmulti|deftype|defrecord|defprotocol)\s+(?:\^\S+\s+)*{}[\s)]"


def blank_strings(text):
    """Strings and comments emptied, newlines kept, so line numbers still hold."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c == "\\" and i + 1 < n:          # char literal: \" \( \;
            out.append("  ")
            i += 2
        elif c == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            out.append("\n" * text[i:j].count("\n"))
            i = j
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


for path in clj_files():
    rel = prel(path, ROOT)
    raw = open(path, errors="replace").read().splitlines()
    code = blank_strings("\n".join(raw)).splitlines()
    for i, line in enumerate(code):
        m = DECLARE.match(line)
        if not m:
            continue
        j = i - 1
        while j >= 0 and not raw[j].strip():
            j -= 1
        if not (j >= 0 and raw[j].lstrip().startswith(";;")):
            flag("E10", path, f"{rel}:declare",
                 f"{rel}:{i + 1} `{line.strip()}` — a declare with no reason above "
                 f"it; say which cycle forces it, or reorder and drop it")
        for name in m.group(1).split():
            pat = re.compile(DEFINES.format(re.escape(name)))
            defined = next((k for k, l in enumerate(code) if pat.match(l)), None)
            if defined is None:
                continue
            word = re.compile(rf"(?<![\w.*+!?<>=/-]){re.escape(name)}(?![\w.*+!?<>=/-])")
            if not any(word.search(l) for k, l in enumerate(code)
                       if k != i and k != defined and k < defined):
                flag("E10", path, f"{rel}:{name}",
                     f"{rel}:{i + 1} `{name}` is declared but never used above its "
                     f"definition (line {defined + 1}) — the declare does nothing; "
                     f"`defn` interns the var before it compiles the body")

# ── E11: borrowed vocabulary — somebody else's word for a thing we name ─────
# The engine calls it a CONTEXT, and a non-atomic term is a NAT — reified or
# structural. Cyc's words for those same things are not vaelii's, and prose
# that uses them gives the impression that they were: wrong for a reader who then looks
# them up, and for a coinage that appears in no general KR literature, a claim
# about where this engine came from that nobody made.
#
# Citing the other system stays legitimate, and this check leaves it alone:
# `genlMt`, `BaseKB` and `UniversalVocabularyMt` are IDENTIFIERS in OpenCyc,
# not words for anything here, so they are not borrowed vocabulary — they are
# quotations. Where a doc genuinely needs the borrowed word to explain the
# borrowing ("microtheories are contexts", to a reader arriving from Cyc), the
# allowlist takes the token, the same escape hatch every other check here has.
#
# Assembled from halves for the reason _BANNED_REPO is: a checker that spelt
# the words it bans would be the tree's only occurrence of them.
BORROWED = {
    "micro" + "theory": "context",
    "micro" + "theories": "contexts",
    "na" + "rt": "reified NAT",
    "na" + "ut": "structural NAT",
}
BORROWED_RE = re.compile(r"\b(" + "|".join(BORROWED) + r")\b", re.I)
# These two STATE this rule, so they spell the words in order to ban them —
# the same bind E7 is in, and the same fix. Exempting the files is the only
# defensible option: the allowlist matches a TOKEN, so excusing the borrowed word
# in them would disarm the check in every other file too.
E11_STATES_THE_RULE = {"CONTRIBUTING.md", ".claude/rules/conventions.md"}


def kb_text_files():
    """The shipped ontology, `resources/kb/**.txt`.

    Data rather than code, but the `comment` strings in it are vaelii's own
    prose about vaelii's own vocabulary, so the naming rules bind it. The rest
    of `resources/` is vendored (`public/htmx.min.js`) and is not read.
    """
    for dirpath, _, names in pwalk(pjoin(RESOURCES, "kb")):
        for n in sorted(names):
            if n.endswith(".txt"):
                yield pjoin(dirpath, n)


for path in itertools.chain(repo_text_files(), extra_md_files(),
                            kb_text_files()):
    if pabs(path) == SELF or not os.path.exists(path):
        continue
    rel = prel(path, ROOT)
    if rel in E11_STATES_THE_RULE:
        continue
    for i, line in enumerate(open(path, errors="replace"), 1):
        m = BORROWED_RE.search(line)
        if m:
            word = m.group(0)
            ours = BORROWED[word.lower()]
            flag("E11", path, word,
                 f"{rel}:{i} `{word}` is another system's word for what this "
                 f"engine calls a {ours}")

# ── E12: every doc opens with the three orientation bullets ─────────────────
# A reader arriving from the map, and a model routing on as little context as it
# can get away with, both decide from the same three lines: what the page covers,
# which neighbour owns the thing it is confused with, and what vocabulary to have
# first.  Their value is entirely in being universal — a reader who has to check
# whether this page happens to have them is back to reading the page.  So the
# convention is checked rather than trusted, the way the prose rules are.
ORIENTATION = ("- **Covers:**", "- **Not here:**", "- **Assumes:**")
# A map does not orient itself, and dependencies.md is generated output.
ORIENTATION_EXEMPT = {"docs/README.md", "docs/dependencies.md"}

for doc in md_files():
    rel = prel(doc, ROOT)
    if not rel.startswith("docs/") or rel in ORIENTATION_EXEMPT:
        continue
    lines = open(doc, errors="replace").read().splitlines()
    # The block sits between the title and the first section heading. A bullet
    # wraps across lines, so count the ones that START one rather than the
    # non-blank lines under the title.
    head = itertools.takewhile(lambda ln: not ln.startswith("## "), lines[1:])
    opens = [ln for ln in head if ln.startswith("- **")][:3]
    missing = [want for want, got in zip(ORIENTATION, opens + ["", "", ""])
               if not got.startswith(want)]
    if missing:
        flag("E12", doc, rel,
             f"{rel} does not open with {', '.join(m.strip('- *:') for m in missing)}"
             f" — every doc under docs/ carries Covers / Not here / Assumes under"
             f" its title, so a reader can route without reading the page")

# ── E13: every s-expression example is a whole s-expression ────────────────
# A truncated example is the one documentation error a reader cannot route
# around. Prose that has drifted still says something, and a dead link announces
# itself; a snippet missing its last paren looks exactly like a snippet, and the
# reader who pastes it gets an error about their own REPL rather than about the
# page. Nothing else here reads inside a fence for shape — E1 looks for a record
# definition and finds nothing to say about the other hundred-odd blocks.
#
# `clojure` and `edn` only: both are s-expression languages, so balance is a real
# property of them. A `sh` fence is not, and asking would be a category error.
#
# Deliberate fragments would be the one hard case, and there are none: every
# block in the tree balances today, so the check needs no allowlist and a failure
# means a genuinely broken example. Should a page ever want an open-ended
# snippet, `…` inside a complete form says the same thing and stays pasteable.
SEXP_FENCES = ("clojure", "edn")

for doc in itertools.chain(md_files(), extra_md_files()):
    rel = prel(doc, ROOT)
    for lang, start, body in fenced_blocks(doc):
        if lang not in SEXP_FENCES or not body.strip():
            continue
        note = sexp_imbalance(body)
        if note:
            flag("E13", doc, f"{rel}:{start}",
                 f"the {lang} block at {rel}:{start} does not parse — {note}."
                 f" A reader pastes these; one that cannot be pasted is worse than"
                 f" no example, because the error it raises is about them")

# ── E14: every Clojure source opens with the licence header ────────────────
# The engine is SSPL-1.0 and the adapter siblings are Apache-2.0, on purpose —
# the split is between an engine and the things that plug into it. What makes a
# split like that hold is that every file says which side it is on, in a form a
# scanner reads: a file with no identifier inherits its licence from whatever the
# reader assumes, and a file carrying the *sibling's* identifier says the engine
# is Apache. Neither is visible by reading the code.
#
# Both lines and in this order, because that is what all 382 files do today and a
# convention with one exception is one nobody can check. The identifier is fixed
# rather than merely required: `SSPL-1.0` is the claim, and an Apache header here
# would be a licensing defect that a presence check waves through.
LICENCE_HEADER = ("SPDX-License-Identifier: SSPL-1.0",
                  "Copyright © 2026 Vaelii LLC and the Vaelii contributors.")


def licensed_clj_files():
    for sub in ("src", "test", "bench"):
        for dirpath, _, names in pwalk(pjoin(ROOT, sub)):
            for n in sorted(names):
                if n.endswith(".clj"):
                    yield pjoin(dirpath, n)


for path in licensed_clj_files():
    rel = prel(path, ROOT)
    with open(path, errors="replace") as fh:
        head = [next(fh, "").strip(), next(fh, "").strip()]
    for want, got in zip(LICENCE_HEADER, head):
        if got != ";; " + want:
            flag("E14", path, rel,
                 f"{rel} does not open with the licence header — line "
                 f"{head.index(got) + 1} is {got!r}, expected ';; {want}'. Every"
                 f" .clj under src/, test/ and bench/ carries both lines, in that"
                 f" order; the engine is SSPL-1.0 and the sibling adapters are"
                 f" Apache-2.0, so a file that does not say which it is takes"
                 f" whichever the reader assumed")
            break

# ── E15: a Breaking entry says what it breaks ──────────────────────────────
# `scripts/check-breaking-siblings.sh` greps the sibling checkouts for the
# backticked tokens on an entry's `*Breaks:*` line. An entry without that line
# contributes no tokens, so the sweep runs over it and reports nothing — which
# reads exactly like a sweep that found nothing. The failure is on the record:
# 0.5.0 renamed an `open-kb` option, broke vaelii-foreign's test scaffolding and
# a downstream harness's benchmark cells, and both were found by hand afterwards.
#
# **The unreleased section only**, and that is the whole scoping decision. The
# convention is new: 0.4.0 has thirteen Breaking entries carrying no `*Breaks:*`
# line, 0.3.0 eight, 0.2.0 eight. Those shipped, and rewriting a released
# changelog to satisfy a rule invented after it is archaeology. The first `## `
# section is the one being written, so the check moves forward on its own at
# each release cut with nothing to remember.
#
# An entry is Breaking when it sits under a `### Breaking` heading or its title
# reads `**Breaking: …**`, the two spellings check-breaking-siblings.sh reads.
BREAKING_TITLE = re.compile(r"\*\*Breaking:")

changelog = pjoin(ROOT, "CHANGELOG.md")
if os.path.exists(changelog):
    sections = re.split(r"^## ", open(changelog, errors="replace").read(), flags=re.M)
    if len(sections) > 1:
        unreleased = sections[1]
        version = unreleased.split("\n", 1)[0].strip()
        for part in re.split(r"^(?=### )", unreleased, flags=re.M)[1:]:
            breaking_heading = re.match(r"### Breaking\b", part) is not None
            for entry in re.split(r"\n(?=- \*\*)", part)[1:]:
                if not (breaking_heading or BREAKING_TITLE.search(entry)) or "*Breaks:*" in entry:
                    continue
                title = re.sub(r"\s+", " ", entry.split("**")[1] if "**" in entry else entry)
                flag("E15", changelog, f"CHANGELOG.md:{title[:40]}",
                     f"CHANGELOG {version}: the Breaking entry \"{title[:60]}\" carries"
                     f" no *Breaks:* line. scripts/check-breaking-siblings.sh greps the"
                     f" siblings for the backticked tokens on that line, so an entry"
                     f" without one is swept and reports nothing — indistinguishable"
                     f" from a sibling that is fine. One line under the entry, holding"
                     f" each name a caller would have written (CONTRIBUTING §3.8)")

# Every section, released ones included: a *Breaks:* token split across two lines is one
# no line-wise grep finds. The sibling sweep reads each line on its own, and the preamble
# promises a released section's tokens to a reader's grep.
if os.path.exists(changelog):
    text = open(changelog, errors="replace").read()
    BREAKS_PARA = re.compile(r"^[ \t]*\*Breaks:\*.*?(?=\n[ \t]*\n|\n[ \t]*\*[A-Z]|\n[ \t]*- |\n#|\Z)",
                             re.M | re.S)
    for m in BREAKS_PARA.finditer(text):
        for t in re.finditer(r"`([^`]*)`", m.group(0)):
            if "\n" in t.group(1):
                line = text.count("\n", 0, m.start() + t.start()) + 1
                tok = re.sub(r"\s+", " ", t.group(1))
                flag("E15", changelog, f"CHANGELOG.md:{line}",
                     f"CHANGELOG.md:{line} the *Breaks:* token `{tok}` is split across two"
                     f" lines, so a grep for it misses it: rewrap so the token sits on one")

# ── E22: a release's renames are data that holds ──────────────────────────
# `vaelii.host.sync/rename!` composes every file under resources/renames/, since
# no store records the release that wrote it. That reading is sound only while a
# renamed-away or retired symbol stays out of the shipped KB for good and no
# rename lands on one, which this check holds. A rename the changelog announces
# and the file lacks leaves a downstream store unrewritten.
RENAMES_DIR = pjoin(ROOT, "resources", "renames")
EDN_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|#\{|[{}\[\]()]|[^\s,{}\[\]()";]+')
RENAME_TITLE = re.compile(r"\b(renames?|renamed|merges?|merged|drops?|dropped|removes?"
                          r"|removed|retires?|retired|no longer publishes)\b", re.I)

def edn_atoms(text):
    return [t for t in EDN_TOKEN.findall(text) if not t.startswith(";")]

def read_edn(text):
    toks, pos = edn_atoms(text), 0
    def parse():
        nonlocal pos
        t = toks[pos]; pos += 1
        close = {"{": "}", "#{": "}", "[": "]", "(": ")"}.get(t)
        if close is None:
            return t
        items = []
        while toks[pos] != close:
            items.append(parse())
        pos += 1
        if t == "{":
            return dict(zip(items[::2], items[1::2]))
        return frozenset(items) if t == "#{" else tuple(items)
    return parse()

def rename_rows(m):
    """(sources, targets, re-meant, retired) of one section of a renames map."""
    src, tgt = set(), set()
    for k in (":renames", ":context-merges"):
        d = m.get(k) or {}
        src.update(d.keys()); tgt.update(d.values())
    return src, tgt, set((m.get(":re-meanings") or {}).keys()), set(m.get(":retired") or ())

renames_parsed = {}
if os.path.isdir(RENAMES_DIR):
    for f in sorted(os.listdir(RENAMES_DIR)):
        if not f.endswith(".edn"):
            continue
        path = pjoin(RENAMES_DIR, f)
        try:
            m = read_edn(open(path).read())
            if not isinstance(m, dict):
                raise ValueError("the top-level form is not a map")
        except (IndexError, ValueError) as e:
            flag("E22", path, f, f"resources/renames/{f} does not read as one EDN map ({e})")
            continue
        extra = set(m) - {":renames", ":context-merges", ":re-meanings", ":retired", ":api"}
        if extra:
            flag("E22", path, f, f"resources/renames/{f} holds keys {sorted(extra)}: a renames"
                 f" file holds :renames, :context-merges, :re-meanings, :retired and :api")
        renames_parsed[f] = m

if os.path.exists(changelog) and "unreleased.edn" not in renames_parsed:
    flag("E22", changelog, "resources/renames/unreleased.edn",
         "resources/renames/unreleased.edn is missing: the release being written records"
         " its renames, merges, re-meanings and retirements there (CONTRIBUTING §3.8)")

if renames_parsed:
    kb_tokens = set()
    for dirpath, _, fs in os.walk(pjoin(ROOT, "resources", "kb")):
        for f in fs:
            if f.endswith(".txt"):
                kb_tokens.update(t for t in edn_atoms(open(pjoin(dirpath, f), errors="replace").read())
                                 if not t.startswith('"'))
    api_present = set()
    for golden in ("api-surface.edn", "koinii-surface.edn"):
        gpath = pjoin(ROOT, "test", "golden", golden)
        if not os.path.exists(gpath):
            continue
        g = read_edn(open(gpath).read())
        for top in (g, g.get(":vars") or {}):
            for ns, vs in top.items():
                if isinstance(vs, dict):
                    api_present.update(f"{ns}/{v}" for v in vs)
                    api_present.update(t for x in vs.values() if isinstance(x, (tuple, frozenset))
                                       for t in x if t.startswith(":"))
    gone_vocab, gone_api = set(), set()
    for m in renames_parsed.values():
        s_, _, _, r_ = rename_rows(m); gone_vocab |= s_ | r_
        s_, _, _, r_ = rename_rows(m.get(":api") or {}); gone_api |= s_ | r_
    for f, m in renames_parsed.items():
        path = pjoin(RENAMES_DIR, f)
        for label, sec, gone, held, where in (
                ("", m, gone_vocab, kb_tokens, "the shipped KB (resources/kb/)"),
                (":api ", m.get(":api") or {}, gone_api, api_present, "the API goldens")):
            src, tgt, meant, retired = rename_rows(sec)
            for sym in sorted(tgt & gone):
                flag("E22", path, f"{f}:{sym}", f"the {label}rename onto"
                     f" `{sym}` lands on a symbol a renames file renames away or retires, so"
                     f" composing the files rewrites it again")
            for sym in sorted((src | retired) & held):
                flag("E22", path, f"{f}:{sym}", f"`{sym}` is renamed away or retired,"
                     f" and it is still in {where}")
            if f == "unreleased.edn":
                for sym in sorted((tgt | meant) - held):
                    flag("E22", path, f"{f}:{sym}", f"`{sym}` is a {label}rename target or"
                         f" re-meaning missing from {where}")

    sections = re.split(r"^## ", open(changelog, errors="replace").read(), flags=re.M) \
        if os.path.exists(changelog) else []
    newest = sections[1] if len(sections) > 1 else ""
    own = "unreleased.edn" if newest.startswith("Unreleased") else newest.split(" ", 1)[0] + ".edn"
    rows = set()
    for sec in (renames_parsed.get(own) or {}, (renames_parsed.get(own) or {}).get(":api") or {}):
        for part in rename_rows(sec):
            rows |= part
    if os.path.exists(changelog) and "unreleased.edn" in renames_parsed:
        for part in re.split(r"^(?=### )", newest, flags=re.M)[1:]:
            breaking_heading = re.match(r"### Breaking\b", part) is not None
            for entry in re.split(r"\n(?=- \*\*)", part)[1:]:
                if not (breaking_heading or BREAKING_TITLE.search(entry)) or "**" not in entry:
                    continue
                title = re.sub(r"\s+", " ", entry.split("**")[1])
                breaks = re.search(r"\*Breaks:\*(.*?)(?=\n\s*\*[A-Z]|\Z)", entry, re.S)
                if not (RENAME_TITLE.search(title) and breaks):
                    continue
                for tok in re.findall(r"`([^`\s]+)`", breaks.group(1)):
                    if (re.fullmatch(r"[\w.\-]+/\S+", tok) or re.fullmatch(r":[\w\-?!*]+", tok)) \
                            and tok not in rows:
                        flag("E22", changelog, f"CHANGELOG.md:{tok}",
                             f"CHANGELOG: the Breaking entry \"{title[:60]}\" renames, merges,"
                             f" drops or retires `{tok}`, and resources/renames/{own}"
                             f" holds no row naming it (CONTRIBUTING §3.8)")

# ── E16: an index read is an entry point's, and an as-stored one is named ───────────
# The `IndexStore` posting sets are storage: they hold a defeated default, a
# conclusion whose support was withdrawn and a spelling an equality retired,
# because all three are revivable and belief lives in the JTMS instead. So every
# raw read has a question attached — stored, or IN — and read straight off
# `vaelii.impl.protocols` there is nothing to say which answer the caller wanted.
# A forgotten belief filter and a deliberate as-stored read are the same three
# characters.
#
# `vaelii.impl.reads` is where the question gets asked, in the name of the read:
# `as-stored-…` / `stored-…` over the index store, `in-…` over the KB. This
# check is what keeps the entry points the only way in, and the allowlist below is the one
# place an exception is written down.
#
# The allowlist is not a list of trusted callers — it is the implementers. A store
# answering the protocol, the retrieval that *builds* the labelled reads, and the
# dump that copies the index wholesale are all below the question rather than
# ducking it: there is no belief to filter by at the point they run.
#
# Scoped to the INDEX reads, and `RecordStore` is deliberately outside it: a record
# IS the storage, so fetching one asks nothing about belief. `p/get-sentex` beside a
# entry point here is the ordinary shape and not a second violation.
#
# What this does NOT see, stated so nobody over-trusts it: a read reached through a
# bound var (`(let [f p/lookup] (f idx path))`) looks like a value to this rule and passes, and so
# does one behind a `resolve`. Closing that would mean banning the value form, which
# is the form the planner's injected cost model is built from. The rule catches the
# read somebody writes without thinking, not the one somebody hides.
E16_READS = ("lookup", "leaf-at", "count-at", "children",
             "sentexes-with-functor", "count-with-functor", "sentexes-with-args",
             "sentexes-with-terms", "index-entries",
             "family-count", "family-children", "family-child-count", "family-leaf",
             "family-member?", "family-handles")
E16_OK_FILES = {
    # the entry points themselves
    "src/vaelii/impl/reads.clj",
    # the protocol that declares them
    "src/vaelii/impl/protocols.clj",
    # retrieval: kb and resolution are what a believed read is BUILT from — the
    # matcher, the visibility filters, the equality rewrite and `sentexes-matching`
    "src/vaelii/impl/kb.clj",
    "src/vaelii/impl/resolution.clj",
    # storage backends, answering the protocol or decorating another store
    "src/vaelii/impl/columnar.clj",
    "src/vaelii/impl/kv.clj",
    "src/vaelii/impl/disk/index_snapshot.clj",
    # the portable projection: a dump copies every entry the index holds, by
    # definition without reading one of them
    "src/vaelii/impl/io/snapshot.clj",
}
E16_BACKTICKED = re.compile(r"`[^`]*`")
E16_CALL = re.compile(r"\bp/(" + "|".join(re.escape(r) for r in E16_READS) + r")(?![\w?-])")

for path in clj_files():
    rel = prel(path, ROOT)
    if rel in E16_OK_FILES:
        continue
    for i, line in enumerate(open(path, errors="replace"), 1):
        # a backticked `p/lookup` is prose ABOUT the read, which is what a doc
        # reference is for and never a call — E2 already checks those resolve
        m = E16_CALL.search(E16_BACKTICKED.sub("", line))
        if not m:
            continue
        flag("E16", path, f"p/{m.group(1)}",
             f"{rel}:{i} `p/{m.group(1)}` — a raw index read outside "
             f"vaelii.impl.reads. The index answers what is STORED, so the read owes "
             f"an answer to which it wants: `reads/as-stored-…` (and say in the "
             f"docstring what a stored-but-disbelieved answer is for) or "
             f"`reads/in-…`. If this file implements the protocol rather than "
             f"reading through it, add it to E16_OK_FILES with the reason")

# The family reads serve every family, so the `reads` entry point is where the family
# is named and tallied (T1); the trie's `count-at` and `leaf-at` go the same way. Only
# the entry points and the two implementers call them.
E16_FAMILY_READS = ("family-count", "family-children", "family-child-count", "family-leaf",
                    "family-member?", "family-handles", "count-at", "leaf-at")
E16_FAMILY_FILES = {
    "src/vaelii/impl/reads.clj",
    "src/vaelii/impl/protocols.clj",
    "src/vaelii/impl/kv.clj",
    "src/vaelii/impl/columnar.clj",
    # the image writer reads the root count of the store it images, below any reader
    "src/vaelii/impl/disk/index_snapshot.clj",
}
E16_FAMILY_CALL = re.compile(r"\bp/(" + "|".join(re.escape(r) for r in E16_FAMILY_READS) + r")(?![\w?-])")

# A read over every context reads past the reader's ancestor set, which context scoping
# forbids unless the read is deliberately global. It passes `p/every-context` — never
# nil, which a family read refuses — through a `reads/…-global` entry point, and this
# allowlist names who calls one, as E17's does for `tax/…-global`. The reason lives in the
# caller's docstring or beside the row.
E16_GLOBAL_ALLOW = {
    # The contexts a temporal network's region is read at: each is then read scoped, over
    # what it sees.
    ("src/vaelii/impl/network_regions.clj", "governing"),
    # Discovery only: sparse rule ids and candidate source contexts, not reader authority.
    ("src/vaelii/impl/rewrite_query.clj", "read-consumer-census"),
    ("src/vaelii/impl/rewrite_query.clj", "reader-contexts"),
    # A mark in CxUniverse is seen from every context, so its conflict reads every context.
    ("src/vaelii/impl/checks.clj", "self-tuple-declaration-conflict"),
    # A fact in CxUniverse is seen from every context, so its merge readers are the
    # contexts storing a partner.
    ("src/vaelii/impl/special.clj", "merge-readers"),
    # The membership candidates are keyed by term over every context; the reader's
    # ancestor set filters the entries afterwards.
    ("src/vaelii/impl/checks.clj", "believed-membership-entries"),
    # A genlCx move's slice sweep finds the maps naming a slice of a context it shows in
    # every context, and `provers/slice-parts` decides whether each names a slice.
    ("src/vaelii/impl/special.clj", "named-slices"),
    # The taxonomy is keyed by edge, not by reader: an entry's supporters in every
    # context decide whether it is installed, and the scoped closures filter by context.
    ("src/vaelii/impl/taxonomy.clj", "supporters-of"),
    ("src/vaelii/impl/taxonomy.clj", "unmark-disjoint-metatype!"),
    ("src/vaelii/impl/taxonomy.clj", "stored-disjoint-metatype?"),
    # The unscoped census of every stored supporter functor, for the unscoped closure.
    ("src/vaelii/impl/taxonomy.clj", "all-keys"),
    # The mints in a type and a declaration's `(unary_predicate T)` entailment, in every
    # context, read when T's length moves: a length holds at every context.
    ("src/vaelii/impl/special.clj", "type-mint-justifications"),
    ("src/vaelii/impl/special.clj", "hold-type-mints!"),
    # The rules on a typed calculus predicate in every context, queued when a membership
    # moves what the predicate admits: each queued rule is re-checked from its own context.
    ("src/vaelii/impl/special.clj", "recheck-typed-admission"),
    # A stored rule reading `storedTupleLength` in every context moves the answer a
    # `StoredLengthProver` gives, and the read finds those rules wherever they are stated.
    ("src/vaelii/impl/provers.clj", "length-read?"),
    # A length's first or last fact, counted in every context because `storedTupleLength`
    # is defined over them all.
    ("src/vaelii/impl/provers.clj", "stored-length-moved?"),
    # The re-check index rebuilt from the records: every stored rule, in every context.
    ("src/vaelii/impl/special.clj", "post-recheck-keys!"),
    # The supporter visibility check and its readers: the targets every stored except and
    # defeat names, each filtered by the reader's view afterwards.
    ("src/vaelii/impl/except.clj", "named-entries"),
    ("src/vaelii/impl/kb.clj", "supporter-reaches?"),
    ("src/vaelii/impl/except.clj", "genlCx-excepts"),
    # The declared forced-monotonic set: a reader's rules reading a predicate it misses, kept by its
    # ancestor set, and a declaration's switch over every reader's network state.
    ("src/vaelii/impl/except.clj", "forced-state"),
    ("src/vaelii/impl/except.clj", "forced-reads?"),
    ("src/vaelii/impl/checks.clj", "force-reach!"),
    # A declaration's reach: the contexts stating its predicate, each kept when a context
    # at or below the declaration's sees it, over the unscoped closures a placement reads.
    ("src/vaelii/impl/chain.clj", "declaration-reach"),
    ("src/vaelii/impl/resolution.clj", "defeated-index"),
    # A rule read with no reader context: `concluding-rule-handles`' unscoped arities and
    # `concludes?`, the shadowing check that probes the same buckets, a stratification
    # check over every rule, its test for a rule concluding below an edge and the rules
    # whose firing it can drop, three whole-KB reports, and the rules a correspondence
    # moving re-spells in every context.
    ("src/vaelii/impl/resolution.clj", "concluding-rule-handles"),
    ("src/vaelii/impl/resolution.clj", "concludes?"),
    ("src/vaelii/impl/checks.clj", "stored-stratification-graph"),
    ("src/vaelii/impl/checks.clj", "edge-negation-cycle"),
    ("src/vaelii/impl/checks.clj", "cycle-closing-rules"),
    ("src/vaelii/impl/checks.clj", "concludes-merge?"),
    ("src/vaelii/impl/checks.clj", "declared-firings"),
    ("src/vaelii/impl/chain.clj", "rule-firing-report"),
    ("src/vaelii/impl/nat.clj", "corresponded-rules"),
    ("src/vaelii/impl/nat.clj", "held-application-rules"),
    ("src/vaelii/impl/nat.clj", "formula-position-rules"),
    # The planner's lead choice under a variable context, which has no ancestor set yet:
    # the argument's census over every context bounds what the lead can cost.
    ("src/vaelii/impl/resolution.clj", "arg-lead"),
    # The mint withdrawal: a mint is a fact about a stored justification, filed in every
    # context, and each candidate's belief and placement are read per record.
    ("src/vaelii/impl/special.clj", "withdrawal-candidates"),
    # The restart preflight: whether any stored mint support, in any context, is stale.
    ("src/vaelii/impl/special.clj", "any-surplus?"),
    ("src/vaelii/impl/special.clj", "edge-route-candidates"),
    ("src/vaelii/impl/special.clj", "subsumed-mint-blocks"),
    ("src/vaelii/impl/special.clj", "departed-context-edge-mints"),
    # The settle's up-front question asks the mint withdrawal's presence check for it.
    ("src/vaelii/impl/settle.clj", "idle-conditions"),
    # A body's both polarities in every context, a superset the negation placement scopes.
    ("src/vaelii/impl/decide/negation.clj", "polarity-handles"),
    # The calendar side of a point-order link's candidate pairs: a superset of the pairs
    # `reconcile-pairs` then decides under each pair's own scoped order.
    ("src/vaelii/impl/context_nat.clj", "calendar-handles"),
    # A relation's length is read the same at every context, so a tuple breaking it is
    # inert in every context and the refresh reads the shape's tuples in all of them.
    ("src/vaelii/impl/decide/arity.clj", "refresh-shapes!"),
    # A relation's length is read the same at every context, off its bindings in every
    # context.
    ("src/vaelii/impl/decide/arity.clj", "held-bindings"),
    ("src/vaelii/impl/decide/arity.clj", "write-breaks"),
    # The argument holds' candidates are a superset over every context, each decided
    # again from its own context (`checks/argument-conviction`).
    ("src/vaelii/impl/checks.clj", "declaration-candidates"),
    ("src/vaelii/impl/checks.clj", "declarations-naming"),
    ("src/vaelii/impl/checks.clj", "rules-on"),
    # A metatype route's class membership is stored in CxUniverse, so the memberships a
    # write moves are read from every context.
    ("src/vaelii/impl/chain.clj", "class-route-memberships"),
    # The self tuples under an `irreflexive` mark when no reader set is given.
    ("src/vaelii/impl/decide/tuple.clj", "self-tuples-under"),
    # The vocabulary: the term-name set keys no context, and the public reads and the
    # quality report list every name the KB stores.
    ("src/vaelii/core.clj", "terms"),
    ("src/vaelii/core.clj", "term-count"),
    ("src/vaelii/core.clj", "find-terms"),
    ("src/vaelii/impl/quality.clj", "vocabulary-pass"),
    # The term-name set keys no context, so the quoted Specified population reads every
    # context's names and keeps those a posting in the reader's ancestor set writes.
    ("src/vaelii/impl/predall.clj", "written-terms"),
    # A rule read keyed by predicate over the rules stated in any context: a forward firing,
    # a re-join or a lazy-forward proof places each firing from its antecedents' contexts,
    # a definitional check or a report reads every stored rule, and `direct-concluders` is
    # the stored graph.
    ("src/vaelii/impl/chain.clj", "fire-rules-for"),
    ("src/vaelii/impl/chain.clj", "permuting-rejoin-rules"),
    ("src/vaelii/impl/special.clj", "rules-taking"),
    ("src/vaelii/impl/chain.clj", "transitive-rejoin-rules"),
    ("src/vaelii/impl/chain.clj", "reflexive-rejoin-rules"),
    ("src/vaelii/impl/chain.clj", "type-rule-reader"),
    # A departed existence statement has no reader context, and any rule may place in a
    # context that sees it, so the candidate rules are read in every context; each firing
    # checks existence at its own placement context.
    ("src/vaelii/impl/chain.clj", "result-type-rejoin-handles"),
    ("src/vaelii/impl/chain.clj", "closure-rejoin-rules"),
    ("src/vaelii/impl/chain.clj", "lazy-table"),
    ("src/vaelii/impl/kb.clj", "stores-engine-rule?"),
    ("src/vaelii/impl/chain.clj", "lazy-readers"),
    ("src/vaelii/impl/special.clj", "lazy-guard-readers"),
    ("src/vaelii/impl/special.clj", "recheck-on-separation"),
    ("src/vaelii/impl/chain.clj", "separation-denial-rejoins"),
    ("src/vaelii/impl/special.clj", "requeue-separation-denial-rules"),
    # The rules on a preserved predicate, for the re-join, the re-check and `recover`:
    # placement decides where a firing lands.
    ("src/vaelii/impl/inherit.clj", "antecedent-rules"),
    ("src/vaelii/impl/special.clj", "recheck-on-qualitative"),
    ("src/vaelii/impl/provers.clj", "closed-extent-rules"),
    ("src/vaelii/impl/special.clj", "transitive-partner-functors"),
    ("src/vaelii/impl/special.clj", "closure-reader-rules"),
    ("src/vaelii/impl/special.clj", "one-justification-rules"),
    ("src/vaelii/impl/checks.clj", "negative-edge-rules"),
    ("src/vaelii/impl/checks.clj", "stored-generators"),
    ("src/vaelii/impl/checks.clj", "forward-steps"),
    ("src/vaelii/impl/integrity.clj", "converse-rule"),
    ("src/vaelii/impl/integrity.clj", "known-exception?"),
    ("src/vaelii/impl/rules.clj", "direct-concluders"),
    # A predicate-agnostic argument read: the slot union keys no context, the public reads
    # answer over every context, a planner's or a lead's count bounds a cost its scoped
    # read then pays, and a candidate set is filtered per record by the reader's view.
    ("src/vaelii/core.clj", "sentexes-with-arg"),
    ("src/vaelii/core.clj", "count-with-arg"),
    ("src/vaelii/impl/plan.clj", "est-matches"),
    ("src/vaelii/impl/plan.clj", "summary"),
    ("src/vaelii/impl/plan.clj", "memo-opts"),
    ("src/vaelii/impl/resolution.clj", "lead-agnostic?"),
    ("src/vaelii/impl/resolution.clj", "lead-candidates"),
    ("src/vaelii/impl/checks.clj", "lead-from-source?"),
    ("src/vaelii/impl/inherit.clj", "extent-size"),
    ("src/vaelii/impl/inherit.clj", "claim-reach-separated"),
    ("src/vaelii/impl/inherit.clj", "edge-reach"),
    ("src/vaelii/impl/checks.clj", "membership-handles-led"),
    ("src/vaelii/impl/special.clj", "mint-members-in"),
    ("src/vaelii/impl/special.clj", "transitive-left-ends"),
    ("src/vaelii/impl/abduce.clj", "edge-handles"),
    ("src/vaelii/impl/clashes.clj", "believed-at-arg1"),
    ("src/vaelii/impl/resolution.clj", "type-memberships"),
    ("src/vaelii/impl/decide/membership.clj", "term-handles"),
    # The distinct arguments at a declared position: the trie keys the context last, and
    # each argument's contexts are then read narrowed to the declaration's.
    ("src/vaelii/impl/checks.clj", "declaration-conflict"),
    # The contexts holding a predicate's facts, the reader enumeration of a computed goal
    # and of a support-carrying antecedent: every such context is a candidate reader.
    ("src/vaelii/impl/provers.clj", "held-contexts"),
    # An open `(t ?x)`'s declared types and the distinct arguments at a declared position:
    # a presence count before the scoped declaration read, and the trie keys the context
    # last, so each argument's contexts are then read narrowed to the reader's.
    ("src/vaelii/impl/provers.clj", "uncovered-declarations"),
    ("src/vaelii/impl/provers.clj", "open-candidates"),
    # The token-table check reads every stored generator a grant's write triggers, in
    # whatever context it is stated: a genlCx edge stored later would make it visible.
    ("src/vaelii/host/serve.clj", "generators-on"),
}
E16_GLOBAL_CALL = re.compile(r"\breads/([\w?!*-]+-global)(?![\w?-])")
E16_EVERY = re.compile(r"\bp/every-context\b")
E16_DEF = re.compile(r"\(def[\w-]*\s+(?:\^[^\s]+\s+)*([^\s\)]+)")
E16_SEEN = set()

for path in clj_files():
    rel = prel(path, ROOT)
    enclosing = "?"
    for i, line in enumerate(open(path, errors="replace"), 1):
        if line.startswith("(def"):
            m = E16_DEF.match(line)
            enclosing = m.group(1) if m else "?"
        code = E16_BACKTICKED.sub("", line.split(";", 1)[0])
        m = E16_FAMILY_CALL.search(code)
        if m and rel not in E16_FAMILY_FILES:
            flag("E16", path, f"p/{m.group(1)}",
                 f"{rel}:{i} `p/{m.group(1)}` — a family read outside vaelii.impl.reads. "
                 f"The family methods serve every family, so the `reads` entry point names the "
                 f"family and tallies it: call `reads/…` instead")
        m = E16_GLOBAL_CALL.search(code)
        if m and (rel, enclosing) in E16_GLOBAL_ALLOW:
            E16_SEEN.add((rel, enclosing))
        if m and rel != "src/vaelii/impl/reads.clj" and (rel, enclosing) not in E16_GLOBAL_ALLOW:
            flag("E16", path, f"reads/{m.group(1)}",
                 f"{rel}:{i} `{enclosing}` calls `reads/{m.group(1)}` — a read over every "
                 f"context outside the allowlist. A read sees what its context sees (README.md, "
                 f"context scoping): pass the reader's ancestor set to the scoped entry point, or "
                 f"add `{enclosing}` to E16_GLOBAL_ALLOW and say in its docstring why it reads "
                 f"every context")
        if (rel == "src/vaelii/impl/reads.clj" and E16_EVERY.search(code)
                and not enclosing.endswith("-global")):
            flag("E16", path, "p/every-context",
                 f"{rel}:{i} `{enclosing}` passes `p/every-context` — an entry point reading "
                 f"every context is named `…-global`, so E16_GLOBAL_ALLOW sees its callers")

for rel, enclosing in sorted(E16_GLOBAL_ALLOW - E16_SEEN):
    flag("E16", pjoin(ROOT, rel), f"{rel}:{enclosing}",
         f"E16_GLOBAL_ALLOW names `{enclosing}` in {rel}, which calls no `reads/…-global` "
         f"entry point: drop the entry, so the allowlist names only the callers with a reason")

# ── E17: an unscoped taxonomy read is allowlisted, never reached for ───────
# Context scoping is the third invariant: a read sees what its context sees, up the
# genlCx ancestor set. `vaelii.impl.taxonomy` answers each closure both ways — `genls` walks
# the edges visible from a context, `genls-global` walks every active edge whoever
# can see it — and on a KB where no edge is context-restricted the two return the
# same object. That is what makes the global read dangerous rather than merely
# broad: the caller that meant to scope and did not is right on every KB until the
# one it is wrong on.
#
# The flat-cache reads (`has-prop?`, `inverse-of`, `disjoint?`, …) answer the same two
# ways through their arity: with a concrete context they read the declarations that
# context believes, and with none (or nil, or a `?var`) they read every declaration the
# cache holds, one a defeat or an except hides from every reader included.  E17 holds a
# context-free call to one of them to the same allowlist.
#
# So an unscoped read is a decision, and this is where the decisions are listed. Each
# allowlist entry is a `(file, top-level def)` pair, and the reason lives in that
# definition's own docstring — the allowlist records THAT there is one, the docstring
# says what it is. A caller that cannot state a reason wants the scoped arity.  An allowlist
# entry whose definition makes no unscoped read is itself an E17 finding.
#
# `vaelii.impl.taxonomy` itself is not on the allowlist and needs no entry: it calls its
# own readers unqualified, and this rule is about reaching one through the alias.
# A `tax/` read is global by its name: every one spelled with `-global`.
E17_GLOBAL = re.compile(r"\btax/([\w?*!<>=+-]*-global(?:-[\w?*!<>=+-]+)?)(?![\w?*!<>=+-])")
# The flat-cache reads and the argument index their context takes, counting from the
# first argument.  An `:optional` context makes the call unscoped when the call stops
# before it; a required one when the form there is nil or a `?var`.
E17_FLAT = {
    "tax/has-prop?": (3, "optional"), "tax/inverse-of": (2, "optional"),
    "tax/inverses-of": (2, "optional"), "tax/inverses-under": (2, "optional"),
    "tax/disjoint?": (3, "optional"), "tax/props-over": (3, "optional"),
    "tax/functional-in-arg-over": (2, "optional"), "tax/declared-arity": (2, "optional"),
    "kb/disjoint?": (3, "optional"),
    "tax/separation-test": (2, "required"), "tax/disjointness-test": (2, "required"),
    "tax/separating-partners": (2, "required"), "tax/separation-frame": (2, "required"),
    "tax/covers-over": (2, "required"), "tax/covers-naming-visible": (2, "required"),
    "tax/separating-pairs": (1, "required"),
    # The reads with no scoped arity: the census of a mark and its wrappers.  Every call
    # is unscoped, except as the argument of `seq`, `empty?` or `not-empty`: a presence
    # check of the mark anywhere in the KB, ahead of work a later scoped read decides.
    "tax/props": (None, "census"), "tax/mention-marks": (None, "census"),
    "tax/commuting-groups": (None, "census"),
}
E17_PRESENCE_TESTS = ("seq", "empty?", "not-empty")
E17_ALLOW = {
    # Evidence of the SAME KB-wide stored-key primitive, with explicit proof-local roles.
    ("src/vaelii/impl/rewrite_query.clj", "primitive-mark-evidence"),
    # A fact in CxUniverse merges with a partner in any context: the predicates above and
    # below its functor in every context name where a partner may be stored.
    ("src/vaelii/impl/special.clj", "merge-readers"),
    # The pairs a departing `genl` edge moved, read from the global closure as a superset
    # of any context's; the re-join it seeds reads `genl` scoped.
    ("src/vaelii/impl/special.clj", "closure-edge-rejoins"),
    # Whether a sentence can flip a `different` guard reads the global closure, as the
    # re-check fan it narrows does.
    ("src/vaelii/impl/rules.clj", "flips-different?"),
    # The existence re-derivation's candidates and its presence check: a `genl` edge
    # stated in any context changes the subtypes some context reads, and each candidate
    # re-derives with reads scoped to its own context.
    ("src/vaelii/impl/existence.clj", "stores-below?"),
    ("src/vaelii/impl/special.clj", "stored-facts-of"),
    ("src/vaelii/impl/special.clj", "facts-under-move"),
    # A term merge restates the premises of every context, so a disjoint declaration in
    # any one of them refuses it.
    ("src/vaelii/impl/term_edit.clj", "merge-problem"),
    # A merge stored at one context is read in every context below it.  A rival blocks it
    # wherever some context sees both, so the reach is the whole genlCx closure.
    ("src/vaelii/impl/checks.clj", "seen-together?"),
    ("src/vaelii/impl/checks.clj", "slot-candidates"),
    # The subsumption reading behind `disjointness-audit` and `subsumption-statuses`:
    # at its five-argument arity `genl?` and the shared subtypes read every edge, as the
    # documented short arities of `genl?` and `specs` do, and the vantage reaches the
    # separation and the overlap witnesses only.  The `:open-sibling-pair` pass passes
    # `scoped?` and reads the audit context's edges instead.
    ("src/vaelii/impl/integrity.clj", "subsumption-reading"),
    # Assert-time refusals.  `genlCx-problems` refuses a `genlCx` cycle, which changes what
    # every reader sees, so it reads `genlCx?-global`.  `genl-problems`,
    # `covering-problems` and `disjoint-problems` read the edges the asserting context
    # sees (#92, #254, docs/taxonomy.md).  `sees-genl-path?` runs the global walk first as
    # a filter: it reads no index, and the scoped read runs only on a pair it admits.
    ("src/vaelii/impl/wff.clj", "genlCx-problems"),
    ("src/vaelii/impl/wff.clj", "sees-genl-path?"),
    ("src/vaelii/impl/wff.clj", "negation-walk"),
    ("src/vaelii/impl/wff.clj", "genl-negation-cycle"),
    # The stratification graph reads every `reflexive` mark and its closure unscoped, as
    # it reads `genl`, and a cycle's members are the marks that walk read.
    ("src/vaelii/impl/wff.clj", "merge-reached"),
    ("src/vaelii/impl/checks.clj", "cycle-members"),
    ("src/vaelii/impl/wff.clj", "merges?"),
    ("src/vaelii/impl/wff.clj", "reflexive-at-or-below?"),
    ("src/vaelii/impl/wff.clj", "reflexive-negation-cycle"),
    ("src/vaelii/impl/checks.clj", "concludes-merge?"),
    ("src/vaelii/impl/checks.clj", "reflexive-negation-cycle"),
    ("src/vaelii/impl/checks.clj", "edge-negation-cycle"),
    # An arrival trigger: a mark or a swap edge stated in any context can bring a stored
    # tuple under a converse mark, so the trigger reads the KB-wide mark set; each reader
    # scopes the marks it reads.
    ("src/vaelii/impl/special.clj", "converse-mark-over?"),
    # The tuple routes are unscoped, a superset over every reader
    # (`decide/unscoped-closures`); the placement requires a visible supporter per key at
    # each placement context.
    ("src/vaelii/impl/decide/tuple.clj", "signed-convicting"),
    ("src/vaelii/impl/checks.clj", "stored-stratification-graph"),
    ("src/vaelii/impl/checks.clj", "stratification-graph-current?"),
    ("src/vaelii/impl/checks.clj", "genls-problem"),
    ("src/vaelii/impl/checks.clj", "covering-genls-problem"),
    ("src/vaelii/impl/checks.clj", "breaks-demand?"),
    ("src/vaelii/impl/checks.clj", "held-demand-test"),
    # The forward join and the trigger keys. A firing is placed in a context the join
    # decides, so the candidate fan cannot be scoped by one — the rule index is keyed
    # on the global closure and the placement narrows afterwards (docs/contexts.md).
    ("src/vaelii/impl/rules.clj", "trigger-keys"),
    ("src/vaelii/impl/chain.clj", "subsumption-links"),
    ("src/vaelii/impl/chain.clj", "permuting-rejoin-rules"),
    ("src/vaelii/impl/chain.clj", "transitive-rejoin-rules"),
    ("src/vaelii/impl/chain.clj", "transitive-source-preds"),
    ("src/vaelii/impl/chain.clj", "walks-its-own-conclusion?"),
    ("src/vaelii/impl/chain.clj", "solve-closure"),
    ("src/vaelii/impl/chain.clj", "solve-result-type"),
    ("src/vaelii/impl/chain.clj", "declared-functions"),
    ("src/vaelii/impl/chain.clj", "result-type-uppers"),
    ("src/vaelii/impl/chain.clj", "result-type-seeds"),
    # The candidate rules a departed bound or classification can move: the statement has no
    # reader context and each firing checks existence at its own placement context.
    ("src/vaelii/impl/chain.clj", "result-type-rejoin-handles"),
    ("src/vaelii/impl/chain.clj", "closure-rejoins"),
    ("src/vaelii/impl/chain.clj", "solve-separation"),
    ("src/vaelii/impl/chain.clj", "separated-from"),
    # The types an edge reading may be owed at: each placement then decides its paths
    # with the scoped `subsumption-support`.
    ("src/vaelii/impl/chain.clj", "edge-readings-wanted"),
    ("src/vaelii/impl/special.clj", "separation-moved-types"),
    ("src/vaelii/impl/special.clj", "nonempty-moved-types"),
    ("src/vaelii/impl/special.clj", "requeue-separation-denial-rules"),
    # A candidate filter for the mints a cycle-closing `genl` edge releases; each released
    # mint is asked again from its own placement.
    ("src/vaelii/impl/special.clj", "closes-genl-cycle?"),
    # A candidate filter for the guarded firings a `genl` edge re-checks; each kept
    # firing is asked again from its own placement.
    ("src/vaelii/impl/recheck.clj", "genl-pair-test"),
    # The structural genlCx producer's candidate reads: a superset of the pairs its oracle
    # then decides under the scoped closure (`r-evidence`).
    ("src/vaelii/impl/context_nat.clj", "comparable-terms"),
    ("src/vaelii/impl/context_nat.clj", "pairs-across"),
    ("src/vaelii/impl/context_nat.clj", "unbroken-type?"),
    ("src/vaelii/impl/context_nat.clj", "unbroken-arrivals"),
    ("src/vaelii/impl/context_nat.clj", "declared-heads"),
    # The producer's edge meets `wff/genlCx-problems`'s unscoped cycle test, so the pair
    # reads the closure that test reads.
    ("src/vaelii/impl/context_nat.clj", "reconcile-pair"),
    # A departed edge releases the pairs `reconcile-pair`'s unscoped test kept from
    # building, so both the departure and the pairs are read over that closure.
    ("src/vaelii/impl/context_nat.clj", "release-suppressed"),
    ("src/vaelii/impl/context_nat.clj", "reconcile-edge-move"),
    ("src/vaelii/impl/inherit.clj", "moved-in"),
    # The candidate spec set is a superset over readers; `claims` and `positions` are
    # scoped to the asking context.
    ("src/vaelii/impl/inherit.clj", "negating-claims"),
    # Discovery's trigger over every context, a superset over readers.
    ("src/vaelii/impl/inherit.clj", "negating-predicates"),
    # Unscoped over-approximating readings for discovery's vantages (docs/inherit.md).
    ("src/vaelii/impl/inherit.clj", "denial-readings"),
    ("src/vaelii/impl/inherit.clj", "witness?"),
    # a preservation along genlCx is a claim about the context topology, read with no
    # `except` holes (docs/inherit.md, "From whose vantage")
    ("src/vaelii/impl/inherit.clj", "witness-terms"),
    ("src/vaelii/impl/inherit.clj", "licensing-functors"),
    ("src/vaelii/impl/inherit.clj", "crossings"),
    ("src/vaelii/impl/inherit.clj", "crossing-hits"),
    ("src/vaelii/impl/inherit.clj", "self-positions"),
    # The backward claim search weighs its two seeds by the unscoped reach, an upper
    # bound on the scoped one; the search itself reads the scoped `genl?`.
    ("src/vaelii/impl/inherit.clj", "stated-reached?"),
    ("src/vaelii/impl/inherit.clj", "goal-reached?"),
    ("src/vaelii/impl/provers.clj", "subsumption-routes"),
    # The contexts a forward join asks `(nonempty C)` at, a superset over every reader;
    # each context then asks the answer from its own vantage.
    ("src/vaelii/impl/provers.clj", "nonempty-contexts"),
    # Re-check triggers. A trigger must over-approximate in the direction the answer
    # is: a declaration this edge cannot see still qualifies a rule in some context
    # that can, and a missed trigger is a wrong belief where a spare one is a query
    # (`inherit/declared` states the argument in full).
    ("src/vaelii/impl/special.clj", "recheck-declaration"),
    ("src/vaelii/impl/special.clj", "trigger-named-facts"),
    ("src/vaelii/impl/special.clj", "arg-declared-types"),
    ("src/vaelii/impl/special.clj", "recheck-arg-inferred"),
    ("src/vaelii/impl/special.clj", "composed-exception-rules"),
    ("src/vaelii/impl/special.clj", "lazy-guard-readers"),
    ("src/vaelii/impl/special.clj", "answered-predicates"),
    ("src/vaelii/impl/special.clj", "recheck-typed-admission"),
    ("src/vaelii/impl/special.clj", "negated-rechecks"),
    ("src/vaelii/impl/special.clj", "subtree-sentexes"),
    ("src/vaelii/impl/special.clj", "stored-facts-in-ancestors"),
    ("src/vaelii/impl/special.clj", "edge-route-candidates"),
    # Sizes the unscoped descendants only to pick the cheaper of two scoped reads; the
    # contexts it answers are `sees?`'s or `context-down`'s either way.
    ("src/vaelii/impl/special.clj", "withdrawal-candidates"),
    ("src/vaelii/impl/special.clj", "released-terms"),
    ("src/vaelii/impl/special.clj", "super-reaches-declaration?"),
    # Which mints a departure can have withheld, a superset over every placement: each
    # one it keeps is asked again from its own placement (`checks/subsumed-mint`).
    ("src/vaelii/impl/special.clj", "may-release"),
    # The predicates a declaration binds, read across every context the facts are stored
    # in; each fact is then asked its own context's declarations.
    ("src/vaelii/impl/special.clj", "declared-functors"),
    ("src/vaelii/impl/special.clj", "trigger-entailments"),
    ("src/vaelii/impl/special.clj", "descent-surplus-placements"),
    # The predicates below or above the one a `try-assert` writes, a superset over every
    # context: a `genl` edge stated below the writer's context relates them there, and
    # each tuple found is then asked from its own vantage.
    ("src/vaelii/impl/checks.clj", "declaration-conflict"),
    ("src/vaelii/impl/checks.clj", "self-tuple-declaration-conflict"),
    ("src/vaelii/impl/checks.clj", "below-declaration-conflict"),
    ("src/vaelii/impl/checks.clj", "rule-declaration-conflict"),
    ("src/vaelii/impl/inherit.clj", "moved-goal-test"),
    ("src/vaelii/impl/qcn_kb.clj", "held-contexts"),
    ("src/vaelii/impl/qcn_kb.clj", "calculi-triggered-by"),
    ("src/vaelii/impl/network_regions.clj", "triggers?"),
    ("src/vaelii/impl/network_regions.clj", "governing"),
    ("src/vaelii/impl/chain.clj", "answered-by-calculus?"),
    ("src/vaelii/impl/special.clj", "rule-reads-above"),
    ("src/vaelii/impl/special.clj", "rule-key-functors"),
    ("src/vaelii/impl/special.clj", "key-fan"),
    ("src/vaelii/impl/special.clj", "under-seen-edges"),
    ("src/vaelii/impl/special.clj", "negative-subsumption-seeds"),
    # Settle's candidate discovery. An over-approximated candidate merely checks and
    # yields nothing, and the arbitration that follows is context-scoped anyway.
    ("src/vaelii/impl/recheck.clj", "negates-reaches?"),
    ("src/vaelii/impl/discovery.clj", "separated-reach"),
    ("src/vaelii/impl/discovery.clj", "preserved-below"),
    ("src/vaelii/impl/discovery.clj", "separated-under"),
    ("src/vaelii/impl/inherit.clj", "edge-reach"),
    ("src/vaelii/impl/inherit.clj", "edge-terms"),
    # A predicate no stored claim states in any reader's fan states none in a scoped one.
    ("src/vaelii/impl/inherit.clj", "claims-stored?"),
    # A nogood family keeps its candidate rows, a superset over every reader, where no
    # reader exists: at the store and removal choke points, at a replay's end and in a
    # sync.  It reads the unscoped closures there through the one map this builds, and
    # its reader half is handed none.
    ("src/vaelii/impl/decide.clj", "unscoped-closures"),
    # The argument holds' candidates are a superset over every reader, each decided
    # again from its own context (`checks/argument-conviction`).
    ("src/vaelii/impl/checks.clj", "constrained-functor"),
    ("src/vaelii/impl/checks.clj", "constrained-functors"),
    ("src/vaelii/impl/checks.clj", "declared-functor"),
    ("src/vaelii/impl/checks.clj", "declaration-candidates"),
    ("src/vaelii/impl/checks.clj", "value-kind-moved?"),
    ("src/vaelii/impl/checks.clj", "lattice-candidates"),
    ("src/vaelii/impl/checks.clj", "declarations-below"),
    ("src/vaelii/impl/checks.clj", "end-candidates"),
    ("src/vaelii/impl/checks.clj", "definition-candidates"),
    ("src/vaelii/impl/checks.clj", "refresh-argument-holds!"),
    ("src/vaelii/impl/checks.clj", "members-below"),
    ("src/vaelii/impl/checks.clj", "type-level-rules"),
    # A rule's variable constraints and their separations read over every reader, a
    # superset: a rule it clears is convicted at no context, and one it does not clear
    # is decided again from its own (`checks/rule-conviction`).
    ("src/vaelii/impl/checks.clj", "declared-positions-global"),
    ("src/vaelii/impl/checks.clj", "clash-possible?"),
    # The predicates a declaration names are a superset over every reader, each stored
    # declaration then read for belief (`jtms/in?`): a relation's length is read the same
    # at every context, and a relation-kind membership reads the declaring contexts below
    # its own.
    ("src/vaelii/impl/checks.clj", "stranding-conflict"),
    ("src/vaelii/impl/checks.clj", "relation-kind-conflict"),
    # The arity length entries are a superset over every reader, kept where no reader
    # exists, as the candidate rows they serve are (`decide/unscoped-closures`).
    ("src/vaelii/impl/decide/arity.clj", "evict-below!"),
    ("src/vaelii/impl/decide/arity.clj", "lengths-of"),
    # A metatype route's class membership is stored in CxUniverse and reads the edges
    # in every context, as a relation's length does.
    ("src/vaelii/impl/decide/arity.clj", "reaches-class?"),
    ("src/vaelii/impl/decide/arity.clj", "class-paths"),
    # A membership nogood's routes read every active edge, and a climb they drop holds at
    # every reader.
    ("src/vaelii/impl/decide/membership.clj", "membership-routes"),
    ("src/vaelii/impl/chain.clj", "resync-arity-classes!"),
    # The functors whose length a moved edge or binding can have moved, and the arity
    # pairs stored in CxUniverse, are read over every edge, as a relation's length is.
    ("src/vaelii/impl/decide/arity.clj", "at-or-below"),
    ("src/vaelii/impl/decide/arity.clj", "moved-below"),
    ("src/vaelii/impl/decide/arity.clj", "below-lengths"),
    ("src/vaelii/impl/decide/arity.clj", "pair-sets"),
    ("src/vaelii/impl/decide/arity.clj", "bound-up"),
    # A relation's length is read the same at every context: the predicates above a
    # functor are its unscoped closure cut to the bound predicates.
    ("src/vaelii/impl/decide/arity.clj", "bound-above"),
    # A metatype route a write not yet stored would extend is read over every edge, as
    # the class membership it derives is (`class-paths`).
    ("src/vaelii/impl/decide/arity.clj", "route-types"),
    ("src/vaelii/impl/discovery.clj", "preserving-moves"),
    # A `not_assertible` mark is forced decontextualized and forced monotonic: it is
    # stored in CxUniverse and no defeat moves it, so the KB-wide mark is every reader's.
    ("src/vaelii/impl/checks.clj", "forced-out?"),
    ("src/vaelii/impl/checks.clj", "force-stored!"),
    ("src/vaelii/impl/special.clj", "wff-problems"),
    ("src/vaelii/impl/decide/arity.clj", "refresh-shapes!"),
    ("src/vaelii/impl/nat_read.clj", "correspondence-value"),
    # An except or defeat hiding a `genlCx` supporter is read over the unscoped set, and
    # so is every read while no except reaches one (`exc/staged`): the scoped set is what
    # those excepts decide, so asking `context-up` there would recurse.  A reader with no
    # except stated in its unscoped set reads that set, which is then its scoped one.
    ("src/vaelii/impl/except.clj", "read-up"),
    ("src/vaelii/impl/except.clj", "reader-meets"),
    ("src/vaelii/impl/except.clj", "reader-frame"),
    ("src/vaelii/impl/except.clj", "forced-at"),
    # A pass keeps its reader frames while the KB-wide sets read here stand: each
    # context's frame reads a part of them.
    ("src/vaelii/impl/except.clj", "frame-inputs"),
    ("src/vaelii/impl/except.clj", "forced-reads?"),
    ("src/vaelii/impl/except.clj", "yielding-reads?"),
    # The declared forced-monotonic set's union over every reader, which the network computes and the
    # placement re-places from: a declaration's reach and the predicates declared.
    ("src/vaelii/impl/chain.clj", "declaration-reach"),
    ("src/vaelii/impl/checks.clj", "declared-firings"),
    ("src/vaelii/impl/decide.clj", "declarations"),
    ("src/vaelii/impl/decide.clj", "declared"),
    # A write report's exemption seeds: the memberships of every type under a symbol a
    # moved sentence names, a superset over every reader the report then reads scoped.
    ("src/vaelii/impl/settle.clj", "sentence-seeds"),
    # A report on the whole taxonomy, which has no vantage to read from: the census's
    # nil context; a kb-integrity sweep passes its audit context and reads scoped.
    ("src/vaelii/impl/integrity.clj", "taxonomy-reach"),
    # The clash reading's candidate fan. A rule pair is decided from a common descendant
    # of the two rules' contexts — a vantage belonging to neither — so fanning from
    # either would drop a pair the context that can see both would find, and the pair
    # itself is decided scoped.
    ("src/vaelii/impl/integrity.clj", "clash-partners"),
    # The context adjacency read where no reader exists: the settle's `genlCx` moves
    # (an active edge an except reaches, every reader's moves read from it), and the
    # candidate filter in front of a fact's declarations below it, each candidate then asked
    # from its placement.
    ("src/vaelii/impl/special.clj", "excepted-edges"),
    ("src/vaelii/impl/special.clj", "declarations-below"),
    #
    # A merge is stored for every reader, so its disjointness check reads every
    # declaration and edge the taxonomy holds (`term-edit/merge-problem`).
    ("src/vaelii/impl/kb.clj", "disjoint?"),
    # A KB-wide property: the read decides a stored key, a storage context or what the
    # store holds, which every reader shares.  The argument-order fold and the reified
    # spelling are stored once, and the read walk hides the spelling a reader's belief
    # rules out (docs/canonicalization.md); the storage context of a decontextualized
    # mark, a teardown, a merge's retargeting, the forced-monotonic set a stored sentex is
    # classed by.
    ("src/vaelii/core.clj", "rehome-forced-extent!"),
    ("src/vaelii/core.clj", "target-following-meta?"),
    ("src/vaelii/impl/special.clj", "storage-context"),
    ("src/vaelii/impl/checks.clj", "checked-sentence"),
    ("src/vaelii/impl/checks.clj", "stored-spelling"),
    ("src/vaelii/impl/decide.clj", "forced-monotonic?"),
    ("src/vaelii/impl/integrate.clj", "permuting?"),
    ("src/vaelii/impl/integrate.clj", "recanonicalizing-subject"),
    ("src/vaelii/impl/integrate.clj", "rows-a-mention-spells"),
    ("src/vaelii/impl/resolution.clj", "permuting-literal?"),
    ("src/vaelii/impl/nat_read.clj", "reifiable-function?"),
    ("src/vaelii/impl/quasiquote.clj", "ensure-quasiquote-functions"),
    ("src/vaelii/impl/resolution.clj", "opaque-fn"),
    ("src/vaelii/impl/resolution.clj", "mention-declarations"),
    ("src/vaelii/impl/resolution.clj", "store-marks"),
    ("src/vaelii/impl/resolution.clj", "meet-order"),
    # The meet rewrite reads the orders below a meet's order as `meet-order` reads them:
    # the trigger filter queues a superset, and the routes rest on stored facts.
    ("src/vaelii/impl/special.clj", "inclusion-fact?"),
    ("src/vaelii/impl/chain.clj", "below-routes"),
    ("src/vaelii/impl/nat_read.clj", "sorted-expression"),
    ("src/vaelii/impl/nat_read.clj", "permuting-marks"),
    ("src/vaelii/impl/nat.clj", "permuted-reifiable?"),
    ("src/vaelii/impl/integrate.clj", "commute-existing"),
    ("src/vaelii/impl/nat.clj", "permuted-reifiable-functions"),
    ("src/vaelii/impl/resolution.clj", "respell-walk"),
    ("src/vaelii/impl/resolution.clj", "formula-type?"),
    ("src/vaelii/impl/resolution.clj", "reference-positions"),
    ("src/vaelii/impl/nat.clj", "formula-declared-predicates"),
    ("src/vaelii/impl/nat.clj", "names-open-application?"),
    ("src/vaelii/impl/integrity.clj", "uncorresponded-units"),
    ("src/vaelii/impl/resolution.clj", "raw-match-with"),
    ("src/vaelii/impl/special.clj", "meta-target"),
    ("src/vaelii/impl/special.clj", "equality-wff-problems"),
    ("src/vaelii/impl/special.clj", "lifts-to-universe?"),
    ("src/vaelii/impl/special.clj", "eternal-witnesses"),
    # A candidate superset a later step narrows: a candidate filter in front of a scoped read, a
    # trigger or seed whose re-join reads the rule's own context, a nogood candidate row
    # kept where no reader exists and placed after (`decide/unscoped-closures`), a claim
    # or reifiable function a per-reader test admits, and the eternal types a slice's
    # scoped read of `eternal_predicate` narrows.
    ("src/vaelii/impl/chain.clj", "reified-fns"),
    ("src/vaelii/impl/special.clj", "eternal-types"),
    ("src/vaelii/impl/nat.clj", "queue-split-uses!"),
    ("src/vaelii/impl/resolution.clj", "declares-mention?"),
    ("src/vaelii/impl/resolution.clj", "fan-mention-probes"),
    ("src/vaelii/impl/resolution.clj", "permuting-functor-in?"),
    ("src/vaelii/impl/clashes.clj", "exposure-probes"),
    ("src/vaelii/impl/decide/membership.clj", "term-nogoods"),
    ("src/vaelii/impl/decide/membership.clj", "separation-tests"),
    ("src/vaelii/impl/decide/membership.clj", "cover-convicted-at?"),
    ("src/vaelii/impl/decide/related.clj", "contradicted-somewhere?"),
    ("src/vaelii/impl/decide/related.clj", "edge-routes"),
    ("src/vaelii/impl/decide/tuple.clj", "prop-marks"),
    ("src/vaelii/impl/decide/tuple.clj", "det-marks"),
    ("src/vaelii/impl/decide/tuple.clj", "note-converse!"),
    ("src/vaelii/impl/decide/tuple.clj", "marked-converses"),
    ("src/vaelii/impl/decide/tuple.clj", "convicting"),
    ("src/vaelii/impl/decide/tuple.clj", "under-marks"),
    ("src/vaelii/impl/inherit.clj", "asymmetric-supporters"),
    # `recover` and a `genlCx` move have no reader: the predicates a stored denial of a
    # preserved one can be on, counted in a context set and listed under a limit.
    ("src/vaelii/impl/inherit.clj", "deniable-in?"),
    ("src/vaelii/impl/inherit.clj", "contraries-in"),
    ("src/vaelii/impl/inherit.clj", "separated-types"),
    ("src/vaelii/impl/inherit.clj", "separation-moved"),
    ("src/vaelii/impl/inherit.clj", "separation-test"),
    ("src/vaelii/impl/inherit.clj", "stated-claims"),
    ("src/vaelii/impl/recheck.clj", "cross-argument-predicate?"),
    ("src/vaelii/impl/rules.clj", "closed-extent-declared?"),
    ("src/vaelii/impl/rules.clj", "separation-denial-predicates"),
    ("src/vaelii/impl/special.clj", "repost-separation-denial-rules"),
    ("src/vaelii/impl/special.clj", "licensing-functors"),
    ("src/vaelii/impl/special.clj", "transitive-seeds"),
    ("src/vaelii/impl/special.clj", "transitive-rule-seeds"),
    ("src/vaelii/impl/special.clj", "functional-mark-relevant?"),
    ("src/vaelii/impl/special.clj", "anti-symmetric-mark-relevant?"),
    ("src/vaelii/impl/special.clj", "offered-mark-over?"),
    #
    # Census reads (`tax/props`, `commuting-groups`, `mention-marks`)
    # outside an emptiness test.  The public census is the KB-wide reading.
    ("src/vaelii/core.clj", "props"),
    # A KB-wide property: the stored spelling, the forced-monotonic set, the rebuild of every stored
    # declaration, and whether an argument is a mention, which is a fact about the
    # sentence (`tax/mention-marks`).
    ("src/vaelii/impl/decide.clj", "forced-predicates"),
    ("src/vaelii/impl/kb.clj", "handle-cache-key"),
    ("src/vaelii/impl/resolution.clj", "spelling-opts"),
    ("src/vaelii/impl/resolution.clj", "matches-hierarchical-over"),
    ("src/vaelii/impl/special.clj", "permuting-marks"),
    ("src/vaelii/impl/quasiquote.clj", "any-quasiquote?"),
    ("src/vaelii/impl/resolution.clj", "representative-term"),
    ("src/vaelii/impl/resolution.clj", "displaced-terms-in"),
    ("src/vaelii/impl/resolution.clj", "retired-for?"),
    ("src/vaelii/impl/nat_read.clj", "reify-in"),
    ("src/vaelii/impl/named_application.clj", "used-spellings"),
    ("src/vaelii/impl/chain.clj", "applications-in"),
    ("src/vaelii/impl/nat.clj", "names-reifiable-nat?"),
    ("src/vaelii/impl/nat.clj", "formula-position-rules"),
    # A candidate superset a later step narrows: a trigger whose firing names the mark it
    # was read through, which the read walk hides per reader; a walk the prover filters
    # again at its context; nogood candidate rows; a per-reader filter.
    ("src/vaelii/impl/chain.clj", "mirrored-antecedent?"),
    ("src/vaelii/impl/chain.clj", "permuting-antecedent?"),
    ("src/vaelii/impl/chain.clj", "symmetric-mirror"),
    ("src/vaelii/impl/rules.clj", "commuting-components-of"),
    ("src/vaelii/impl/chain.clj", "transitive-antecedent?"),
    ("src/vaelii/impl/decide/tuple.clj", "self-tuples"),
    ("src/vaelii/impl/decide/tuple.clj", "self-tuples-in"),
    ("src/vaelii/impl/decide/tuple.clj", "converse-family"),
    ("src/vaelii/impl/decide/tuple.clj", "marks-family"),
    ("src/vaelii/impl/inherit.clj", "licensing-sets"),
    ("src/vaelii/impl/integrate.clj", "mark-witness"),
    ("src/vaelii/impl/nat_read.clj", "withheld-at"),
    ("src/vaelii/impl/nat_read.clj", "sorted-by-at"),
    ("src/vaelii/impl/chain.clj", "binding-readers"),
    ("src/vaelii/impl/special.clj", "reifiable-moves"),
    ("src/vaelii/impl/resolution.clj", "reified-reading"),
    ("src/vaelii/impl/resolution.clj", "constraining-predicates"),
    ("src/vaelii/impl/special.clj", "declaring-predicates"),
    ("src/vaelii/impl/integrity.clj", "declaring-contexts"),
    ("src/vaelii/impl/special.clj", "marked-roots"),
    # The re-join reads every context, so an edge's upper end is read through every edge.
    ("src/vaelii/impl/provers.clj", "support-answers-reading"),
    # The joint reading's candidate readers of a computed goal: a context holding a fact
    # its own readers cannot use is asked, and answers nothing.
    ("src/vaelii/impl/provers.clj", "adjacent-edge-contexts"),
    ("src/vaelii/impl/provers.clj", "prover-ingredient-contexts"),
    ("src/vaelii/impl/provers.clj", "relation-moved-answers"),
    ("src/vaelii/impl/provers.clj", "relation-membership?"),
}
E17_DEF = re.compile(r"\(def[\w-]*\s+(?:\^[^\s]+\s+)*([^\s\)]+)")
E17_TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|;[^\n]*|\\.[^\s,()\[\]{}]*|#_|#?[(\[{]|[)\]}]|[^\s,()\[\]{}";]+')


def e17_flat_calls(text):
    """`(line, top-level def, read)` for each context-free call of an `E17_FLAT` read in
    the Clojure source `text`.  A `#_` form is skipped, and a quote is read through."""
    stack, top, out, line, pos, skip = [], "?", [], 1, 0, 0
    for m in E17_TOKEN.finditer(text):
        tok = m.group(0)
        line += text.count("\n", pos, m.start())
        pos = m.start()
        if tok.startswith(";") or tok in ("'", "`", "~", "~@", "@", "#'", "^"):
            continue
        if tok == "#_":
            skip += 1
            continue
        if tok[-1] in "([{" and not tok.startswith('"'):
            if not stack:
                top = "?"
            stack.append([tok[-1], line, skip > 0 or (bool(stack) and stack[-1][2])])
            skip = max(skip - 1, 0)
            continue
        if tok in ")]}":
            form = stack.pop() if stack else None
            if form is None:
                continue
            kind, ln, dropped, *items = form
            if kind == "(" and items and not dropped and items[0] in E17_FLAT:
                at, mode = E17_FLAT[items[0]]
                args = items[1:]
                if mode == "census":
                    parent = stack[-1][3] if stack and len(stack[-1]) > 3 else None
                    free = parent not in E17_PRESENCE_TESTS
                else:
                    ctx = args[at] if len(args) > at else None
                    free = ctx == "nil" or (isinstance(ctx, str) and ctx.startswith("?"))
                    if mode == "optional" and len(args) == at:
                        free = True
                if free:
                    out.append((ln, top, items[0]))
            if stack:
                stack[-1].append(None)
            continue
        if skip:
            skip -= 1
            continue
        tok = tok.lstrip("'")
        if not stack:
            continue
        if (len(stack) == 1 and top == "?" and stack[0][0] == "(" and len(stack[0]) > 3
                and str(stack[0][3]).startswith("def") and not tok.startswith(("^", '"'))):
            top = tok
        stack[-1].append(tok)
    return out


# The check's own fixture: a reader of the flat caches that drops its context is found
# whether the arity is short, the context is nil or a `?var`, or the context is
# required, and a census read outside an emptiness test is found; one that passes a
# context, a census under `seq`, a `#_` form and a docstring are not.
E17_FIXTURE = '''(ns f)
(defn a [t p] (tax/has-prop? t :transitive p))
(defn b [t p c] (tax/has-prop? t :transitive p c) "(tax/inverse-of t p)")
(defn c [t p] (tax/inverse-of t p nil) #_(tax/disjoint? t p p))
(defn d [t p] (tax/covers-over t p '?ctx) (tax/separation-test t p c))
(defn e [k a] (kb/disjoint? k a a))
(defn f [t p] (seq (tax/props t :symmetric)) (contains? (tax/props t :symmetric) p))'''
if [(t, r) for _, t, r in e17_flat_calls(E17_FIXTURE)] != [
        ("a", "tax/has-prop?"), ("c", "tax/inverse-of"), ("d", "tax/covers-over"),
        ("e", "kb/disjoint?"), ("f", "tax/props")]:
    flag("E17", pjoin(ROOT, "scripts", "check-doc-drift.py"), "e17-fixture",
         "E17's own fixture no longer reads as it should: `e17_flat_calls` misses or "
         "invents a context-free flat-cache call")

E17_SEEN = set()
for path in clj_files():
    rel = prel(path, ROOT)
    enclosing = "?"
    for i, line in enumerate(open(path, errors="replace"), 1):
        if line.startswith("(def"):
            m = E17_DEF.match(line)
            enclosing = m.group(1) if m else "?"
        m = E17_GLOBAL.search(E16_BACKTICKED.sub("", line))
        if not m:
            continue
        if (rel, enclosing) in E17_ALLOW:
            E17_SEEN.add((rel, enclosing))
            continue
        flag("E17", path, f"tax/{m.group(1)}",
             f"{rel}:{i} `{enclosing}` calls `tax/{m.group(1)}` — an unscoped taxonomy "
             f"read outside the allowlist. A read sees what its context sees (README.md, "
             f"context scoping), and on a KB where no edge is context-restricted the "
             f"global and the scoped answer are the same object — so a caller that "
             f"meant to scope and did not is right until it is not. Pass the context "
             f"(`tax/{m.group(1).replace('-global', '')}`), or add `{enclosing}` to "
             f"E17_ALLOW and say in its docstring why it must not be scoped")
    if rel == "src/vaelii/impl/taxonomy.clj":
        continue
    for i, enclosing, read in e17_flat_calls(open(path, errors="replace").read()):
        if (rel, enclosing) in E17_ALLOW:
            E17_SEEN.add((rel, enclosing))
            continue
        flag("E17", path, read,
             f"{rel}:{i} `{enclosing}` calls `{read}` with no context — the flat-cache "
             f"read of every declaration the cache holds, one a defeat or an except "
             f"hides from every reader included. Pass the reader's context, or add "
             f"`{enclosing}` to E17_ALLOW and say in its docstring why it reads the "
             f"KB-wide answer")

for rel, enclosing in sorted(E17_ALLOW - E17_SEEN):
    flag("E17", pjoin(ROOT, rel), f"{rel}:{enclosing}",
         f"E17_ALLOW names `{enclosing}` in {rel}, which makes no unscoped taxonomy "
         f"read: drop the entry, so the allowlist names only the callers with a reason")

# ── E24: a read of the IN label has a stated reason ────────────────────────────
# `jtms/in?` is support, and a placed `defeat` moves no label, so a reader that filters
# on the label alone counts a defeated record.  The label reads are `E24_READS`:
# `jtms/in?`, `jtms/in-datums`, `jtms/defeat-class` (nil when OUT), the `Tms` protocol's
# `-believed?`, `-believed` and `-defeat-class`, `reads/in-…` and `res/rule-believed?`.
# Each definition reading one is listed under the reason the label answers its question,
# with `:n` after the name when it reads n times.
# The withdrawal reading (`exc/withdrawn-fn` and its own-context forms) is listed the same
# way: it applies the placed defeats and no except.  A definition answering belief asks
# `res/believed-at?` or `exc/believed-own?` instead.
# The check reads the named calls alone, under any alias or `:refer` the `ns` form
# gives and fully qualified.  It skips a protocol method's name where a type implements
# it.  A label reached through `jtms/raw-in?`, `jtms/network-in?` or a bound var passes it.
E24_READS = {"vaelii.impl.jtms": ("jtms", ("in?", "in-datums", "defeat-class")),
             "vaelii.impl.jtms-protocol": ("jtms-protocol", ("-believed?", "-believed", "-defeat-class")),
             "vaelii.impl.reads": ("reads", ("in-with-functor", "in-with-args")),
             "vaelii.impl.resolution": ("res", ("rule-believed?",)),
             "vaelii.impl.except": ("exc", ("withdrawn-fn", "own-withdrawn-fn", "unwithdrawn-own?"))}
E24_REQUIRE = re.compile(r"\[(vaelii\.impl\.(?:jtms-protocol|jtms|reads|resolution|except))\s+:as\s+([^\s\]]+)")
E24_REFER = re.compile(r"\[(vaelii\.impl\.(?:jtms-protocol|jtms|reads|resolution|except))\s[^\[\]]*:refer\s+\[([^\]]*)\]")
E24_TYPES = ("defrecord", "deftype", "extend-type", "extend-protocol")
E24_ALLOW = {
    "computes belief or visibility, and the label is where both start": {
        "core": "belief-status:2 believed-fn believed? why-not-handle:2",
        "impl/checks": "believed-reader",
        "impl/except": """
            believed-own? conflict-in-force?:2 defeat-hidden-fn
            except-closure-hidden-fn exception-states forced-reads? forced-state
            frame-watch frames-hold? guard-in-force? in-force? verdict-reader""",
        "impl/resolution": "believed-at? supporter-unhidden?",
    },
    "narrows by the label, and applies belief or visibility here, in the read it filters, or in its caller": {
        "core": "covers-of",
        "impl/chain": """
            computed-withdrawn? mention-guard-placements
            mention-unread? probed-only? rule-firing-report separation-exempted?:2
            typed-antecedent-unadmitted?""",
        "impl/checks": """
            length-declaration-conflict membership-handles-led
            relation-kind-conflict""",
        "impl/clashes": "believed-xf clash-grounds",
        "impl/decide/arity": "declared-length",
        "impl/decide/tuple": "same-class-at?",
        "impl/defining": "definition-evidence*",
        "impl/inherit": "believed-matches:2 general-supporters indexed-matches stated-claims",
        "impl/integrity": """
            decided-property? handle-records stated-grounds stated-membership?
            stated-pairs stated-records visible-orthogonals""",
        "impl/asp/label": "local-analysis:2",
        "impl/asp/solve_context": "program-rules",
        "impl/provers": "candidate-rules membership-route nonempty-witness",
        "impl/qcn_kb": "refuted-pairs",
        "impl/resolution": """
            declared-by held-everywhere? hinting match-one matches-hierarchical-over
            type-memberships visible-declarations""",
        "impl/rete": "match-one-via-alpha",
        "impl/special": "held-mint?",
    },
    "maintains the network or what is stored from it, which follow support: a reader filters what it derives": {
        "core": "forward-chain",
        "impl/chain": """
            arrival-admit delta-facts drop-outranked-firings! fire-rule-over-pairs fire-rules-for:3
            guard-owed? inheritance-withdrawn? key-supporters lazy-antecedent-rules mentioned-applications
            place-fact-conclusion process-datum reask! reask-raised! refusal-live?
            reified-plan rejoin-in-full rejoin-lazy-readers-over-types
            rejoin-qualitative rerecord-refusals! stale-closure-rejoins sync-value!
            declared-members descent-placements:2 firing-class place-justified-with:2
            solve-closure subsumption-support:2 sync-arity-classes!""",
        "impl/checks": "declared-firings stored-rule-node:2 stratification-graph-current?",
        "impl/clashes": "placed-verdicts",
        "impl/context_nat": "reconcile-edge-move",
        "impl/discovery": """
            discover-inherited! entry-live?:2 entry-nogoods:2 preserving-entries
            preserving-moves:2""",
        "impl/inherit": "licensing-sets",
        "impl/integrate": "witness-among",
        "impl/nat": """
            collision-merges formula-rows formula-rows-joined hold-on! minted-applications
            orphans-in-cycle own-reading:2 region-from support-maps""",
        "impl/network_regions": "defeat-readers placement",
        "impl/recovery": "recover-from-records",
        "impl/resolution": "rule-believed?",
        "impl/settle": """
            defeat-moves:2 departed-handles idle-conditions lost-derivation-seeds
            reask-seeds:2 rechain-exception-rules rechain-seeds settle-finish:2
            stratified-seeds""",
        "impl/special": """
            believed-again-sweeps believed-facts-with-functors believed-restatements
            class-moved-merges:4 copy-witnesses:2
            departed-context-edge-mints departed-edge-seeds:2
            drain-except-moves!:2 drop-replaced-routes! drop-unread-lifts!
            edges-subsumption-seeds entail-arg-type eternal-witnesses
            hold-type-mints! migrate-handle-metas moved-edges
            negative-subsumption-seeds note-relabelled-correspondences!
            rebuild-taxonomy recheck-route-gains!:2 reconcile-belief-change
            release-withheld! revealed-entailments seed-floor seeds-in:2
            transitive-left-ends""",
    },
    "tracks what a placed defeat moves with no relabel, which the withdrawal reading reads; an except reaches a firing through the network's relabel": {
        "impl/context_nat": """
            arg-genlcx-declarations context-nat-entry drop-departed!:2 reconcile-moves*
            reconcile-pair:2 subrelation-declarations unbroken-routes""",
        "impl/except": "unwithdrawn-own?",
        "impl/settle": "pass-reading:3 withdrawal-moves:2",
        "impl/special": "lost-descended-derivations ordered-both-ways",
    },
    "reads a level below level 4, which applies the placed defeats and leaves the excepts to level 4 (docs/levels.md)": {
        "impl/levels": "level-2 level-3",
    },
    "answers with no reader from the caches, declarations or identity maps that read support": {
        "impl/named_application": "map-row?",
        "impl/nat_read": "map-rows",
        "impl/provers": "believed-sentexes-with",
        "impl/reads": "in-with-args in-with-functor",
        "impl/resolution": """
            formula-position? mention-declarations minted-expression
            reference-positions""",
        "impl/rewrite_query": "primitive-mark-evidence reading-evidence",
    },
    "reads records no denial defeats: forced-monotonic declarations and asserted rules": {
        "impl/checks": "mark-handles",
        "impl/decide/arity": "class-route-ok?:2 held-bindings",
        "impl/except": "excepted-rule?",
        "impl/integrity": "contrary-rule? macro-candidate?",
        "impl/provers": "rule-exception-entries",
    },
    "reads the `genl` route a length is inherited along, which a defeat or an except of an edge leaves bound (docs/taxonomy.md)": {
        "impl/decide/arity": "broken-binding",
    },
    "reads a solve's assumptions and artifacts, where an IN record is kept": {
        "impl/asp/label": "local-labeling",
        "impl/asp/solve_context": "believed-extent? class-blocked clear-context!",
    },
    "weighs the defeat class of an IN record, which a verdict, a priority, a strength test or a report reads and belief does not carry": {
        "core": "defeat-class",
        "impl/checks": "antitransitivity-problems",
        "impl/clashes": "clash-report inert-reports report-of",
        "impl/decide": "holding-class",
        "impl/decide/arity": "monotonic-members",
        "impl/decide/tuple": "monotonic-member? reading-class",
        "impl/discovery": "member-priority preserving-entry:2",
        "impl/except": "support-read verdict-at verdict-at-reader",
        "impl/inherit": "defeat-classes extent-index strongest-per-tuple",
        "impl/kb": "reach-strength",
        "impl/qcn_kb": "CalculusProver.solve-with-support asserted-pairs",
    },
    "defines the label and the defeat class the other entries read": {
        "impl/jtms": "defeat-class in-datums in? justification-confers:3 network-in? raw-in?:2",
    },
}
E24_LISTED = {(f"src/vaelii/{f}.clj", d.partition(":")[0]): int(d.partition(":")[2] or 1)
              for files in E24_ALLOW.values() for f, defs in files.items() for d in defs.split()}


def e24_read_names(text):
    """`{token: read}`: each `E24_READS` var as `text` can spell it, under its
    namespace's conventional alias, the alias the `ns` form gives, and fully qualified."""
    aliases = {}
    for nsn, alias in E24_REQUIRE.findall(text):
        aliases.setdefault(nsn, set()).add(alias)
    referred = {(nsn, v) for nsn, vs in E24_REFER.findall(text) for v in vs.split()}
    return {**{f"{q}/{v}": f"{short}/{v}"
               for nsn, (short, names) in E24_READS.items()
               for q in {nsn, short} | aliases.get(nsn, set()) for v in names},
            **{v: f"{short}/{v}" for nsn, (short, names) in E24_READS.items()
               for v in names if (nsn, v) in referred}}


def e24_definition(stack):
    """The definition the innermost form of `stack` is inside: a top-level `def…` form's
    name, one inside a top-level `do` by its own name, a `defmethod` with its dispatch
    value, and a method of an `E24_TYPES` form as `Type.method`."""
    top = stack[0] if stack else {}
    if top.get("head") == "do" and len(stack) > 1 and stack[1].get("name"):
        return stack[1]["name"]
    name = top.get("name") or "?"
    if top.get("head") in E24_TYPES and len(stack) > 1 and stack[1].get("head"):
        return f"{name}.{stack[1]['head']}"
    return name


def e24_label_reads(text):
    """`(line, definition, read)` for each label read in the Clojure source `text`
    (`e24_definition`), one in a string, a comment or a `#_` form aside."""
    reads, out, stack, line, pos = e24_read_names(text), [], [], 1, 0
    skip, skip_next = None, False
    for m in E17_TOKEN.finditer(text):
        line += text.count("\n", pos, m.start())
        pos, tok = m.start(), m.group(0)
        if tok[0] in ';"':
            continue
        opens = tok[-1] in "([{" and not tok.startswith("\\")
        if skip_next:
            skip_next = False
            if opens:
                skip = len(stack)
                stack.append({})
            continue
        if tok == "#_":
            skip_next = True
        elif opens:
            stack.append({"head": None, "n": 0, "name": None, "list": tok.endswith("(")})
        elif tok in ")]}":
            if stack:
                stack.pop()
                if skip == len(stack):
                    skip = None
                elif stack and skip is None and not stack[-1].pop("meta", False):
                    stack[-1]["n"] += 1
        elif skip is None:
            if stack and tok == "^":
                stack[-1]["meta"] = True
            elif stack and not tok.startswith(("^", "#")):
                f = stack[-1]
                f["n"] += 1
                if f["list"] and f["n"] == 1:
                    f["head"] = tok
                elif f["n"] == 2 and (f["head"] or "").startswith("def"):
                    f["name"] = tok
                elif f["n"] == 3 and f["head"] == "defmethod":
                    f["name"] = f"{f['name']} {tok}"
            method = (len(stack) > 1 and stack[-1]["n"] == 1
                      and stack[-2].get("head") in E24_TYPES + ("reify",))
            if (tok.lstrip("#'`~@") in reads and not method
                    and stack and stack[0].get("head") != "ns"):
                out.append((line, e24_definition(stack), reads[tok.lstrip("#'`~@")]))
    return out


E24_FIXTURE = '''(ns f (:require [vaelii.impl.jtms :as tms]
                     [vaelii.impl.jtms-protocol :refer [Tms -believed?]]))
(defn- a [t h] "(jtms/in? t h)" (jtms/in? t h))
(defn b [t] ; (jtms/in? t 1)
  (exc/believed-own? t 1) #_(jtms/in? t 1))
(def ^:private c #(reads/in-with-args % 'p {}))
(defn ^long d [t] (tms/in-datums t) (vaelii.impl.resolution/rule-believed? t 1))
(defmethod e :x [t] (jtms/in? t 2))
(defrecord F [] P (g [_ t] (jtms/in? t 3)))
(def ^{:doc "x"} i (jtms/in? 5 6))
(do (defn h [t] (jtms/in? t 4)))
(deftype G [] Tms (-believed? [_ d] d))
(defn k [t] (-believed? t 7) (tms/defeat-class t 8))'''
if [(d, r) for _, d, r in e24_label_reads(E24_FIXTURE)] != [
        ("a", "jtms/in?"), ("c", "reads/in-with-args"), ("d", "jtms/in-datums"),
        ("d", "res/rule-believed?"), ("e :x", "jtms/in?"), ("F.g", "jtms/in?"),
        ("i", "jtms/in?"), ("h", "jtms/in?"), ("k", "jtms-protocol/-believed?"),
        ("k", "jtms/defeat-class")]:
    flag("E24", pjoin(ROOT, "scripts", "check-doc-drift.py"), "e24-fixture",
         "E24's own fixture no longer reads as it should: `e24_label_reads` misses or "
         "invents a label read")

E24_SEEN = {}
for path in clj_files():
    rel = prel(path, ROOT)
    if not rel.startswith("src/"):
        continue
    for i, enclosing, read in e24_label_reads(open(path, errors="replace").read()):
        E24_SEEN[(rel, enclosing)] = E24_SEEN.get((rel, enclosing), 0) + 1
        if (rel, enclosing) in E24_LISTED:
            continue
        flag("E24", path, read,
             f"{rel}:{i} `{enclosing}` reads `{read}`, which is not belief: it keeps a "
             f"record a defeat or an except removes. A read answering belief asks "
             f"`res/believed-at?` or `exc/believed-own?`. Where support or withdrawal is "
             f"the question, add `{enclosing}` to E24_ALLOW under the reason")

for (rel, enclosing), n in sorted(E24_LISTED.items()):
    seen = E24_SEEN.get((rel, enclosing), 0)
    if not seen:
        flag("E24", pjoin(ROOT, rel), f"{rel}:{enclosing}",
             f"E24_ALLOW names `{enclosing}` in {rel}, which reads no label: drop the entry")
    elif seen != n:
        flag("E24", pjoin(ROOT, rel), f"{rel}:{enclosing}",
             f"E24_ALLOW lists {n} label read(s) in `{enclosing}` ({rel}), which makes "
             f"{seen}: check that each has the entry's reason, then write `{enclosing}:{seen}`")

# ── E18: the namespace map accounts for every file under src/ ──────────────
# docs/namespaces.md is the file map, and it makes a countable claim: the glossed
# table covers N of the M namespaces under src/, and the "Not glossed above" block
# names the rest. A map that is one arithmetic sentence away from being wrong is a
# map a reader stops trusting the moment they find the file it forgot — and the
# forgetting is silent, because a new namespace changes nothing that any other check
# reads.
#
# So the two lists are checked against the filesystem instead. Every `.clj` under
# src/ must appear either as a glossed row (in a fence whose header line is
# `src/vaelii/…`, the path relative to that header) or by name in the closing block,
# and a name in either list must still be a file. The count in the prose is checked
# against the same two sets, so it cannot be updated to a number nobody measured.
E18_DOC = pjoin(ROOT, "docs", "namespaces.md")
E18_COUNT = re.compile(r"The map covers (\d+) of the (\d+) namespaces under `src/`")


def e18_expand(token):
    """`host/io/{a,b}.clj` -> the names it stands for; anything else, itself."""
    m = re.match(r"^(.*?)\{([^}]*)\}(.*)$", token)
    if not m:
        return [token]
    pre, inner, post = m.groups()
    return [n for part in inner.split(",") for n in e18_expand(pre + part.strip() + post)]


def e18_lists(text):
    """(glossed, by_name): the two file lists docs/namespaces.md holds, as paths under
    src/vaelii/. Brace groups are joined first — the koinii ones wrap."""
    glossed, by_name, header, fenced = set(), set(), None, False
    joined = re.sub(r"\{[^}]*\}", lambda m: re.sub(r"\s+", "", m.group(0)), text)
    for line in joined.split("\n"):
        if FENCE.match(line):
            fenced = not fenced
            header = None
            continue
        if not fenced or not line.strip():
            continue
        if line.strip().endswith("/") and not line.startswith(" "):
            header = line.strip()
            continue
        if header is None:
            for token in re.findall(r"[\w./{},-]*\.clj", line):
                by_name.update(e18_expand(token))
        elif header.startswith("src/vaelii/"):
            m = re.match(r"^\s+([\w./-]+\.clj)\s", line)
            if m:
                glossed.add(header[len("src/vaelii/"):] + m.group(1))
    return glossed, by_name


if os.path.exists(E18_DOC):
    e18_text = open(E18_DOC, errors="replace").read()
    e18_glossed, e18_named = e18_lists(e18_text)
    e18_actual = {prel(p, pjoin(SRC, "vaelii")) for p in clj_files()}
    for ns in sorted(e18_actual - e18_glossed - e18_named):
        flag("E18", E18_DOC, ns,
             f"src/vaelii/{ns} is in neither list in docs/namespaces.md — give it a "
             f"glossed row in the file map, or name it in the \"Not glossed above\" "
             f"block, and move the count in that section's first sentence to match")
    for ns in sorted((e18_glossed | e18_named) - e18_actual):
        flag("E18", E18_DOC, ns,
             f"docs/namespaces.md lists `{ns}`, which is no longer under src/vaelii/ — "
             f"drop the row and move the count in \"Not glossed above\" to match")
    e18_m = E18_COUNT.search(e18_text)
    if not e18_m:
        flag("E18", E18_DOC, "namespaces-count",
             "docs/namespaces.md no longer states \"The map covers N of the M "
             "namespaces under `src/`\" — that sentence is what this check counts "
             "against, so keep its wording")
    elif (int(e18_m.group(1)), int(e18_m.group(2))) != (len(e18_glossed), len(e18_actual)):
        flag("E18", E18_DOC, "namespaces-count",
             f"docs/namespaces.md says the map covers {e18_m.group(1)} of "
             f"{e18_m.group(2)} namespaces under src/; it covers "
             f"{len(e18_glossed)} of {len(e18_actual)}")

for e in errors:
    print(e)
for w in warnings:
    print(w)

# Dead allowlist entries: tokens that suppressed nothing this run, so the doc
# reference they excused is gone or the checker stopped flagging it.
dead = sorted(allow - allow_used.keys())
if dead:
    print(f"\n{len(dead)} dead allowlist entr"
          f"{'y' if len(dead) == 1 else 'ies'} (matched nothing this run) — "
          f"prune from scripts/check-doc-drift-allowlist.txt:")
    for tok in dead:
        print(f"  - {tok}")
# An entry excusing a finding only in the gitignored agent files matches nothing in a
# clone, so it would fail there and pass here.  Fix the agent file's text instead.
agent_only = sorted(t for t, docs in allow_used.items()
                    if all(AGENT_FILE.search(d) for d in docs))
if agent_only:
    print(f"\n{len(agent_only)} allowlist entr"
          f"{'y' if len(agent_only) == 1 else 'ies'} matching only CLAUDE.md or .claude/, "
          f"which a clone lacks — fix the text there and prune the entry:")
    for tok in agent_only:
        print(f"  - {tok}: {', '.join(sorted(allow_used[tok]))}")

# scripts/lint.sh reads `across K docs` off the verdict line, so that phrase stays on
# one line; the extras get a line above it.
print(f"\nThe link, archaeology and s-expression checks also read "
      f"{sum(1 for _ in extra_md_files())} files beside docs/.")
print(f"{len(errors)} E-class, {len(warnings)} W-class findings "
      f"across {sum(1 for _ in md_files())} docs.")
sys.exit(1 if errors or warnings or dead or agent_only else 0)
