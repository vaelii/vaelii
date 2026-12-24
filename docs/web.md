# Web browser

- **Covers:** what each browser route shows — terms, sentexes, justifications, proof
  trees, the prover registry — how the editor and the assert form write through
  `edit!`, and the registry a library adds routes and panels through.
- **Not here:** which KB sources exist and how one loads or switches →
  [catalog.md](catalog.md).
- **Assumes:** sentex, context, handle, justification → [glossary.md](glossary.md).

`vaelii.browser.web`. A small [reitit](https://github.com/metosin/reitit)-ring browser for
inspecting a KB. The browser is an application over the public API: the namespaces under
`src/vaelii/browser/` require no `vaelii.impl` namespace, and
`public_api_test/browser-reaches-into-no-impl` fails on one. Run it with `lein run -m vaelii.web` (serves a starter-loaded KB
on `http://127.0.0.1:3000`).

```
lein run -m vaelii.web                            # loopback, a fresh starter KB
lein run -m vaelii.web --port 8080
VAELII_API_TOKEN=… lein run -m vaelii.web --listen 0.0.0.0   # off-machine (opt-in, and required)
lein run -m vaelii.web --attach HOST PORT [WEBPORT]

lein browser                                           # ...or a REPL with it running in it
VAELII_WEB_PORT=3010 lein browser
VAELII_WEB_PORT=3010 lein run -m vaelii.web            # the variable moves either one

scripts/start-vaelii-dev.sh [KB-DIR]                   # lein browser headless, profiler on :4000
scripts/start-vaelii.sh [KB-DIR] [--port N]            # the browser alone
scripts/start-vaelii-server.sh [KB-DIR] [PORT]         # the daemon, token required, no dev profile
```

**`VAELII_KB_DIR` names a KB directory to load at startup.** The browser opens on the
starter, loads the directory as a catalog job with belief recovered (`catalog/load-dir`),
and makes it the active KB when the load finishes; `/kbs` shows the progress until then.
A store is opened with `open-kb`'s default, `:recover? :trust`, so a store whose
reasoning image an earlier engine build wrote is active, and writable, once that image is
installed; the running build's code moves belief wherever a settle reaches, and no rebuild
runs (docs/storage.md, "Trusting an image") — the KB is browsable in seconds however often
the engine changes. `lein cli upgrade` is how a store gets belief this build derived in full.
The directory is classified as discovery classifies one, so a store, a dump and a corpus
all load. A path holding no KB is logged and the browser stays on the starter.
`start-vaelii.sh` and `start-vaelii-dev.sh` set it to their `KB-DIR` argument;
`start-vaelii-server.sh` passes its `KB-DIR` to `vaelii.serve` as a command-line argument
and sets no variable. All three default `KB-DIR` to `checkouts/kb` beside the checkout,
and set the heap from `VAELII_HEAP` (default half of physical memory, up to `31g`).

### The starter dump

A starter KB with no durable store restores from an export dump instead of asserting it:
`fresh-starter-kb!` and the catalog's `:starter` source hand the directory to
`starter/load-through-dump`, so `lein run -m vaelii.web`, `/kbs` and `lein browser`
restore on a later start. `starter/dump-root` answers the directory: the
`vaelii.starter.dump` system property when set, else `~/.vaelii/starter-dump`; the
`:browser` profile sets the property to `target/starter-dump`. A KB with a durable store
loads in full.
`lein cli run` restores a run file's base through the same fn ([operations.md](operations.md#run-files)).

The dump's directory name joins everything that decides what a load stores: the source
identity's digest ([storage.md](storage.md#the-source-identity)), a hash of the loader
namespaces outside that digest's walk, a hash of the starter's files, and the readings of
`VAELII_ASSERTIVE_ARG_TYPES` and `VAELII_PRUNE_SUBSUMED_MINTS`. An engine change that moves
the digest misses, the start loads the starter in full, and that KB replaces the older dump.
A dump the import refuses is deleted and the starter loads. A KB built by a JVM whose source
or shipped KB files changed after it started is written nowhere, since its code and the name
read from the files describe different engines.

`starter_copy_test` holds the restored KB equal to the loaded one on sentences, contexts,
truth, strength, belief, justifications and the taxonomy closures. On 2026-10-31, on a box at
load 50, a cold JVM imported the 5,120-sentex dump in 0.84 s, the name took 2.1 s, and the
load it replaces took 40 to 55 s.

`VAELII_WEB_PORT` is the default rather than an override: an explicit `--port` wins. Three
sources are read in order — the variable, the `vaelii.web.port` system property (what a
test sets, a JVM being unable to change its own environment), then 3000 — and a value that
does not parse is logged at `:warn` and falls through to the next one rather than refusing
to start ([operations.md](operations.md) tabulates both).

`--listen` and `--attach` are independent axes: `--listen` says who may reach the
browser, `--attach` says whose KB it shows. The startup log names the network interface it
took.

**`--listen` naming a non-loopback address requires `VAELII_API_TOKEN`.** Without one the
browser prints a line and exits **2** before it opens a KB; with one, every request to
that bind carries `Authorization: Bearer <token>` or is answered 401. The routes on the
other side are why: `/edit` writes belief, and `/kbs/export`, `/kbs/load` and `/op :export`
write the host filesystem, at a path the request names only when `VAELII_REQUEST_PATHS` is on. The **loopback** default is unchanged — no
token, no header, no 401 — and the daemon holds the identical rule through the identical
fn ([operations.md](operations.md)).
[why a refusal rather than a warning](defenses.md#what-a-server-binds-decides-what-it-requires)

**The browser also answers the daemon protocol**, `GET /health` and `POST /op`, over its
active KB. A native client such as the vaelii-apple apps connects to
`http://127.0.0.1:3000` with the same requests it sends `vaelii.serve`, and its writes
take this process's `write-monitor` like the browser's own write routes
([operations.md](operations.md), "The browser serves the protocol too"). Two ops are the
browser's own, `:kbs` (the catalog) and `:jobs` (the job registry), and they answer while
a load holds the active KB and every other op is refused, so a program watches the
browser here rather than scraping its pages:

```sh
curl -s -H 'content-type: application/edn' -d '{:op :kbs}' 127.0.0.1:3000/op
curl -s -H 'content-type: application/edn' -d '{:op :sentex-count}' 127.0.0.1:3000/op
```

### Working on it: `lein browser`

`lein run` gives you a page and no way in. **`lein browser`** is `lein repl` with the
browser already running: a prompt, a page, and a **reload channel** —
`(require 'vaelii.browser.web :reload)` at the prompt, or over nREPL through `.nrepl-port`,
reaches the running server. **`scripts/start-vaelii-dev.sh`** adds hot reload: **edit any
source file and refresh**, and the next request serves the new code with no REPL step at
all. The script is the only thing that turns hot reload on — it sets `VAELII_DEV=1` for
`lein browser` — and `start` and `-main` never reload.

That last part is the whole reason the command exists, because the failure it avoids is
silent. **A ring handler is a value, and Jetty holds the one it was started with**, so a
reload can redefine every var on the page and change nothing about what is served — the
namespace reloads, the page does not, and there is nothing to see. `lein browser` serves
through `reloading-handler`, which reads `#'app` per request: a reload gives the
var a new function object, an identity check misses once, the routes are rebuilt, and
every request after that is the new code. What reloads the namespace **from disk** in the
first place is `vaelii.browser.reload` (`hot-reloading`), layered over that handler when
`VAELII_DEV` is set: before each request it reloads the changed files under `src`,
together with every loaded namespace that requires one of them, transitively, in
dependency order. A plain file edit reaches the running server with no REPL, and an
engine edit does too. While a job runs, no request reloads anything; the first request
after the last job settles reloads every edit made meanwhile. A job holds values built by
the code it started with, and a reload mid-job runs redefined fns over them: a progress
reporter built before an edit to its record lacks the field the reloaded fns read.
An edit to a shipped KB file under `resources/kb/upper/` or `resources/kb/middle/` is
synced into every loaded KB by a job the next request submits, and a write to the starter
is written back into those files (`kb-file-syncing`;
[catalog.md](catalog.md#a-loaded-kb-states-this-engines-shipped-contexts)).

**A KB loaded before an engine edit keeps answering after the reload.** Re-evaluating a
`defprotocol` defines a new interface and empties the protocol's extension map, and
re-evaluating a `defrecord`, `deftype` or `definterface` defines a new class. A reload that
reached them would leave the loaded KB's stores, records and belief network instances of
classes the reloaded code no longer recognizes. So the reloader loads a changed file form
by form and **leaves out every form whose protocol or class already exists**; everything
else in the file is evaluated. A record keeps its methods inline — protocol dispatch on it
is a direct interface call, which the engine's hot paths (the belief network, the stores,
the provers) depend on — and a method that calls a function reaches the reloaded function
through its var. An edit inside a record's definition is not loaded, and every page names
it (`ns/Name`) until the process restarts. The protocols and the method-less records sit in
**held namespaces** — `vaelii.impl.types.*`, `vaelii.impl.protocols`,
`vaelii.impl.jtms-protocol`, `vaelii.impl.tokens`, `vaelii.impl.handle-set`,
`vaelii.impl.settle-phases` and `vaelii.koinii.types` — whose ns
symbol carries `:clojure.tools.namespace.repl/load false`, which require only held
namespaces, and which the reloader never re-evaluates; an edit to one is named the same way.
The state a watched namespace keeps is in `defonce`. `the-engine-survives-a-reload`
(`public_api_test`) checks that for every watched file, and `reload_test` reloads the engine
under a loaded `:memory` and `:disk-snapshot` KB, checks no class the KB holds was
redefined, and then asserts, queries, explains and retracts against it.

**The reloader loads into the existing namespace, not through tools.namespace's `refresh`.** `refresh`
removes each namespace with `remove-ns` before it loads the file again, which
re-evaluates every `defonce` and empties the state a loaded KB keeps in them: the cache
registry, the change feed's listeners, the thaw guard's installed readers. Loading a file
into the existing namespace, as `require :reload` does, keeps a `defonce`'s value.
A held namespace's `:clojure.tools.namespace.repl/unload false` keeps a REPL `refresh`
(CIDER's included) from removing it; `refresh` still resets the state of every other
namespace it reloads.

(tools.namespace ships in the `:dev` profile only — resolved when the reloader is built,
absent from the served jar, like the profiler.) A namespace the browser merely *calls*
needs nothing beyond that reload — those
calls already go through vars, so a changed `vaelii.browser.svg` lands on the next request
with nothing rebuilt. A served process never reloads: `-main` and `start` serve `app` as
built.

**Both halves are loopback**, and the pairing is why it is not configurable from there
[why](defenses.md#loopback-only-for-the-browser-plus-nrepl-pairing) — the profile binds
nREPL to `127.0.0.1` rather than relying on Leiningen's default, and the browser binds
loopback with no way to say otherwise. Exposing the browser stays the deliberate
`--listen` on `-main`, which starts no REPL.

A port already in use is **reported, not thrown**: you asked for a REPL, and you get one
whether or not the port was free. `(vaelii.browser.web/dev-stop)` takes the server down
without leaving the prompt; `dev-repl` called again replaces it.

`-main` and `dev-repl` open the starter with `fresh-starter-kb!` over a memory space the
catalog claims for it, so no other KB shares its stores. `dev-repl` called again first
unloads the starter it opened before ([catalog.md](catalog.md#unloading-never-deletes-an-on-disk-kb)),
which the catalog refuses while a job writes that KB. `fresh-starter-kb!` **clears the
record + index stores first**, so a run over stores an earlier run (or an earlier code
version) left starts from a clean, deterministic state. For a *persistent* KB, construct
one against existing databases and call `core/recover` instead of loading the starter.
Startup logs go through
[Trove](https://github.com/taoensso/trove) (`trove/log!`), at the level
`VAELII_LOG_LEVEL` or `core/set-log-level` sets and Trove's own console default when
neither does; Jetty's own SLF4J logging is silenced by a NOP binding
(`org.slf4j/slf4j-nop`), so no "No SLF4J providers were found" warning appears — and no
request log either, which [operations.md](operations.md) states as the trade it is.

## Pages

| Route | Shows |
|-------|-------|
| `/` | the **upper ontology**: the reader's browsing history (the terms, literals and rules whose pages they opened, each list newest first and capped at 50, the terms laid at 20ch tab stops with a longer term spanning the columns it needs, held in the browser's localStorage by vaelii.js, a literal or a rule drawn by `/history/sentexes` as a one-line sentex row with its belief now, and an entry the active KB does not hold forgotten through `/history/known`), what the KB is in four numbers, then the genlCx context lattice, the genl type tree (from `thing`), the documented terms (the `comment` sentexes), and its disjointness. Every one of them is **bounded**, and where the whole is too long to read the page shows the top of a ranking rather than the first fifty of an order nobody chose — this is the first page opened against a KB whose size the reader did not choose (below) |
| `/stats` (`?nogoods=1`, `?clashes=1`) | **statistics**: headline counts (contexts, types, stored sentexes, the placed `contradicts` count and the filed violation tally), a contexts-by-size table ranked largest-first, and the filed ledger of dropped derivations when non-empty (`filed-violations`), each entry naming the run that dropped it. Every count is a stored count and the ledger a deref, so a page load reads no belief and fetches no record. The page holds the [whole-KB lists](#whole-kb-lists), one row each. The held facts and rules and the convicted firings, the `:inert-argument`, `:inert-rule` and `:forced-conclusion` entries `violations` reads off the stored state, are the `held` list, behind **Scan for held facts and rules**. `?nogoods=1` reads what the placed nogoods come to, the dilemmas and conflicts, each placement read at its own context: a belief read per placement, which is minutes on a corpus holding tens of thousands. The contexts table and the ledgers are one screen each and continue on scroll. `?clashes=1` additionally asks the **standing disjointness question** (below), which is computed on demand rather than filed; its clash list stops at 50 with a `showing 50 of N` line and does not continue. The newest finished tally of the [definitional blocks](#a-term-page-lists-its-definitional-block) over the KB, how many types hold each part, is shown under a button that runs another (`/stats/blocks`) |
| `/stats/blocks` (POST) | run the definitional block tally, one `describe` per type, as a read job, and answer with `/stats` when it finishes inside 5 s, else with `/jobs`. Origin-checked: it starts work |
| `/lists` | answers with the `/stats` page, whose **lists** section holds every believed **defeat** (the sentex it takes out of belief and its context), every **contradiction** the last settle left standing (the dilemmas, then the conflicts), every **unary predicate without a genl** but `thing`, and every **held fact and rule** with every convicted firing. A list runs as a read job (below) |
| `/lists/run` (POST) | run one list (`list=defeats`, `contradictions`, `orphan-types` or `held`) as a job, and answer with its rows when it finishes inside 5 s, with `/stats` and a note when it finishes empty, else with `/jobs`. Origin-checked: it starts work |
| `/lists/result?job=`, `/lists/rows?job=&offset=` | a finished list's rows, 200 at a time, continuing on scroll; a job the registry has dropped (after an hour) says so |
| `/quality` | the **health report**: the newest finished `kb-quality` reading over the active KB, one region per reading in `quality-report`'s order, with the time it finished and the catalog entry it read, and the button that runs another (below) |
| `/quality/run` (POST) | run `kb-quality` as a read job and answer with the page when it finishes inside 5 s, else with `/jobs`; with a reading already running over the KB, answer with the page and start nothing. Origin-checked: it starts work |
| `/quality/progress` | a running reading's progress bar, polled by the page each second; once the job settles it answers `HX-Refresh`, which reloads the page |
| `/closure?dir=genls\|specs&q=<term>` | **every supertype or every subtype** of a type, drawn as a layered picture of the reduced order, the term on the bottom row for genls and the top row for specs (below). The term page links both under its graph |
| `/vantage?ctx=<context>&q=<pattern or term>` | **one sentence across contexts**: the stored matches of a pattern and of its negation, or the stored sentexes holding a term, as `ctx`, the contexts it sees that store one, and the contexts that see it each read them, drawn as one card per context and listed under the drawing (below) |
| `/find?q=<pattern>` | **term search** over the KB's vocabulary: every term whose name matches (a query with no regex metacharacter is a case-insensitive substring match, so `DOG` finds `dog`; a query carrying one is a regular expression under `re-find`, so `^parent` anchors), each linked to its term page — the header search box points here. A pattern resolving to a single term (the only match, or an exact-name match) **jumps straight to that term's page** (`HX-Push-Url`) |
| `/term?q=<term>` | a **term**: a drawn picture of where it sits (below), its [definitional block](#a-term-page-lists-its-definitional-block), then every sentex containing it grouped by the **index root** that reaches it — functor `[:predicate-extent]`, argument-position `[:argument-slot pos]` (the slot predicate set the predicate-agnostic read unions the scoped roots over), context `[:context-root]`, and the term-index `[:term-index]` remainder (rules, deeper nestings) — each group carrying its cheap count (O(1) for the roots; one O(1) read per predicate at the slot for the argument groups) |
| `/sentex/:id` | a **sentex** (atomic or rule): an action bar — Copy, Edit, Remove (below) — then **what its badge says**: the shape its silhouette draws, the mark it carries, the kind its colour draws and how that kind runs. The block also gives the origin its fill draws and the belief its brightness draws. Then for an inert rule **why it is inert** (the declarations whose mints the engine computes in code, the generator that concluded it, or that it was written inert, followed by each `implementationNote` on the term it concludes and on the generator's antecedents), then its **belief state** (IN, or the `why-not` reason — superseded / defeated / withdrawn / forced conclusion / inert / unsupported — with the restatement, contradictors, the hidden sentexes and the defeats hiding them, the void firings, the declarations a placed defeat convicts through, the grounds of the length an inert tuple breaks, or missing antecedents that explain it), its supporting justifications (justifications concluding it), its dependents (justifications using it as an argument), the meta-sentexes naming it by `(sentexHandle id)` (`sentexes-naming`, the first 60), its provenance map, and its terms |
| `/why/:id` | the **proof tree**: `vaelii.core/why` rendered whole — every justification down to the premises it rests on, collapsible, each derived node expanded once, with rule sentences in the author's variable names |
| `/justification/:id` | a **justification**: its supports/arguments (antecedent sentexes) and its dependent sentex (the conclusion) |
| `/levels?q=<goal>&ctx=<context>` | the **lookup-to-query stack**: what each of the eight levels answers for a goal, which level first does, and — above them — the **query plan**: the provers bearing on the goal with their estimates and which one runs. A **vector** goal is a conjunctive query and gets the join plan instead (below). Links across to `/inference` for the same goal |
| `/inference?q=<goal>&ctx=<context>&d=<depth>` | the **inference debugger**: the run that plan predicted, one step past `/levels`. The **search tree** the node engine builds for a goal — every node the frontier reached (not only the path that answered), each with the itemized estimate that ordered it, the rewrite that produced it, and the answers that came off it — plus the same goal under several **tacticians side by side**, tabled by the work each did and the answers each found. The identity property (every complete tactician returns the same answer set) is **verified** on the page, not asserted: a differing row is marked. Reads through `search-tree` / `compare-tacticians`, both of which bound their own work (a node budget and a wall-clock), so the page holds no session and works under `--attach`. Needs a depth — the node engine's only termination |
| `/provers?q=<goal>&ctx=<context>` | every **prover registered on this KB**, in registry order: the predicate names each claims (linked to their term pages), the `support-sources` it reads, its cost tier and completeness claim, and whether it is a built-in or was registered on this KB. An **evaluatable** also shows its arities and result slot. A goal in `q`, with `ctx`, is planned above the registry: the same `query-plan` table `/levels` shows, naming which prover runs and what shadows or guards the rest. With no goal, the registry and its cost/completeness census. The registry is `default-provers` plus what `add-prover` and `add-evaluatable` appended ([inference.md](inference.md#the-pluggable-prover-engine-vaeliiimplprovers-ask)) |
| `/signs?ctx=<context>` | the **sign network** the sign reading computes over a context ([sign.md](sign.md)): the network [drawn](#the-sign-drawing), whether the believed facts are consistent, and a table of each quantity's possible signs and trends. The context is a name or a ground context application such as a time slice, `(CxTimeFn CxWell Morning1)`. With no context, the seven predicates of the sign vocabulary and each one's stored fact count |
| `/demo` (GET/POST) | the **non-monotonicity walkthrough**: three stepped writes to the reader's sandbox in which `(able Pingu flying)` is believed, stops being believed, and comes back — at the same handle. GET renders where the sandbox stands, POST runs one step. Every step writes, so every step is origin-checked (below) |
| `/reasoning` (GET/POST) | the **worked examples**: every kind of inference the shipped ontology performs, each a question with a live answer, the level that answered it, and links to the stored sentexes it reasoned from. GET renders every card at once and asks nothing; POST establishes one example's premises in the reader's sandbox (below) |
| `/reasoning/verdict?id=&ms=` (GET) | one card's verdict, which the gallery asks for after it renders, one card at a time (`hx-sync` queued on `#main`). `ms` is the climb's deadline (`escalate`'s `:max-ms`), 10 s from the page and up to 2 min from a card's "Give it 2.0 min" button; a stopped climb says **No answer within**, which is not a verdict |
| `/assert` (GET/POST) | the **new-sentex form**: sentences (one per line), a context, and the known-true switch. GET seeds it — `?q=<term>` from a term page, `?copy=<handle>` with a stored sentex (Copy), or `?text=`, `?ctx=` and `?strength=monotonic` whole (Copy on `/removed`); POST checks every line and applies them in one `edit!` as a job, then says what followed (below) |
| `/edit` (GET/POST) | the **sentex editor**: GET seeds it for a set of handles (`?handles=1,2`) or for a term's most direct index group (`?q=<term>`), POST checks and applies the save. htmx fragments swapped into the editor panel, not standalone pages. |
| `/edit/preview` (POST) | what the open edit would do, through `vaelii.core/preview` — the same diff the save computes, and a read: the KB comes back at the same handles. Fills the lookahead under the editor's controls |
| `/complete` (GET) | the terms a prefix could become, as the list the editor drops under the caret. `find-terms`' prefix match over the term-name set, twelve at a time |
| `/retract` (GET/POST) | the **retract confirmation**: GET previews the teardown (the named handles and what the sweep would take with them) and writes nothing; POST performs it, as a job |
| `/sentex-actions?h=<handle>` | a sentex's **Copy / Edit / Remove** controls as a fragment: the menu a right-click on a badge opens (below) |
| `/term-op` (GET/POST) | the **term bar**'s operations — `op=rename` (a merge when the new name is a term), `copy`, `remove` on `?q=<term>`: GET is the confirmation (how many asserted sentexes, roughly how long) and writes nothing; POST runs it as a job (below) |
| `/term-op/name` | the new-name check under a rename or copy panel, `?op=&q=<term>&to=<name>`: whether the name is a term already, and what `check-term-edit` refuses of the operation; a fragment, and a read |
| `/removed` | the **removed list**: the last 50 sentexes the browser removed from the active KB, newest first, each with Put back and Copy (below) |
| `/removed/restore` (POST) | **put back** one removal: assert its sentence in its context with its strength again, as a job, and drop it from the list |
| `/chain` (POST) | run **forward chaining** as a job, up to the derivation bound the form names, and answer with the `/stats` page it changed — or, when the run outlasts 250 ms, with `/jobs` (below). POST-only: it derives and places conclusions |
| `/funnel` (GET/POST) | the **chaining funnel**: every forward rule and what chaining did with it — how many firings it **placed**, how many it **refused** and why (`naf` for a closed extent, `separation`, `constraint`, `hidden`, `post-join`), or whether it stayed **silent** (no antecedent set ever completed). Ranked by what is wrong: no-placement rules first, refusals descending, firing rules last; each rule links to its sentex and carries the `violations` it filed. The per-rule breakdown behind `/stats`' headline, read `O(rules)` off the standing refusal ledger and the justification graph — no per-run instrumentation. GET reads the current state; POST runs the same chaining job as `/chain` but lands back here so the funnel fills in front of the reader |
| `/jobs` | the **jobs screen**: every long run this process has made recently — a load, an export, a chaining run — with where it has got to, what it left behind, and the one control that stops it (below) |
| `/inflight/poll?id=` | a waiting page's poll: 204 while its read runs, and `HX-Refresh` once it is done, which reloads the page from the finished read (below) |
| `/jobs/rows` | the job list, on the same self-terminating poll as the KB panels, carrying the header's running count as an out-of-band swap |
| `/jobs/cancel` (POST) | **stop** a running job at its next progress report. A write to this process's registry rather than to a KB, so it is origin-checked but not behind `writing` — cancelling a job has to stay reachable *because* one is running |
| `/kbs` | the **knowledge bases**: what is loaded (with counts, an estimated footprint, and a progress bar for one still loading) and what can be — the shipped ontologies, a generated corpus with a slider per parameter, and every corpus / dump / store the catalog found. See [docs/catalog.md](catalog.md) |
| `/kbs/load`, `/kbs/unload`, `/kbs/activate` (POST) | **load** a source, **unload** an entry (cancelling it if it is still loading), **switch** to one. Each changes what this process holds, so each is a write: POST-only and origin-checked |
| `/kbs/export`, `/kbs/export/cancel` (POST) | **write the active KB out** as a portable dump — the variant and the compression, and a destination directory under `VAELII_REQUEST_PATHS` — and **stop** one that is running. POST-only and origin-checked, like every other write |
| `/kbs/rows` | the loaded-KB panel, refetched once a second **while a load is running** — the trigger is in the answer, so an idle page stops asking |
| `/kbs/backup` (POST) | **back up** a `:pg-snapshot` store: its directory cloned and its Postgres schema dumped, beside the store, as a job. POST-only and origin-checked, and confirmed in the browser first |
| `/kbs/export/rows` | the export panel, on the same self-terminating poll: the last job's report, and whether what it wrote is now offered under **Available** |
| `/kbs/banner` | the **provisional-KB strip** every page carries when the KB it reads is not finished (below). Like the memory strip it is a read of the *process* and swaps only itself; it answers with the empty element once there is nothing to say, which is what stops the polling |
| `/sandbox/reset` (POST) | **discard this session's sandbox** — every sentex in it and the `genlCx` edge that made it a context. The only control in the browser whose purpose is to destroy knowledge, so POST-only and origin-checked |
| `/caches` | what this **process** is holding beside the stores: every cache the engine keeps, its bound, its unit and — where anything counts them — its hit rate, plus the heap strip below reused rather than redrawn, and the profiler. A read of the process, so its numbers are O(1) apiece and it can be left open (below) |
| `/caches/rows` | the cache table, on the same self-terminating poll as the KB panels — it asks only while a job is running, which is when these numbers move |
| `/caches/clear` (POST) | **drop the derived caches** and say what went. Origin-checked like every write and deliberately not behind `writing`: it moves no belief, holds no writer, and is the one control here meant to be used *while* a load runs |
| `/caches/scale` (POST) | **rescale the caches**: every count-bounded cache's shipped limit times the number the form sends (`v/set-cache-scale`, the dial `VAELII_CACHE_SCALE` sets at start). A write to the **whole process** — every KB loaded in it reads the one scale ([caches.md](caches.md#tuning-the-bounds)) — so a value that is not a finite number 0 or more, or no value, is a 400 (below) and changes nothing. Origin-checked and not behind `writing`, for `/caches/clear`'s reason |
| `/kbs/memory` | the **memory strip** heading that panel, collapsed or (`?detail=1`) expanded into the per-KB breakdown. A read of the *process*, not of a KB, so it takes no render env. Two requests reach it and they are different requests: the header line **toggles** (it asks for the state the panel is not in), while the panel **refreshes** at the state it is in, and only while a load is running — one element carrying both would poll the toggle and flip the breakdown open and shut every tick |
| `/tree/rows?rel=<genl\|genlCx>&node=<term>` | one **level of a hierarchy**: that node's direct children, fetched the first time its disclosure is opened, and paged like any other list. `rel` reaches the index as a functor, so it is checked against the two transitivity relations rather than trusted |
| `/history/known?t=&handles=` | which browsing-history entries the **active KB holds**, as JSON `{"terms": [q …], "handles": [h …]}`: of the `t` values (one per term, each a term page's `q`), those some stored sentex mentions, and of the handles, those naming a stored sentex. vaelii.js asks once per drawn front page and forgets what is left out, since the history was recorded against whichever KB was active at the visit. A `t` or `handles` that does not read is left out. While the active KB's load is running or stopped part-way the answer is `{"complete": false}` and nothing is forgotten; a load that is `:done` is judged, with belief built or not |
| `/history/sentexes?handles=` | the browsing history's **literals and rules**: one sentex row per handle, clipped to one line, in the order given, each with its remove button. vaelii.js keeps only the handles, so the panel builds no markup from localStorage. A `handles` that does not read is an empty row |
| `/term/rows`, `/find/rows`, `/levels/rows`, `/front/rows`, `/stats/rows`, `/funnel/rows` | **continuations**: one more page of rows for a capped list. Not pages — bare `<li>`s (the funnel's `<div>` cards) a list's sentinel fetches for itself (below). `/front/rows` and `/stats/rows` take a `?section=` naming which list on the page is continuing |
| `/health`, `/op` (POST) | the **daemon protocol** over the active KB (above): a native client connects here as it would to `vaelii.serve` |
| `/vaelii.css` | the stylesheet, re-read per request under the dev script and cached otherwise ([Chrome & typography](#chrome--typography)) |
| `/ext/<name>/…` | a registered **extension**'s routes, stylesheet and script ([Extensions](#extensions)); a path no extension serves falls through to the static assets |

Everything is cross-linked: terms → sentexes → justifications → terms, any sentex can
be traced through the stack, and any believed one has its whole proof a click away.

### A term's shape, drawn

A term page lists what the KB was told about the term — the `genl` sentexes, the facts it
takes part in, the rules that conclude about it — a row at a time. What a list never gives
is **position**: that `dog` sits under `mammal` under `animal`, that four things point at
it and it points at two, that it is a leaf or a hub. That is what a picture gives for free,
so a term page opens with one, above the rows.

**It renders live.** Server-drawn into the page, no click, no route, no state saying
whether it is shown
[why not a reveal button](defenses.md#the-term-graph-renders-live-not-behind-a-reveal-button):
the reads are nearly all ones the page already made (the relation flank comes off the
index groups it built, and the taxonomy is probed only in a direction the closures it
already read say has something in it), and no route means no `show=0`, no
collapsed-versus-expanded fragment, and no second entry point rendering the same thing
with different chrome. The whole feature is one function called from one place.

Being live is also what obliges the budget. **A picture nobody asked for may never be the
reason a term page is slow**, so the bound is part of the work and not a follow-up:

- **The taxonomy graph's expansions cost at most 56 facade reads**, ever — 28
  expansions, fourteen per side, at one or two reads each. A side spends six finding its
  rows and up to eight more (`graph-edge-budget`) reading the edges between the nodes
  found (below). The radial graph spends at most twelve:
  it expands three neighbours, and each costs two O(1) argument counts and two pattern
  reads. A taxonomy expansion reads the node's one-step neighbours through
  `(take (inc cap))`, so it costs the node's own fan-out and nothing more. A node with two
  to 500 one-step neighbours costs a second read, in which the engine makes one memoized
  closure read per neighbour: `min-genls` or `max-specs` for a `genl` node,
  `min-context-parents` or `max-context-children` for a `genlCx` node. The descending side of
  a `genl` page spends one of its six on `covers-of`, the read its cover frames come from
  (below). A radial expansion reads
  at most `ego-scan` (500) matches and orders them by handle before the cap cuts.
- **Measured** twice. Over the starter KB the picture adds **14–41 reads** to a page (`dog`
  +14, `animal` +36, `thing` +41, a 40- or 400-subtype hub +21). At a load average of 40 it
  adds **−2 to +10 ms** to the median of 21 renders. Over a generated 148k-sentex corpus —
  44k terms, 4k types — a type page costs **+0.4 to +0.8 ms**, and the five widest
  individuals in it, up to ~12k
  incident facts each, cost **−0.4 to +2.5 ms**: inside the run-to-run noise of the page
  they sit on. A hub with 400 subtypes costs exactly what one with 40 does (`web_test`),
  which is the claim a render cap alone would never make.
- **Degrade, never defer.** A side that runs out of budget draws fewer nodes, and the
  caption says how many of the closure it drew: *showing 3 of 4 contexts that see it*.
  There is no fallback to a button.
- **Nothing new to reach it.** No route and no dependency. Its reads are access ops the
  daemon serves, so the graph renders identically against `--attach`, and `docs/web.md`
  needs no row in the table above.

**Three outcomes, chosen by the term's own structure.**

- **Top-down**, when the term has subsumption structure. It sits in the middle; supertypes
  are rows above, subtypes rows below, and vertical position *is* the subsumption relation
  — every vertical arrow points at the more general term. Three hops up (enough to show
  where a term sits; past it the rows stack near `thing`), two down (subtype fan-out is
  wider than supertype fan-in), eight nodes a row, three per node past the first row so a
  row spreads across its parents. Non-subsumption relations flank it: things that point at
  it on the left, things it points at on the right, so the two kinds of edge are never
  confused for one another. A neighbour whose relations include a predicate a believed
  `(symmetric P)` declares (`disjoint`, `orthogonal`, `negates`, `siblingOf`) is the
  exception: it goes on the right whatever direction its sentence was stored in. A
  symmetric sentence's stored order is the canonicalizer's print sort rather than a claim
  about direction. A neighbour reached both by a symmetric predicate and by a directional
  one goes with the symmetric group, and its edge still carries the directional
  predicate's head.
- **Radial**, when it has relations and no subsumption structure — an individual. The term
  at the origin, its neighbours on a ring whose radius is computed from the widest label so
  eight long names spread instead of overlapping, and the first three of *those*
  neighbours' own relations on short arcs outside them. Its edge labels are then moved
  clear of every edge, node and label placed before them (`svg/clear-labels`), because two
  edges out of the origin whose angles are close have midpoints a few pixels apart.
- **Nothing.** No structure, no relations: no picture, no empty frame, no "no graph
  available" box. The page renders as it otherwise would.

**A term is a context or it is not.** `genl` relates types and predicates, `genlCx`
relates contexts, `wff` refuses the mixture, and the naming invariants keep the two
vocabularies apart — so there is exactly one subsumption relation per term page and the
class on its edges says which. That is also what makes a context page worth opening: `genl`
says nothing about contexts, so the picture is the only thing on the page that shows the
lattice at all.

**A `genl` row holds a node's nearest neighbours in the subsumption order.** Above a
node the row holds its minimal supertypes (`min-genls`): the supertypes with no other
supertype of the node below them. Below a node the row holds its maximal subtypes
(`max-specs`). Every other supertype or subtype is reached through one of those, so the
next row draws it there. With `dog ⊂ mammal ⊂ animal` believed, the page for `dog` draws
`mammal` above `dog` and `animal` above `mammal`, and a stated `(genl dog animal)` adds
no arrow from `dog` to `animal`. The page for `animal` draws `mammal` below it and `dog`
below `mammal`. Each expanded node's row is read the same way, not the centre's alone.

The engine computes both sets over every edge of the closure the read context believes,
or with no read context every edge the network holds IN, whatever installed the edge: a
stated `(genl sub super)`, a `genl` sentex a rule derived (an `intersection` derives one
to each type it intersects), and an edge a `covering`, `separating` or
`partition` declaration installs. A cover declaration stores no `genl` sentence for its parts, and a
picture read off stored `genl` sentences alone would draw a part with no parent. Two
supertypes that subsume each other are both drawn.

**Every edge of the reduction between two drawn nodes is drawn**, and each node sits on the
row of its longest path from the centre over those edges, so a drawn node is above every
drawn node it subsumes. A diamond draws both of its edges into its top. Whether the
reduction joins two drawn nodes is settled by a read of the lower one's nearest supertypes
or of the upper one's nearest subtypes. A read's members are pairwise unordered, so a read
naming `a` beside a node at or above `b` rules out an edge `a ⊂ b`, and so does a read naming
`b` beside a node at or below `a`. `grow` then reads against the side's direction, each time
the node whose read settles the most pairs. Below `warm_blooded`, one read each of the six
types under `bird` and `mammal` settles every edge into the second row. On `CxWell`'s page
one read of `CxUniverse`'s children settles the edges from all seven parent contexts. A node
a pair still names when the eight reads run out is not drawn, deepest first, and the
caption's count says so.

**The first row below a type is framed by the covers over it.** `vaelii.core/covers-of`
answers the believed `partition`, `covering` and `separating` sentexes whose whole is the
centre, and each cover with a drawn part gets a frame around those parts, labelled with
its kind and the claims the kind makes: `partition: covers, disjoint`, `covering: covers`,
`separating: disjoint`. A type carrying two covers of one kind numbers them: `expression`
carries three partitions, drawn as `partition 1` … `partition 3`. The frames are ordered
by content, by kind in that order and then by the printed part list, so the numbering does
not depend on which declaration arrived first. A cover that declares a part the row does
not hold, because the part sits below another subtype or past the row cap, says how many
of its parts the row drew (`1 of 2 parts drawn`). The label is set left of the frame's
first part, inside the frame, where no edge passes. A subtype in two covers is one
node, drawn in the first frame, and the caption names it for the later cover: `partition
2 also names p (drawn under partition 1)`. A subtype no cover names is drawn outside
every frame. The frames are a property of the centre: the rows further down, the rows
above, a context page's `genlCx` rows and a cover an `intersection` implies are not
framed.

**Two edge kinds take a stroke colour.** A subsumption arrow, `genl` or `genlCx`, is blue
(`--g-sub`), and a flank edge one of whose relations is `disjoint` is amber
(`--g-disjoint`); every other flank edge keeps the muted stroke. In both modes the amber is
the lighter of the two and the pair lies on the blue-yellow axis, so it separates under
protanopia and deuteranopia: OKLab ΔE 27.0 dark and 27.6 light under simulation, and each
colour is above 3:1 against the ground, by the `dataviz` validator. The colour repeats
what the edge already says: a `genlCx` arrow keeps its dash, and a flank edge keeps its
predicate label.

**A `genlCx` row holds a context's nearest neighbours in the context lattice.** Above a
context the row holds its minimal parents (`min-context-parents`): the contexts it reaches
over one `genlCx` edge with no other such context below them. Below a context the row
holds its maximal children (`max-context-children`). With `CxLeaf → CxMid → CxTop`
believed, a stated `(genlCx CxLeaf CxTop)` adds no arrow from `CxLeaf` to `CxTop`. The
engine reads an `except` on a `genlCx` edge as `context-up` and `context-down` read one.
A context that an `except` stops from seeing `CxMid` has `CxTop` as its minimal parent,
and is drawn below `CxTop` on the page for `CxTop`.

**What is and is not an edge**, stated rather than left to fall out of the code. Binary
facts only — a ternary `(arg parentOf 1 person)` relates three things and an arrow
between two of them drops the position it was about. Positive only — `(not (P a b))` says
the relation does not hold and an arrow says the opposite. **Believed** only, like the `/`
trees, which is why a defeated edge leaves the picture while its row stays in the list
below, dimmed. Symbols only — a number, `comment`'s text and a compound in argument
position are terms of a sentence rather than nodes of a graph. And **one node per term**: a
neighbour reached by two predicates is one node whose edge names both, because a node per
*fact* would put two `Ann`s on the page where the KB has one — the same defect drawing an
edge once per asserting context would be. A related term the rows already draw is not
drawn again in the flank: the caption names it with the relations that reach it. One edge
in two contexts is one edge, and the graph does not label an edge with a context.
`merge-neighbours` removes the repeats by term, because a stateful filter over a lazy seq
would answer differently the second time anything read it.

**A page read at a context draws what that context sees.** `/term` and `/closure` take a
`ctx` parameter. With one, a relation edge is drawn only where its sentex is stored in the
context's `genlCx` ancestor set (`v/context-up`), and each `genl` neighbour set is read at
the context. A cover frame is drawn only where a cover sentence stored in that set states
it, which costs one more read per cover kind and part count. A link out of the picture
carries the context, and the caption names it. With no `ctx` the picture reads every
context. The `genlCx` reads take no context, so a context's own lattice is drawn whole at
every context, and the rows under the picture list every context's sentexes.

**It says what it left out**, with the count, in a caption under the picture: *showing 8 of
37 direct subtypes*. A truncated picture that does not announce itself is worse
than no picture and worse here than in a list, because a picture reads as complete. A
taxonomy row reads at most 501 direct neighbours, so its count is **exact** up to 500,
and a node with more draws no row and says *more than 500 direct subtypes, too many to
draw; they are listed below*. A relation flank's count is exact where the row was read
whole, and the argument-root bound otherwise — an over-count across every binary
predicate at that position — worded *showing 8 of up to 4,812 related terms*. The centre
term is never subject to a cap: a stated root that is not drawn reads as orphans.

**Drawn with no library.** `vaelii.browser.svg` is a node, an edge, an arrowhead and the
arithmetic that lays out layered rows, a relation flank, a column or a ring — pure,
KB-free, tested on hand-built maps. No Graphviz shell-out (a page that renders by starting a process is a page that
cannot be served), no d3, no cytoscape, no build step, and nothing added to `project.clj`:
the client is two JavaScript files and a graph library would be the largest thing in it.
Node colour is `term-class`'s class resolving to the same `--t-type` … `--t-context` custom
properties the links beside it use, so the picture is theme-aware for free and cannot drift
from the text. Every node is an `<a href="/term?q=…">` — the graph is navigation, not
decoration — and there is no physics. The picture is drawn at one user unit per
CSS pixel. A term graph wider than the term page's picture column wraps its layers at
`graph-width`, and the script scales it to the column's width. Such a graph loads without
scrollbars. A picture larger than its box scrolls inside the box, whose scrollbars are
hidden. The box is at most the viewport height below the sticky header
(`calc(100vh - 7rem)`), so a picture that fits the screen opens whole. `vaelii.js` puts a
zoom control and a resize grip over the box. The − and + buttons and Ctrl/Cmd + wheel
scale the `<svg>`'s width and height between 25% and 400%, about the box's centre or the
pointer. The percent button restores 100%. The corner grip drags the box's width and
height, and the size holds while the page stays open. A press-drag in the box away from a
node moves the whole drawing: it scrolls the box where the picture overflows and
translates the `<svg>` where it fits; a touch pointer keeps the box's native scroll. The
box shows the `grab` cursor over the picture and the `pointer` cursor over a node, since
a click opens the node's term. A pan or a node drag shows `grabbing`.

A node group and each edge carry a `<metadata>` naming the node's position in the drawing,
not the term, so no handle or minted name reaches the page. The script uses those
positions to drag a node and redraw the edges meeting it. A straight edge is
re-trimmed at both boxes, a bent edge keeps its middle points, and a frame that held the
node grows to hold it again. A drag suppresses the click that would otherwise open the
term's page, and a touch pointer scrolls the box instead. Positions last while the page
stays open. The no-overlap and no-crossing properties below describe the server's layout,
not a dragged picture.

The box leaves `overscroll-behavior` at its default, so a wheel turn the box cannot use,
past its edge or along an axis with no overflow, scrolls the page. `contain` would keep
that turn in the box and leave the page still under a pointer resting on the graph.

**No box or label overlaps another, and no edge crosses a box it does not end at.**
`svg/layered` takes each node's row as given and orders each row in three sweeps by where
its neighbours sit. It puts a zero-width item in every row an edge passes through, so an
edge spanning rows bends around the boxes between. Every segment between two rows runs in the
gap between their bands, and the edges meeting one box meet it at points 10 px apart. A
node label wraps at 32 characters a line (`svg/label-cap`) over at most three lines, and the
box is sized from its longest line. A word longer than a line breaks after each `_` where
the piece would overflow, and inside a run with no `_` only at the cap. A flank edge's
label sits over a lane as wide as that
side's widest label. The centre's row is tall enough for the taller flank column unless
the flank clears the adjacent rows; then the centre's row is its own height and the
usual layer gap separates it. Any other
edge label sits beside the middle of its line, at the first of 6, 12, 24 and 48 px right,
left, above or below that no segment of the edge crosses. `svg/faults`
lists every overlap and crossing in a finished picture, and `web_test` runs it over the
pictures of `thing`, `animal`, `organism`, `parentOf`, `CxWell` and two closures.

**The text stays.** Every term the picture draws is a row in the index groups under it —
the `genl` sentexes an argument group lists are the edges it drew — so the rows are the
accessible equivalent of the picture and the exact answer it approximates. The `<svg>`
carries `role="img"` and an `aria-label` saying what it shows and that the same terms are
listed below as text. And the whole thing is wrapped: this is the
one part of the page that does arithmetic on KB-derived numbers, so a throw costs the
figure and nothing else — the page is still 200 and still complete.

### Turning the layered drawings on their side

The layered drawings run **top-down** by default. A **left-right** control inside each
drawing redraws it with its layers running left to right. The control appears on the term
graph, the closure picture, the proof drawing, the vantage drawing and the sign network.
The control sits over the picture's top-left corner. The zoom control takes the top-right
and the resize grip the bottom-right. The control is an ordinary link carrying
`?orient=lr` or `?orient=td`. It draws a small picture of the orientation the drawing is
in: two boxes side by side with an arrow pointing left for left-right, or two stacked
boxes with an arrow pointing up for top-down. The arrow points the way the drawing's
subsumption arrows do, at the more general box. Its `title` and `aria-label` name the
orientation the link switches to. The server remembers the choice in the `vaelii-orient`
cookie, which is persistent (one year), `HttpOnly` and `SameSite=Lax`, like the
hide-derived cookie.

In a left-right drawing the layer axis runs left to right. A layer that is higher in the
top-down drawing sits further left in the left-right drawing. A type's supertypes are
left of it and its subtypes are right. A `genls` closure has the term on the right and
`thing` on the left. The relation flank of the term graph sits above and below the centre
instead of beside it. A cover frame still holds the same subtypes, and an edge still
carries the same label.

The radial graph on a term page with relations and no subsumption has no layers and is
not affected. Both orientations use the same `svg/layered` placement, so the pictures
have the same nodes, edges and labels and no overlap or crossing (`web_test`,
`no-left-right-drawing-on-the-named-pages-has-an-overlap-or-a-crossing`).

### Somewhere safe to be wrong

Every browser session gets a **sandbox**: a scratch context of its own, hung below
`CxWell`. `vaelii.browser.sandbox`.

The asymmetry is the whole design, and it is not a permission check. `genlCx` already
decides what a context can see; hanging the sandbox below CxWell means
everything shipped flows *in* — every type, every relation, every rule is usable — and
nothing flows *out*, because no shipped context names it. A reader can therefore be wrong
in any way they like without touching the ontology.

That also places the derived content correctly for free: a shipped rule firing over sandbox
facts concludes **into the sandbox**, because placement is the maximal common descendant of
the rule's context and the antecedents' ([contexts.md](contexts.md)), and the sandbox is the
only context below both. So a conclusion the reader never wrote is inside the thing they
can discard, with nothing arranging for it.

- **The context is created on the first write, not the first page.** A session token is
  minted into a cookie by `wrap-session` on the first request, but it only *names* a
  sandbox; `sandbox/open` is what creates it, and only a write calls it. A reader who
  merely looks costs the KB nothing. The assert form opens it once its lines read
  cleanly and before they are checked, since the checks read the vocabulary the sandbox
  sees through its `genlCx` edge; a form the check then refuses has the edge taken out
  again, so a refused form leaves no sandbox behind.
- **The server mints the token and tags it.** `mint-token` draws 128 bits from
  `SecureRandom`, and the cookie carries the token, a dot, and the first 128 bits of the
  token's HMAC-SHA256 under the key `VAELII_SANDBOX_KEY` names. A cookie whose tag does
  not check is replaced with a fresh token, so a client cannot choose a sandbox or name
  one it was not given, and the check needs no server state. With the variable unset the
  key is 32 random bytes for the process's life, so a restart re-mints every cookie; set
  it to keep cookies across a restart or across replicas. The cookie carries `Secure`
  when the browser reached the site over HTTPS, read through a TLS-terminating proxy's
  `X-Forwarded-Proto` as the origin check reads it.
- **The context is named from a digest of the token, not the token.** Every reader sees
  every context's name — `/find`, `CxWell`'s term page, `/op :contexts` — so a name that
  carried the token would hand any reader a cookie that resets or writes another
  session's sandbox. `CxSandbox` is followed by the first 128 bits of the token's
  SHA-256, and the tag is in neither.
- **The assert form defaults its context to the sandbox**, so writing somewhere safe is
  what happens when the reader changes nothing. It is a default, not a lock: the field is
  editable, and anyone who knows they want `CxNaturalWorld` can type it.
- **Reset is a real teardown**, not a flag — every sentex in the extent through `edit!`'s
  `:remove`, then the `genlCx` edge, which is not in the extent because
  `genlCx` is forced-decontextualized and therefore stored in `CxUniverse`. The
  dependency-directed sweep takes the derived conclusions and their justifications, so the
  KB comes back to its pre-session sentex *and* justification sets exactly.
- **It appears in the chrome as a place, never as a context picker** — a `Sandbox` nav
  item leading to the assert page, which names the context and offers the reset.

Promotion — moving something out of a sandbox into a context that outlives it — is
deliberately absent. A dead end that cannot be half-escaped is easier to reason about than
one with an entry point in it.

#### How many sandboxes a KB holds

A KB holds at most `VAELII_SANDBOX_MAX` sandboxes (default 256), and each sandbox at most
2,000 sentexes (`sandbox/max-sentexes`). An `/assert` form whose lines would take its
sandbox past that is refused with `:over-ceiling` before anything is opened; what the rules
derive from an admitted form may pass it. The ceiling counts the sandbox's own context
alone: the form's context field is a default, and a line written into another context
counts toward no ceiling, so the ceiling bounds a sandbox and not what a session writes.
The assert page states both numbers.

Opening a sandbox past the cap first resets one through `sandbox/reset!`, the same
teardown the reader's own control runs, so what the rules derived in it goes with it. A
sandbox is a reader's work rather than a cache entry, but the browser is a write surface
anyone can reach, and a fresh cookie per request would otherwise add a context per
request. The sandbox reset is chosen by a priority that ages, the GreedyDual form:

- each sandbox's priority is `L + value`, set from the current `L` at each request its
  session makes; an eviction raises `L` to the evicted priority;
- `value` is the sandbox's active minutes past the first (distinct minutes with a
  request), times one plus the log of its write requests, over one plus the log of its
  stored sentexes. A sandbox used inside one minute is worth 0 however much it wrote, so a
  flood of fresh cookies evicts its own members and leaves `L` where it was;
- a sandbox idle longer than `VAELII_SANDBOX_IDLE_MINUTES` (default 1440) is reset before
  any other, the longest idle first, and its eviction does not raise `L`;
- of equal priorities, the one used least recently goes.

So a sandbox used for twenty minutes outlasts a flood of new ones, one left idle past the
horizon goes first whatever its history, and one left idle below the horizon falls behind
as `L` rises past it. A script that keeps sandboxes alive by requesting through each is
an admission problem the cap does not answer.

The eviction table lives in the browser's process; the KB holds the sandboxes. The first
admission after a start rebuilds the table from the `CxSandbox…` contexts below `CxWell`, each
entered as a fresh sandbox of its stored size, so a restart forgets activity, and a KB
holding more than the cap is brought down to it by that admission.

### Belief that changes

`/demo` is the one page that argues rather than reports. Three clicks, in the reader's own
sandbox:

1. assert `(bird Pingu)` — `(able Pingu flying)` becomes believed, and nobody asserted it
2. assert `(penguin Pingu)` — `(able Pingu flying)` stops being believed, and nobody retracted it
3. retract the penguin claim — it is believed again

Nothing about the page is special-cased in the engine. Each step is an ordinary `v/edit!`
against the sandbox, the page is re-read from the KB *after* the write rather than rendered
from what it intended, and every handle on it links to the record it names — which is the
whole point, since the claim being made is that this is the engine and not a story about
one. Which step is offered comes from the KB too (`demo-state` reads what is stored), so a
reader who reloads, navigates away, or resets lands on the line that is actually true.

Two things it is careful to show rather than assert:

- **The cascade.** All five sentences the script touches are rendered at every step. A
  stored one shows its record and its live belief pill. The `genl` hierarchy of event kinds answers
  `(able Pingu travelling)` at retrieval and stores no record, so its row shows
  what `argue` answers: answerable in step 1, unanswerable once the flight goes in step 2,
  and answerable again in step 3. An answerable row links the records the answer was read
  from: the flight, `(genl flying travelling)` and the `transitiveInArg` declaration. `(not (able Pingu flying))` appears in step 2 —
  the KB does not merely fail to conclude flight, it concludes flightlessness, which is a
  different statement.
- **The returning conclusion is the same record.** `exceptWhen` blocks rather than rebuts:
  the firing stays stored, and a guard defeat resting on `(penguin Pingu)` hides it
  ([naf.md](naf.md#evaluated-in-the-placement-context-not-the-join)). Retracting the
  penguin claim takes the defeat's support OUT, so step 3 believes the conclusion at step
  1's handle with nothing re-derived. The page names the handle at both steps.

The individual is the only content the demo creates; the rules are `CxBiology`'s
shipped ones. Step 2 reads `why-not`'s **sentence** arity.

### What the ontology can work out

`/demo` argues one thing at length. `/reasoning` is the breadth: a card per kind of
inference the shipped ontology performs, each a real question with the answer the KB gave
once the page was drawn. The page asks nothing on render: each card fetches its own
verdict after it, one at a time and under a 10 s deadline, so a goal the rule chainers
search for minutes on a KB of millions of sentexes holds up one card for 10 s rather than
the whole page. A card that runs out says so and offers a two-minute climb. The table is `vaelii.browser.examples`; the page is the rendering of
it.

Two properties keep it from being a brochure, and both are required:

- **Every card names the sentexes it reasons from**, and those are looked up (`handle-of`,
  find-*without*-create) before anything is claimed. So a card is *linked* to its
  dependencies rather than describing them, and on a KB that does not hold them — the
  catalog will happily activate OpenCyc — the card says **not available** instead of
  answering from vocabulary that is not there.
- **Every card declares what the ontology is supposed to answer**, and `examples_test`
  asserts all of them against the real KB. The ontology is edited far more often than the
  page is, so a rule removed or a declaration dropped turns a test red rather than leaving
  a card that confidently states a verdict the KB no longer gives.

The verdict names the **level** `escalate` stopped at, and the level *is* the claim: 3 is
context inheritance, 5 a cached closure, 6 the prover stack, 7 the rule chainers. A closure
answer carries **no handle** — nothing was materialized to reach it — and the card says so
rather than leaving a gap where a proof link would be; a derived one links its proof.

The split between the two kinds of card is about what the KB ships, not about
presentation. The starter is schema, so everything asked **of kinds** — the taxonomy,
`transitiveInArg`, disjointness, the predicate meta-ontology — is answerable with no write
at all, and those cards are computed on render. `looking-at-the-gallery-writes-nothing`
holds that: rendering three times leaves the sentex count identical. The cards that need
**individuals** bring their own and write them into the reader's sandbox on an explicit
click, one at a time.

One hazard worth naming, because it is the way a gallery like this rots: the reader's
sandbox holds every example they have run *at once*, so two cards sharing an individual
can silently falsify each other — establish a card that kills the animal another card says
is alive, and the second card starts contradicting its own text.
`the-examples-do-not-interfere-with-each-other` establishes every example first and only
then asks, which is the order the page actually creates.

### What followed from a commit

The assert form writes through `v/edit-with-consequences!` rather than `v/edit!`, so it
can end with the thing a commit otherwise leaves unsaid — and an extension that writes
renders the same ending through `stored-sentexes` ([Extensions](#extensions)):

> **You didn't say this, but it follows**
> `(mortal Muffet)` — because `(dog Muffet)`, `(separating organism animal plant)`, `(genl dog mammal)`, `(genl mammal vertebrate)`, `(partition animal vertebrate invertebrate)`, the `genlCx` edges from the sandbox up to the rule's context, and the rule `(implies (organism ?x) (mortal ?x))` · _proof_
> `(mammal Muffet)` — because `(dog Muffet)`, and every `dog` is a `mammal`

Those two lines come from **different mechanisms**, and the callout keeps them apart rather
than blurring them into one list of "conclusions":

- a **rule fired**. There is a derived sentex with a justification, so it is believed in
  the JTMS sense, has a handle, and its whole proof is one click away. The `because` lists
  every antecedent of the justification, then the rule. The antecedents are the fact that
  matched plus the `genl` and `genlCx` edges the match went through, which is why the
  example above reads `(dog Muffet)` against a rule about `organism`: the match fanned
  out over the genl spec closure, and the edges it crossed are listed beside the fact.
- a **type subsumes**. `(genl dog animal)` plus `(dog Muffet)` makes Muffet an animal, and the
  engine deliberately never materializes `(animal Muffet)` — matching fans the functor out
  over the spec closure instead, which is what lets a hundred million facts avoid a hundred
  million more ([taxonomy.md](taxonomy.md)). So there is no record, no justification and
  nothing to link; the claim is answered on demand by `isa?` / `ask`. Calling it "derived"
  would teach a first-time reader something false, and the first thing they would do is go
  looking for the record.

Supertypes are listed nearest-first, `thing` is dropped (true of everything, informative
about nothing), and anything the same batch stated outright is left out — the reader wrote
it. Capped at three with the rest counted; a commit that derived nothing renders **no
callout at all**, because a box reading "0 new conclusions" makes the boring case as loud
as the interesting one.

### Reading a KB that is not finished

Any entry holding a KB can be the active one, a load still running included
([catalog.md](catalog.md)) — a corpus is browsable from its first thousand sentexes, and
a store that opens in seconds is browsable while `recover` rebuilds belief behind it. The
catalog's job is to allow that; the browser's is to say on every page that the KB is not
finished, which is one element:

**`caveat-banner`**, at the top of `#main` on **every** page. Not in the header, because
`#main` is what every navigation and search swaps — put it in the chrome and it would
state the KB's condition as of whenever the document was first served. While a load runs
it polls `/kbs/banner` and swaps itself; when there is nothing left to say the endpoint
answers the empty element, which is what stops the polling, exactly as the entries list
and the memory strip do.

It reports the two conditions separately, because they are independent and the second is
the one that lasts:

- **A prefix.** The load is still running, or was cancelled, or failed. Everything on the
  page is drawn from what is stored *now*, so a term that has not arrived yet reads as
  absent — which is what an absent fact always means here, and never as false. This is
  the ordinary open-world condition, so the strip is deliberately not styled as an error.
- **No belief and no taxonomy.** With no truth-maintenance network every *believed*
  answer is empty; with no genl closures there is no type hierarchy, so `/` renders a
  fully stored KB as one holding no types and no contexts at all. That is the trap worth
  a banner: it is reachable with the job `:done` — a store opened without `:recover?`, a dump
  imported with `:belief? false` or `:belief? :stored` — so nothing about the KB's status
  hints at it, and a reader's obvious conclusion is that the import failed.
- **Belief from an earlier build.** A store opened with belief installs the image an
  earlier engine build wrote and rebuilds belief behind it. The banner says so while the
  rebuild runs, polls, and leaves the page when the rebuilt belief lands; a write in that
  interval renders the "rebuilding belief" refusal instead of the "not recovered" one. The
  banner reads `core/rebuild-progress`: a bar filled against the recover the image records
  (striped when it records none), the step and the time spent, when the image was written
  and under which engine source beside this build's, and how the rebuild is avoided on the
  next open. A rebuild that threw stops the polling, and the banner names the step it was
  in, the exception, and `recover` as the repair.

  The bullet ends with the repair, and **which repair depends on the store rather than on
  how it got here**. A KB holding justifications or premise marks needs a `recover` and
  nothing else, which is one pass over what is already stored. One holding neither has to
  be loaded again, because there is nothing for a recover to believe from — the state
  `:belief? false` leaves a foreign dialect in. The banner reads `:recoverable?` off the
  store and says the one that applies; telling the first case to reload would cost it the
  whole load a second time.

**And the second condition is read-only.** The banner explains an *answer*; a write into
the same state is a different matter, because an answer can be re-asked and a record the
store keeps cannot be taken back. Every definitional check the assert entry point runs — arity,
arg, genlArg, interArg, declaration consistency, disjointness, functionality,
asymmetry — reads `jtms/in?`, so over an empty network all of them match nothing and pass
vacuously, and nothing re-runs them afterwards: `recover` does not, and its closing settle
binds `settle/*rebuilding?*`, which turns the settle's reports off. So a KB in this state
**refuses writes by name** (`:unrecovered-kb`), naming the same repair the banner does —
`recover`, or `reindex` when the index is derived and so opened empty, which is also the
state in which every assert mints a second handle for a sentence already stored.
`vaelii.core/*write-unrecovered?*` is the opt for a caller who wants them anyway and has
read what it gives up. This is the browser's own rule one layer down: the caveat tells a
reader what is provisional, and `writing` below refuses the write rather than caveating it.

The entry cards on `/kbs` name what switching gets you rather than offering one button
for two different answers: *Switch to* for a finished KB, **Browse as it loads** for one
still arriving, **Browse what landed** for one that stopped part-way — which is usually
the reason to have stopped it.

**The reads open, the writes refused.** A KB can be read while a job fills it; it cannot
be *written* while one does. A store mutation lands atomically, so a reader beside the
job sees a consistent prefix — but two interleaved writers are not serializable at
all ([storage.md](storage.md), the single-writer contract), and the job is already
this process's writer. `write-refusal` asks a third question beside that one and the
origin check, and it is the banner's second condition arriving here: a KB whose belief
was never built is refused too, because the engine's entry points throw `:unrecovered-kb` for
one and a route that let the exception out would answer an error status — which is the
silent no-op the whole page shape exists to avoid. So every route that changes a KB's
content goes through **`writing`** or **`writing-job`**. `writing` guards `/demo`,
`/reasoning`, `/sandbox/reset`, every extension's `:write` route and `/edit/preview`, which
reads by really asserting and rolling back, and is therefore a writer for the duration.
`writing-job` is the same guard for a write that *is* a job (below), and guards POST
`/assert`, `/edit` and `/retract`, `/chain` and POST `/funnel`. The last two submit the same
chaining run and differ only in the page it lands on. `/kbs/load`, `/kbs/unload`, `/kbs/activate` and
`/jobs/cancel` are **not** guarded: they write this process's registry rather than a KB,
and cancelling a job has to stay reachable precisely *because* one is running. A job does not go
through `writing` either: it takes the monitor on its own thread, and a request that waited for the
job inside the monitor would hold the lock the job needs and time out every time. `/kbs/unload`
still hands `catalog/unload!` the write monitor, because *releasing* an entry is the end of
a KB's stores: a synchronous write already inside the monitor has to finish before they go
rather than interleave with the clear, exactly as the export route's does. A write still
waiting for the monitor enters after the release, so `writing`, `writing-job` and `POST /op`
ask again once they hold it (`late-refusal`): a KB the unload released
(`catalog/released?`) refuses the write, and so does a KB an export started walking while
the write waited. A chain holds that
monitor for its whole run, so `unload!` asks the job registry before it takes the monitor
and refuses `:still-writing` for the KB a job writes, naming the job, rather than waiting
for the chain to end ([catalog.md](catalog.md#unloading-never-deletes-an-on-disk-kb)).

`/kbs/load` is the one KB write that runs outside this monitor altogether, and that is
deliberate: a loader opens brand-new stores nothing else can name yet, so there is no KB on
screen for it to interleave with, and its `:writes` claim in the job registry is what keeps
it the only writing job for as long as it runs.

The refusal renders as a **page**, not an error status, for the reason a catalog refusal
does: an error status leaves htmx not swapping at all, so the write would look like it
silently vanished. It **names the job holding the writer** and links to it, since
"something else is writing" is not an answer a reader can act on. The check is narrow on
purpose — it asks about the KB this request would actually write, so loading a second KB
in the background never stops you writing to the one on screen.

**And it names the KB it judged**, which is not the same as naming the active one. The
entry point derefs the holder once and hands that KB to the refusal and to the write, precisely
because `/kbs/activate` can re-point it at any moment — so the entry that is active by the
time the page renders is the one KB the refusal can be sure it is *not* about. Every arm
reads the resolved KB's own name.

`/kbs/export` is not guarded either, for a third reason: it writes the *filesystem*
rather than a KB, so a load filling some other KB is no reason to refuse it. What an
export cannot survive is the KB it is walking being written, and that exclusion runs
both ways: `catalog/export-entry!` refuses to start while a loader writes the KB, and
while the walk runs `write-refusal` refuses the write routes for that KB
(`catalog/exporting-kb?`, asked by identity — the job claims no writer, so the claim
registry cannot answer for it). The export job also takes the write monitor before it
walks, so a synchronous write already inside the monitor finishes first rather than
interleaving, and one still waiting for the monitor is refused by the check it makes once
it holds it ([catalog.md](catalog.md)).

It takes it as a **barrier** and not as a hold, which is where it parts company with a
chaining job. A chain writes the KB, so it keeps the monitor for its whole run and every
synchronous write waits — a write to **any** KB, since the monitor is process-wide, so a
chain on one KB parks a write to the one on screen until the chain ends or is cancelled. An export writes no KB, and both `write-refusal` and `unload!`
already refuse for the walk's whole duration — so the only thing left to wait for is the
write that slipped past an entry point in the moment before the job was submitted. Holding it
across the walk instead parks every later `/kbs/unload` on a Jetty worker for the length
of a multi-minute dump, with no page and no progress, on ring-jetty's default pool of 50.

### A parameter the page cannot read is a 400, not a default

A request parameter arrives as a string, and reading an unreadable one as "absent" gives
every route a *second* meaning for a typo — one it then acts on without saying so.
`?max-derivations=abc` is the sharp case: absent, that parameter means **no bound**, so a
mistyped one ran the fixpoint unbounded. `?d=abc` took the search page's default depth,
`?calc=rcc9` drew a different algebra's matrix under the name that was asked for, and the
assert form's `strength` was tested for presence alone, so any value at all — including
`default`, which a caller could send meaning the opposite — asserted `{:strength
:monotonic}`.

So each is validated and each refusal is `bad-parameter`: **400**, rendered as a page (the
chrome is how a reader who hand-edited a URL gets back), naming the parameter, quoting the
value and saying what would have been legal. The rule holds for every parameter a route
reads, one reading per parameter: **absent keeps its default, and a value that does not
read is the 400**.

- A **goal** (`q` on `/levels`, `/inference` and `/provers`) or a **term** (`q` on
  `/term`, `/assert` and `/edit`) that does not read as EDN. A goal that reads and is not
  a sentence — a bare symbol — still gets the page's own guidance, since the value was read.
- A **context** (`ctx` on `/levels`, `/inference` and `/provers`) that does not read, or
  reads as something other than a symbol: `42` names no context, and read as absent it
  would ask every context at once.
- A **handle list** (`handles` on `/edit`, `/edit/preview` and `/retract`) with any element
  that is not a whole number, and a **path id** (`/sentex/:id`, `/why/:id`,
  `/justification/:id`) that is not one. Dropping the element would leave `/edit` a save
  against fewer handles than the reader selected, and a save against none asserts the text
  as new.
  A handle that reads and names nothing stored is `check-edit`'s `:unknown-handle`, shown
  in the editor with nothing written (below); an id that names nothing is the page's own
  "No sentex #n", quoting the number.
- A **choice** outside what the page offers: `do` on `/demo`, `id` on `POST /reasoning`
  and on `/reasoning/verdict` (and an `ms` there that is not 1 to 120000),
  `variant` and `compression` on `/kbs/export` (the form is rendered from the same table
  the route checks), and `scale` on `/caches/scale` when it is not a finite number 0 or
  more.
- A parameter a route exists to act on has **no default**, so its absence is the same 400:
  `handles` on `POST /retract`, `id` on `/jobs/cancel`, `/kbs/load` and `POST /reasoning`,
  `key` on `/kbs/unload` and `/kbs/activate`, `do` on `POST /demo`, `scale` on
  `/caches/scale`.
- A value that reads and names nothing the catalog holds is said on the page, not refused:
  `/kbs/load` with an unknown `id` shows `load-source`'s `:unknown-source` message, which
  names the ids there are, and `/kbs/unload` and `/kbs/activate` with an unknown `key` say
  that no loaded KB has it.

A form's own fields are the one exception, and a deliberate one: the assert form's
context and sentences, and the editor's text, are checked by the form and answered in it —
the problem beside the line, the reader's text intact, nothing written — because a 400
page in place of the form would discard what the reader typed.

A write route reads its parameters **before** it takes the write monitor, so a refused
request holds no writer and writes nothing. `/find` answers a pattern it cannot use with its
own 400 page in the search's words: a pattern holding regex syntax longer than
`pattern-cap` (128) says it is too long and names the cap, and one that does not compile,
or whose match overflows the stack, says it is not a valid regular expression. Any other
failure of the read (a store fault, an attached daemon that does not answer) is logged and
shown as "Search failed" with its message, on a 200 page.

A 400 is a page, and a page's own form can send a value its route refuses — an unbalanced
paren in the goal box. htmx swaps only a 2xx unless told otherwise, so `vaelii.js` swaps a
400 whose target is `#main`, the page region every page-level form and boosted link
targets. A continuation sentinel and the editor panel target themselves, and keep what they
hold. `?d=` is held to the range its own form
declares — `debug-depth-max`, the number the `<input max>` is written from — because a form
offering 12 beside a route accepting any depth is a control that describes nothing. An
*empty* control is the control not being submitted, and still takes the default: what is
refused is a value, never an absence.

`/levels` and `/levels/rows` refuse one more thing, and it is a value their own context box
will send: a **query context**. `CxEverything`, `CxInference` and `CxNothing` are readings
rather than places ([contexts.md](contexts.md)), and the levels read through entry points that do
not resolve one — so the engine answers `:unsupported-context`, which this handler stack
has no exception middleware to render, and Jetty answers 500. Checked before the read, it
is the same 400 page, naming the context and the three that are not places. The fragment
route answers it too rather than an empty list: htmx swaps only a 2xx, so a reader
scrolling keeps the rows they had.

`&offset=` is capped rather than refused when it is too large. A continuation cursor is
*arithmetic* — `/find/rows` asks the term-name set for `offset + find-cap + 1` names — so an
unbounded one overflows that addition into an `ArithmeticException` and the same 500. One
ceiling in `->offset` covers all seven continuation routes, a billion rows past anything a
sentinel writes. An offset past the end is not a bad request but a cursor pointing past the
last row, and the answer to that is the empty page it already gives.

**A continuation route answers the empty fragment where a page answers 400**, for an
`&offset=` that is not a whole number 0 or more and for a goal, context or level it cannot
read. htmx swaps only a 2xx into a sentinel, so a 400 would leave the sentinel in place to
fetch the same request on the next scroll; the empty fragment ends the list there. Read as
the start, an unreadable offset would append the first page again to the list being
scrolled.
The query context above is the one refusal a continuation answers with the 400 itself,
since it is a value the page's own context box sends and the rows already on screen are
the answer the reader keeps.

## Page loads that read long

A page is a read, and over a KB of millions of sentexes some reads run for minutes or for
hours: `/funnel` folding in `violations`, or a sentence layout colouring every term it shows.
A read cannot be stopped from outside, since interrupting a thread inside a disk store's
read closes the store's file channel. Before this, each reload of a slow page started
another read of it beside the first, and nothing showed what was running.

`vaelii.browser.inflight` guards every **page load**: a GET that is a plain navigation or an
htmx boosted one. A part of a page fetched on its own (a panel, a card's verdict, a poll)
has its own place to land and is not guarded.

- The read runs on a thread of its own, and the request waits for it
  `vaelii.browser.detach-ms` (5 s). A page done by then is answered as usual.
- Past that, the answer is a **Still reading** page naming the address and how long it has
  read. It polls `/inflight/poll` every 2 s, and once the read is done it reloads the
  page, which is answered from the finished read.
- A second load of the same address in the same session while the read runs **joins** it
  instead of starting another. The read always computes the whole document, so a boosted
  load and a plain reload share one read.
- A finished read nobody was waiting for is kept 5 minutes for the load that comes back for
  it, then dropped.
- `/jobs` lists the reads running under **Pages still reading**: the address, how long it
  has read, and the innermost engine frame its thread is in.

A read still runs to its end. Restarting the browser is what stops one.

## Whole-KB lists

`/stats` holds one table row per list, and each list holds one kind of thing across the
whole KB. On a corpus of millions of sentexes each is a walk of minutes, so a page load
reads no list. Defeats and Contradictions show the stored `defeat` and `contradicts`
counts, one index read each. A stored `defeat` count of zero proves that list empty, so
its row offers no button. The `contradicts` count does not prove the same, because
`conflicts` also reports inert tuples. A row's button runs its list as a job, and a run
that comes back empty answers with `/stats` and a note, so the reader needs no way back:

- **Defeats** reads the believed `defeat` sentexes (`sentexes-with-functor`), each naming
  the sentex it takes out of belief at its context.
- **Contradictions** is `contradictions` followed by `conflicts`, each row tagged
  `dilemma` or `conflict`, both read with `{:grounds? false}`: the rows do not show the
  grounds, and reading them is a taxonomy walk an entry, which over tens of thousands of
  clashes costs far more than the two reads alone.
- **Unary predicates without a genl** reads the stored members of `unary_predicate` and
  of each of its subtypes (`specs`) off the index (`stored-first-args`, one read a
  subtype), and keeps those whose direct genls (`direct-genls` with no context) are `thing`
  alone or nothing and whose membership is believed (`isa?`). `thing` itself is left
  out.
- **Held facts and rules** is the `:inert-argument`, `:inert-rule` and
  `:forced-conclusion` entries of `violations`: every stored fact and rule held out of
  belief for a failed argument constraint, and every firing held void at a
  forced-monotonic conclusion, each fetched from the record store. It is one read and
  reports no progress inside it, so a cancel lands when it returns.

A list job writes nothing, so it claims no writer and runs beside a write. It reports
progress every 1,000 sentexes and stops at a report when cancelled; it is never
interrupted, since an interrupt inside a disk store's read closes the store's file
channel. Its rows ride in the job's summary metadata, so the jobs screen prints a count,
and they are kept for the hour a finished job's report is. Each row links its list's last
run over the active KB. `/lists` answers with the `/stats` page.

## The health report

`/quality` renders `kb-quality` ([quality.md](quality.md)): the seven readings about the
knowledge, in the order `quality-report` prints them and under its headings, one
region each. Every figure on the page is a field of the reading. Every listed rule,
declaration and rule pair is a sentex row linking `/sentex/:id`, both rules of a covered
pair and of a clash pair included, and a list the reading capped ends with a `showing n
of N` line whose `N` is the reading's own count. `/stats` keeps the run ledgers
(contradictions, conflicts, violations, `exposed-clashes`) and links `/quality`; neither
page repeats the other's figures.

A page load reads no reading. The button runs `kb-quality` as a `:quality` job, which
claims no writer and so runs beside a load. The button waits 5 s for it, as a list's
does, because a reading of the 4,942-sentex starter KB took 616 to 1,012 ms on a box at
load average 58, past the 250 ms fast path. A reading that finishes inside the wait is
answered with the page; a longer one is answered with `/jobs`, and `/quality` shows the
job's phase and fills in when it settles. The job hands
`kb-quality` its progress fn as `:on-progress`, so a cancel throws at the next phase
report and the job files no reading; the page then says the last run filed none, and
shows the reading before it, if there is one. The job is never interrupted, for the reason
a list job is not.

The reading is the job's return value, held in the jobs registry like a list job's rows:
for an hour, among the newest 100 settled reports. The page shows the newest finished one
whose catalog entry is the active KB's.

Under `--attach` the daemon serves `kb-quality` and runs the census in its own process.
`:on-progress` is a function and does not cross the wire, so the job reports no phase,
and a cancel from the browser cannot stop the daemon's loop: the page and the job's card
say so in place of a cancel button.

## A type's whole closure

A type's page draws a few rows of its neighbourhood each way. **All genls** and **All
specs**, under that graph, open `/closure`, which draws one direction whole: the types
reachable by `min-genls` (or `max-specs`), so no arrow is one two others imply. A context's
page opens the same picture of its `genlCx` ancestor set (**All ancestor contexts**,
`min-context-parents`) or descendant set (**All descendant contexts**,
`max-context-children`). Each type
sits on the row of its longest path from the term, laid out as the term page's rows are,
so an arrow spanning rows bends around the boxes between. In a well-built taxonomy every genl
closure narrows to `thing` alone on its top row, a diamond, and a spec closure only widens
downward, a triangle; a different shape points at the edges to read. The walk is
breadth-first and stops at 250 types, the nearest by steps, and the page then says "more
than". Below the picture the same types are listed row by row. The orientation control
inside the picture draws it left to right ([Turning the layered drawings on their
side](#turning-the-layered-drawings-on-their-side)).

## A sentence across contexts

`/vantage?ctx=<context>&q=<pattern or term>` draws what one sentence reads as from several
contexts. A pattern `q` reads the stored matches of `q` and of its negation in every
context (`sentexes-matching` at `CxEverything`). A term `q` reads every stored sentex
holding it (`find-sentexes`). Each read takes its first 500 matches.

The drawing holds at most 12 contexts: `ctx`, then the contexts `ctx` sees that store a
match, then the contexts that see `ctx`, breadth-first down `max-context-children` and each
level in print order. An arrow runs from a context to each drawn context it sees with no
drawn context between, and the rows are laid out as the [closure drawing](#a-types-whole-closure)'s
are. An arrow that is not a `min-context-parents` step is labelled with how many contexts
it passes.

Each context is a card. A card lists the first 8 matches stored in a context it sees, by
text and then by where each is stored, and each row's note names three things:

- where the sentex is stored: `stored here`, or `from <context>`;
- how it came to be: `stated` for a premise, `copied from <context> by <informant>` for a
  conclusion resting on the same sentence stored there, `derived` for another conclusion,
  and `a rule` for a rule (a record that is neither);
- how the card's context reads it, from `belief-status` at that context: `believed`,
  `hidden by the except in <context>`, `defeated by the defeat in <context>` for a placed
  defeat the card's context sees and believes, `withdrawn: no support holds here`, or
  `not believed: <reason>` with `why-not`'s reason for a record the JTMS holds OUT.

A row the card's context believes is solid, violet for a premise, green for a conclusion
and an ink box for a rule, as in the [proof drawing](#the-proof-tree). A row it does not
believe is dashed. Each arrow label is moved clear of every edge, node and label placed
before it (`svg/clear-labels`), as the proof drawing's are.
Each row links to its sentex page, and each card to its context's term page. The caption
counts the ancestors left out for storing no match, the descendants past the cap, and the
matches stored where no drawn context sees them. A card past 8 rows ends with how many it
left out, and the list under the drawing holds the same rows as text.

| Case | Stated | What the cards show |
|---|---|---|
| an except | `(except (ist CxStory (dog Rex)))` in CxDream | the row solid in CxStory, dashed in CxDream as `hidden by the except in CxDream`, and each conclusion resting on it `withdrawn` there |
| a lift | `(decontextualized_predicate termCodeOf)` | the CxUniverse copy in every card, `copied from CxLedger by decontextualized_predicate`; a context stating the denial lists both polarities believed |
| time slices | `(ist (CxTimeFn CxTracker (MonthFn 2026 9)) (statusOf Pr1 Draft))` | each month slice reads its own status and the year slice's facts, and not the other month's status |
| labelings | `(do/label CxDinner CxSeating)` | each labeling context lists its own truth values, dashed `not believed: unsupported`: a labeling's content is stored and never believed ([solving.md](solving.md)) |
| a placed defeat | `(not (able Pip flying))` in CxScene | the conclusion dashed `defeated by the defeat in CxScene` in CxScene and solid in CxOtherScene |

The drawing shows no justification step; the [proof drawing](#the-proof-tree) does. A
context outside the drawn set is not read for belief, so a sentence's reading there is
absent from the page rather than inferred.

## Long work as jobs

Three things here take minutes rather than milliseconds — filling a KB from a corpus,
writing one back out, and joining every rule over everything stored — and every edit of a
KB's content can, since one settle on a large KB runs for minutes. They are **one
mechanism** (`vaelii.browser.jobs`) with one status vocabulary, one progress reading and one
cancel. `/jobs` is that registry rendered; the `/kbs` panels are the same registry
filtered to the two kinds that belong beside a KB, which is why neither is a second list
of anything.

    :running → :cancelling → :done | :cancelled | :failed

`:cancelling` is the state between the request and the stop. `jobs/cancel!` sets a flag
and returns; the work stops at its next progress report, which for a phase that reports
none (opening a large store scans its whole record log before it says anything) can be a
while. An entry on `/kbs` wears its load's status, so the two never disagree about what a
load is doing.

It answers **whether there was a run to stop**, which is not the same question as whether
the registry still holds the id: a settled job keeps its report there for an hour, so the
reader who clicks stop the moment a run finishes gets false, and `/jobs/cancel` says
nothing happened rather than reporting a cancellation over work already done.

**The 250 ms fast path is the detail that makes this usable.** A job that settles inside
`jobs/fast-path-ms` is answered with its *result* — `/chain` on the shipped schema still
answers with the `/stats` page and its derivation count, exactly as it did when it was a
synchronous request. Only a run that outlasts that time window is answered with the jobs screen.
Without it every small operation acquires a spinner and a second round trip, and a tool
where that is true feels slower than the one it replaced.

**An edit waits longer: 5 s** (`edit-wait-ms`). An assert, a save, a retraction and a
put-back each run as an `:edit` job (`edit-job`), and the reader is looking at the panel
the result replaces, so the result lands there whenever the settle fits in 5 s. One
that does not is answered with a panel naming the job (the editor) or with the jobs
screen (`/assert`, `/removed`); its rows update when the page is reloaded after it
finishes. The rendered answer rides in the job summary's metadata, so `/jobs` and `/op
:jobs` print the summary without it.

**A job outlives the request that started it**, and that is the point: closing the tab
cancels nothing, and reopening `/jobs` finds the run still going. The list is watched by
the same self-terminating htmx poll every other panel uses — which survives a reload,
where a socket does not — and the header carries the running count as an out-of-band swap,
because the header sits outside the region a swap replaces. A finished job's report stays
for an hour, which is long enough to read what it did, and the registry holds the newest
100 settled reports at most (`jobs/max-settled-jobs`), so a flood of quick jobs holds a
bounded number. Every listing read sweeps as well as every submit, so an idle registry
shrinks too. Nothing **unsettled** is dropped, at
any age: forgetting a job releases its writer claim, and a thread that is still running is
still writing. So a wedged job keeps its place and keeps counting — the badge saying a
thread will never return is the truth about the process, and better than a store two
writers took turns on.

**One job writes at a time, and the second is refused rather than queued.** A load and a
chaining run each claim this process's writer, so a chaining run while a corpus loads is
refused with the holder named — a queue would make the second one's timings mean whatever
was in front of it. An export claims nothing: it writes the filesystem, so it runs beside
either. What stops a *request* interleaving with a job is `write-refusal`, above; what
stops two jobs interleaving is the claim.

**Cancellation never interrupts a job that writes a KB.** A thread interrupt landing
mid-cascade on a durable store surfaces as `ClosedByInterruptException` and can leave a
torn write, so a KB-writing job is flagged and left to notice, however long that takes.

Where a job *is* interruptible — one that writes nothing and says so — the interrupt is
fenced at both ends, because a job runs on a **pooled** thread and `cancel!` decides from
one read of the registry. The job's body publishes `:released` under the job's own monitor
as it unwinds, and `cancel!` re-reads it there: past that point the thread belongs to the
pool, and an interrupt sent then would land on whatever ran next — a task nobody cancelled,
unwinding on somebody else's request. The other end is the caller's: the bounded wait for a
job to publish its thread is itself interruptible, and clears the *canceller's* flag on the
way out, so `cancel!` restores it and answers rather than letting an
`InterruptedException` out into the handler that asked. An interrupt is filed `:cancelled`
only when `cancel!` set the job's flag; one from anywhere else is `:failed`.

**Every job settles.** When the arm that files a job's status throws (a second
`OutOfMemoryError` while it builds the status map), the job's `finally` files it `:failed`
and logs it, so the job does not stay `:running` holding the writer claim.

What a stopped run leaves is stated where the run is started: a cancelled chaining run
leaves the conclusions it had already placed, a cancelled load leaves the sentexes that
had already landed, and neither is a corrupt KB — it is the ordinary open-world prefix.

And the card says **how much** landed, because a stopped job has no summary to say it
with: it never reached its return value, so its last progress reading is the only account
of what is in the KB, and it is shown as a count reached rather than as a bar still
filling.

## Writing a KB out

The Export panel on `/kbs` is the return leg of the loop the Available list is the
outbound half of. It writes the **active** KB as a portable dump — the variant
(`records` or `records+index`) and the compression — as a job, so the page keeps answering
and the panel polls itself only while there is something to watch. The report it shows is
the registry's newest export job rather than a slot of its own. The dump goes in a new
directory under the catalog's `write-root`, named by the server; a `dir` the request names
is refused with `:path-not-served` unless `VAELII_REQUEST_PATHS` is on
([catalog.md](catalog.md#where-the-server-writes)).

Two things it says that a bare progress bar would not. A finished job reports **where the
dump went and whether the catalog can see it there**, asked of `catalog/sources` rather
than assumed: a dump written outside `VAELII_KB_PATH` is a perfectly good dump this page
will never offer, and silently not appearing under Available is the confusing outcome. And
when the active entry is an **attached daemon** the form is replaced by a sentence saying
so — its dump would be written on that daemon's host, and a path field that quietly named
a directory on the wrong machine is the one failure mode here worth designing out.

## Backing up a store kept in Postgres

A `:pg-snapshot` store's card on `/kbs` has a **Back up** button, which the browser
confirms first. The store is in two places: its directory holds the index and reasoning
images and the operation log, and a Postgres schema holds the records. The backup is both,
in a new directory beside the store named for the time (`<store>-backup-20261020-163005`,
with `-2`, `-3`, … appended when an earlier backup in the same second holds the name):

| file | |
|---|---|
| `store/` | a copy of the store directory, without its lock file: an APFS clone (`cp -cR`) on macOS and `cp -R` elsewhere |
| `records.dump` | `pg_dump --format=custom` of the schema `index/records.edn` names |
| `backup.edn` | the source, the seal, the time, and the restore commands |

The job seals the KB first, so the images name the records as they stand, and holds the
writer claim and the write monitor until the dump is done, so nothing writes in between.
`pg_dump` reads its schema in one snapshot. A backup that fails or is cancelled deletes the
directory it created, and no other. The card shows where the newest one went, or how a
running one is getting on.

Restoring is by hand and takes the KB offline: unload it, rename its schema aside,
`pg_restore` the dump (which recreates the schema under its own name), put `store/` back in
the store directory's place, and load the store. `backup.edn` lists the commands. The images
open against the restored records, since the dump keeps the fingerprint row they were
sealed against. The dump runs the `pg_dump` on the server process's PATH, which must be at
least the Postgres server's version. The code is `vaelii.browser.backup`.

## What this process is holding

`/kbs` measures **heap** and says exactly what kind of number that is: `catalog/memory`
reports the JVM's `{:used :committed :max}` as a measurement and each loaded KB's
`footprint` as an estimate, kept visibly apart because attributing heap to one of several
resident KBs would mean unloading it and diffing. `/caches` is the other half of the same
question — not what the stores cost, but what the engine holds *beside* them so a repeated
question is not recomputed — and it reuses that strip rather than drawing a second one.

The rows come from **one read**, `v/caches`, over a register every cache-holding namespace
declares itself in at load. Four things about a row, and each of them is there because its
absence would mislead:

- **`:scope` and `:counters` are separate**, and the literal cache is why. Its entries are
  this KB's and its hit counters are global `AtomicLong`s across every KB in the process,
  since they measure the mechanism rather than a store. The page renders the second as
  *rates: this process* under the first; without that, a reader takes another KB's work
  for this one's.
- **`:unit` is on every row.** One cache counts literals, another networks, another
  symbols, another records — a column of bare integers over the four compares nothing.
- **A blank entry count is a cache, not a gap.** The scope-bound ones — the stored-handle
  map, the search step's neighbour memo, the justification dedup index — are built inside
  one run and dropped when it returns, so there is nothing for a page to read between
  them. They are listed with the reason rather than left off, because a list that quietly
  omits them says the engine holds nothing else.
- **A cache in a namespace this process never loaded has no row at all.** No metric-time
  reasoner, no metric-closure row — where a row of zeroes
  would claim a cache exists that does not.

A KB also carries derived state that is deliberately **not** on the page, because it is
not a cache: the memory of a firing the chainer refused, the set awaiting a re-check, the
disjointness and negation ledgers, the reference counts that keep the rule index O(1).
The test is whether the engine could recompute an entry from what is stored — a cache
could, and each of those could not, so dropping one would change an answer rather than
cost a recomputation. The page names them under the cache table, since a reader who
knows they exist and sees no mention of them cannot tell an omission from a judgement.

Every limit on the page is a **wholesale clear** rather than an eviction: past it the
cache is emptied and refilled by demand, because evicting exactly the right entry costs
more bookkeeping than the entry saves. That is the policy worth being able to watch — a
workload oscillating around a limit pays a full rebuild every time it crosses.

**The clear is a measuring instrument.** Clear, ask the same question again, and watch the
miss the second ask no longer gets to skip; nothing is destroyed, since every entry is
derived. So it is POST and origin-checked like any other write and is deliberately *not*
behind `writing` — it moves no belief and holds no writer, and a reader most wants it
while a load is running. It leaves the structural caches alone (the symbol pool, the
compiled relation algebras), and the page names which those are by asking the rows rather
than by hard-coding them.

**A clear reaches the KB it was pressed on, and no further.** The scope split is not only
a rendering question: a row whose rates belong to the process keeps them through a clear —
the entries dropped are this KB's alone, and the hit and miss counters every other KB's
page is reading keep running, since they are a measurement a second reader may be partway
through. The literal cache and the closure neighbours are those rows — their entries go for
this KB alone (or for the step holding them), their counters belong to every KB — and no
other KB loses an entry, a counter or a belief. Zeroing
the process-wide rates is `clear-caches`' `:counters?` option, which the button does not
pass. The page says which rows those are the same way it says which are left alone, by
asking the rows for `:clearable?` and `:counters` rather than by naming a cache in prose
that would outlive it.

**A row that cannot be read says so.** The register is open — any namespace may declare a
descriptor, and the read runs code the reader has never seen — so a read that throws costs
its own row and carries an `:error` the page prints in place of the note. Reported as a
cache that could not answer, never as one that is empty: in a column of dashes those are
indistinguishable, and a page whose worth is highest while something is already wrong must
not be the next thing to fail. A clear behaves the same way, entry by entry.

**A bound that is a dynamic var is read where it is read.** `:limit` accepts a thunk, and
the rebindable bounds — the symbol pool's, and every bound read through `limit-thunk` —
use one. A descriptor is built once, at namespace load, so a constant captured into it is that
constant forever; that is right for a `def` and wrong for a var whose only reason to be
dynamic is that something rebinds it. Reporting the root bound while the engine enforced
another would misstate the one field a reader consults to ask whether a cache is about to
flush wholesale.

**The profiler** is folded in because it is the same subject — this process rather than
this KB. `VAELII_PROFILER` starts `clj-async-profiler`'s UI with the browser and
`VAELII_PROFILER_PORT` moves it off 4000; the call site is a `requiring-resolve`, so it
exists without the dependency, which ships in the `:repl` profile. With the class absent
the page says so plainly instead of rendering a link to a port nothing is listening on.

**One UI, whoever asks.** Both entry points call `start-profiler` and a namespace reload
calls it again, so the state is a `defonce` — and the claim on it is a
`compare-and-set!` rather than a read followed by a start, since two callers at once both
pass a read and then race for the port. A start that *fails* puts the state back: nothing
holds the port, so a later call is free to try again.

**Something links to it.** A diagnostics page with no anchor pointing at it is a page
nobody reads, so `/stats`, `/kbs` and `/jobs` each carry a line here — the three places a
reader asking "why is this slow" lands — and `web_caches_test` asserts all three rather
than leaving them to review.

## What a page costs

The browser is the standing test of the public read surface, so what a page *costs* is
part of what it demonstrates — every `v/…` call is a store read in-process and an HTTP
round-trip under `--attach`.

- **A page is answered as the fragment that lands.** `hx-boost` and the header search
  both swap `#main`, so a request carrying `HX-Request` is answered with the `#main`
  element and a `<title>` (htmx lifts a title out of a fragment to retitle the tab) —
  no head, no header, no editor panel. A request **without** it gets the whole
  document, which is what keeps the browser working with JavaScript off; so does an
  `HX-History-Restore-Request`, since htmx is repopulating a history entry and replaces
  the whole history element with it.
- **A render env (`render-env`) is built once per request** and threaded through every render fn in place
  of a bare KB. It holds the type set (one `v/types` for the page, not one per render),
  whether the answer is a fragment, and a **belief cache**: a listing calls
  `prime-belief!` with the handles it is about to render and `vaelii.core/believed`
  answers them in **one** read, so a page of 60 rows costs one belief read rather than
  60. A handle nobody primed still falls back to a single cached `believed?`.
- **A row renderer takes the record, not the handle.** Every listing already holds the
  sentexes it is rendering; `sentex-ref` takes one. `handle-ref` is the variant for a
  caller that genuinely holds only a handle (a justification's antecedent, a
  contradictor, a `(sentexHandle N)` subterm), and it fetches exactly the one record it
  needs.
- **A rule is laid out across lines, one antecedent literal to a line.**

  ```
  (implies (and (weightOf ?x ?wx)
                (weightOf ?y ?wy)
                (quantityGreaterThan ?wx ?wy))
           (heavierThan ?x ?y))
  ```

  A rule read as one line is a rule read by counting parentheses: which literals are the
  conditions and which one is the conclusion is exactly what a single line runs together.
  One literal to a line separates them, and the indent says which side of the arrow each
  is on. The indent is counted in **characters**, which is exact rather
  than approximate because every sentence on this page is set in the monospace face
  (`--mono`) and the span holding the newlines is `white-space: pre-wrap`; it is the
  printed width of the functor and its parenthesis, the same arithmetic a Clojure editor
  does, and it survives a reader's own font size because both sides scale with it.
  `pre-wrap` rather than `pre` so a line too long for the viewport wraps instead of
  widening the page. Only `implies` and the n-ary connectives break; an antecedent
  literal is a unit, and breaking inside one would be indenting argument positions.

  **The editor lays the same rule out the same way** (`pretty-sentence`), through the
  wrapper that carries a rule's direction:

  ```
  CxSize
  (set/backwardRule (implies (and (weightOf ?x ?wx)
                                  (weightOf ?y ?wy)
                                  (quantityGreaterThan ?wx ?wy))
                             (heavierThan ?x ?y)))
  ```

  A rule opened for editing arrived as one long line where the row above it was laid
  out. The whitespace is not read back — `read-entries` reads EDN **forms** and the save
  diffs by content — so the layout is for the reader and the sentence reaching the KB is
  the one that was there.
- **Parens are coloured by how deep they are nested.** A sentence is a tree printed as a
  line, and the parens are the only thing saying where a subterm ends — `(implies (and
  (weightOf ?x ?wx) …` is three opening parens before the first argument. Every subterm
  is already coloured by its role, so the structure was the one thing on the page with no
  colour at all. The depth counts along the nine-step spectrum from `--rb1` and wraps at
  nine (`paren`, `rb-depths`), so a **matching pair is always one colour** and no pair is
  the colour of the one immediately inside it. In the dark theme, vaelii.com's
  stylesheet draws the same nine in the same order.
- **The light theme moves colour off the text and onto a band behind each run.** The
  light theme sets `--sentence-ink` to `--title`, so every term and paren is the title
  ink. Each run of terms sits on a band mixed 20% from the dark role colour into
  `--bg`. Across a space the band blends over 1.2 em, and its midpoint mixes in 25% of
  the page. The band ends in a pill, or a reverse pill against a paren. `vaelii.js`
  (`paintBands`) writes `sx-term`, the `L-*` and `R-*` end classes and the two neighbour
  fill sources onto each term. `vaelii.css` draws the band, and the dark theme leaves
  the term inline with no band. The numbers are the `--l`, `--lp`, `--ls` and `--rl`
  custom properties in `vaelii.css`.
- **A row is a circle and a sentence.** Every case the badge distinguishes is already
  one colour, so a word beside it says the colour twice: `backward rule` next to the
  purple circle adds nothing to a reader who has the scale and is two words of noise to
  one who is reading the sentence. The reading stays in the `title`, where it costs the
  row nothing; the handle is what `data-h`, the link and the `title` carry; and belief is
  `state-tag`'s, which names the *reason* a row is OUT and says nothing on a row that is
  IN.
- **The badge and the sentence are two boxes, not one run of inline content.** A rule is
  laid out with newlines, and a newline in inline content returns to the left edge of the
  containing block — so with one run that block is the *row*, every line after the first
  starts under the badge rather than under `(implies`, and the context and `[edit]` after
  the sentence ride up beside its first line. The sentence gets its own block
  (`sentex-row`, `.sx-body`), and the indent and the trailing context both count from
  where the sentence starts.
- **A handle inside a sentence renders as the sentence it names.** A meta-sentex points
  at a stored sentence by its handle — `(except (sentexHandle 41))` hides one,
  `(exceptWhen <query> (sentexHandle 41))` guards a rule — and a reader shown the integer
  has been told a sentex is hidden and not which one. `render-form` expands it through
  `handle-ref`, so one branch covers every surface that prints a meta-sentex: a term-page
  row, the sentex page, a preview's `excepts` line. The expansion carries the ids
  already on the path, because the browser reads what is **stored** and a stored sentence
  naming a handle that reaches back to it is a stack overflow rather than a page.
- **A term page shows its taxonomy rather than restating it in prose.** There are no
  Supertypes / Subtypes / Disjoint-with lines. A supertype line renders `genl` sentexes
  the argument groups already list, which is saying twice what the page says once; the one
  reading of a taxonomy the rows cannot give is position, and that is the picture. On an
  imported ontology such a line is also the largest thing the page renders: on the
  OpenCyc import ([kbs.md](kbs.md#opencyc-40-which-you-supply), about 114k types) `thing`
  has nearly every type as a subtype.
  `vaelii.core/describe` answers all six readings — the three closures and the three
  declarations, `:genls-direct` / `:specs-direct` / `:disjoint-maximal` — for a caller that
  wants them ([api.md](api.md)); the page reads two, `:genls` and `:specs`, and only to
  decide which picture to draw.
- **Disjointness is one pass, off the index.** `disjoint?` holds when some supertype of
  x and some different supertype of y are separated. `tax/separating-partners` is the
  enumeration `disjoint?` is the membership test of, so the two cannot disagree, and it
  covers all three ways a separation is declared — `(disjoint a b)`, a shared
  `disjoint_metatype`, and standing beside a sibling under a `(sibling_disjoint C)`
  parent. The types disjoint from the term are then those partners' spec closures: a
  closure read per partner (there are one or two) instead of a `disjoint?` per type in
  the KB. Asking the *store* instead — the `(disjoint ?y x)` and `(disjoint x ?y)`
  sentexes of each supertype, two pattern reads apiece — was 4.3 ms for `dog`, whose
  up-closure is eight, against **0.014 ms** here, and it was `describe`'s single largest
  cost; it also missed the sibling arm, which stores no pair to find. `describe` on `dog`
  went from 7.75 ms to 2.10 ms.
- **A large root extent is counted, not read.** Every group on a term page comes off an
  index read bounded by its answer — except the two extents. Reading a root materializes
  every handle under it before a single record can be taken off it, so on a large store
  the page pays for millions of handles at `genl` or at a large context to render sixty
  rows. So past `extent-defer-cap` (20,000) the group renders its O(1) stored count and
  **nothing else**, and its first page of rows arrives on
  the same `revealed` trigger every later page of it already used — which the largest-last
  extent order had put at the bottom of the page anyway. Under the cap the extent is read
  with the page, as every other group is: a term whose whole extent is six rows shows six
  rows.
- **The remainder walk is bounded on counts, and a context belongs in them.** Only a walk
  can say what the roots did *not* claim, so the term index is walked for at most
  `remainder-scan` (50,000) records — guarded by a lower bound on that index built from
  counts already in hand, since a walk that is going to be truncated is a walk not worth
  taking. The term index is keyed on `kv/sentex-terms`, which is a sentex's indexable terms
  **plus its context**, so a context's own extent bounds its term index below exactly as a
  predicate's extent does. Left out of the bound, a large context's page read
  50,000 records of its term index on every request and discarded them as truncated.
- **The concept graph is bounded before its first read, not after.** Its relation flank is
  read off the index groups the term page built anyway, its taxonomy is probed only where
  the closures the page already read say there is something, and every expansion is spent
  from a hard budget of fourteen a side, six for the rows and eight for the edges between
  them, so the picture's expansions cost at most 56 reads whatever the fan-out. Capping
  what is *drawn* is not capping what is *read*, and a page that draws eight of forty
  thousand subtypes by reading forty thousand looks identical on the shipped schema. The
  radial graph's second hop is bounded the same way twice over: it
  reads at most `ego-scan` (500) matches before ordering them, and it does not expand a
  neighbour whose own argument counts put it past `ego-expand-cap` (2,000) — that read
  unions the scoped roots over an open functor, which a prefix of the answer does not make
  cheaper, and one of them at `isa` took 851 ms.
- **A node label is a term, so it is set in the page's monospace face**, at `--g-label`
  (13.5px) raised by the sheet's `font-size-adjust`. `vaelii.browser.svg/char-w` is that
  used size times the mono face's .6em advance, so a node's width is a width rather than the
  estimate an unknown proportional face forced; the CSS size, the x-height adjust and
  `char-w` move together or the boxes stop fitting their labels. A node is a **box** (a
  3px corner, `.g-box`) rather than a pill: a fully-rounded end eats the width a long term
  needs, and two adjacent nodes read as one capsule.
- **Search reads the vocabulary, never the sentexes.** `/find` filters the index's term-name
  set through `vaelii.core/find-terms`, so it costs the number of distinct terms.
  A query carrying no regex metacharacter is matched as a **case-insensitive substring**,
  so `transitiveinarg` finds `transitiveInArg` and the type-ahead path compiles no
  pattern at all;
  only a query that is actually a pattern reaches `re-pattern`, and only up to a
  **128-character cap**, since the route is reachable per keystroke and, through the
  daemon, by whoever can reach it.

The result, over the starter plus the test-world cast: `/term?q=genl` renders in 22 KB
reads plus one `readable-sentence` call per row it glosses, `/find?q=do` in 2, and the
`/find` fragment is 1,373 bytes against a 3,450-byte document.

## A sentex row

A row is an `.sx-item[data-h]` list item (the term, sentex, and justification pages),
and it is **text**. It carries no selection state, no roving tabindex and no script, so
a press-drag across a sentence selects that sentence and a copy takes the characters the
KB stores. `data-h` is there for one reason: an out-of-band swap after a save addresses
every copy of a row by it.

The one control a row carries is **`[edit]`**, shown on hover or keyboard focus and
holding its space either way, so a page of rows reads as sentences rather than as a
column of controls and nothing reflows as the pointer crosses one. It is an ordinary
htmx `GET /edit?handles=<h>` into the editor panel — a `<button>` rather than a link, so
`hx-boost` leaves it alone and the press beside it stays a text selection.

## Editing sentexes

The browser is not read-only: sentexes can be **asserted, edited, and retracted**. Every
write goes through `vaelii.core/edit!` via the access facade, so each is **one settle**
and works the same in-process or attached to a daemon.

A row's `[edit]` opens the **editor panel**, with **Save**, **Retract** and Cancel. The
panel takes a *set* of handles, so `/edit?handles=1,2,3` edits a batch in one settle —
what a row's control hands it is a set of one. A **term** carries an `[edit]` of its own,
beside its name at the top of its page: `/edit?q=<term>` opens the panel on the head of
the term's most direct index group (`term-edit-cap`, 20), which is the group the page
renders first.

- **Contexts and sentences are interleaved; nothing is bracketed.** A bare symbol on a
  line of its own sets the context every sentence under it is in, a map sets the options
  they carry (`{:strength :monotonic}`, `{}` back to the default), and every list is a
  sentence in whatever is current:

  ```
  CxNaturalWorld
  (dog Muffet)
  (implies (and (parentOf ?x ?y)
                (parentOf ?y ?z))
           (grandparentOf ?x ?z))

  CxValuesGrammar
  (isa Kids life-direction)
  ```

  A page of one context's facts says that context once, and moving a sentence to another
  context is moving one line. A sentence with no context above it is a problem, not a
  guess. `seed-text` writes the panel that way — the handles in the order they were
  named, a context line wherever the context changes, an options map wherever the
  strength does. A rule is shown with its direction/defeasibility as `set/*Rule` wrappers
  (its `exceptWhen` guard is a separate meta-sentex and is *not* carried, so editing a
  guarded rule drops the guard; an `(unknown S)` antecedent is an ordinary literal in the
  rule body and round-trips).
- **The text is read as forms, not as lines.** `read-forms` reads successive EDN forms
  off a `LineNumberReader`, so a sentence may be laid out over as many lines as it needs
  and a problem still names the line the form opens on. Reading stops at the first form
  that does not read: everything after an unbalanced one is *inside* it, so going on
  would report one mistake many times. `read-entries` sorts the forms it answers into
  contexts, options and sentences. `/assert` reads its box the same way, with the form's
  **context field** seeding the first sentence — so a box holding nothing but sentences
  asserts them where the field says, and a context written in the box takes over from
  that line down.
- **Save** POSTs the edited text. The server diffs the sentences against the named handles
  **by content**: a sentence you left alone touches nothing (its handle is untouched, no
  churn), one you changed or deleted retracts its sentex, a new one is asserted. The batch
  that diff produces is then run past **`vaelii.core/check`** before `edit!` is called at
  all, so a save the engine would refuse comes back as a message *beside its line* —
  with the `:type` `assert` would have thrown — rather than as an exception. A line that
  does not parse blocks the save the same way. Either way nothing is written and your
  text comes back intact.
- **Assert** (`/assert`, linked from the menubar, the home page, and every term page)
  is the way in for knowledge the KB does not hold yet: sentences one per line, a
  context, and a checkbox for `{:strength :monotonic}`. Opened from a term page it
  arrives with that term already placed where its role belongs — a predicate or type as
  the functor, an individual as an argument, a context in the context field. Every line
  is checked first and the form is all-or-nothing: one bad line stores none of it, so
  the page is safe to retry.
- **Retract** opens a confirmation that says what will go *before* it goes. Retraction
  is dependency-directed, so the panel lists the named handles **and** the stored sentexes
  that would lose their last witness — computed to a fixpoint from the justification
  graph, the same criterion the sweep applies (a datum goes when it is not a premise in
  its own right and every justification concluding it has an argument that is going).
  The list is what the sweep deletes, not what the reader stops believing: a derived
  sentex that is stored and OUT, defeated by a negation, is deleted by the sweep and
  listed with a dimmed badge. The walk stops at 200 and says so. A named handle derived from something that stays
  is listed under **Stays** with why and a `/why` link: `retract!` takes a premise mark,
  so a derived sentex has nothing to take and an asserted-and-derived one loses its mark
  and stays believed on its derivation (`retraction-plan`). The button counts what the
  write changes, and a selection in which nothing would change has none. Its GET writes
  nothing; only its POST retracts. The answer is read off the store after the settle —
  "Retracted" only when a named handle is gone, "Nothing retracted" otherwise, a named
  handle still stored listed with why — and it deletes every row that is actually gone
  out of band.
- **Copy, Edit and Remove** are on every sentex: as the action bar at the top of its
  page, and as the menu a **right-click on its badge** opens at the pointer (vaelii.js
  fetches `/sentex-actions`, so the bar and the menu are one definition). Copy opens
  `/assert` seeded with the sentence, its context and its strength; Edit opens the editor
  panel on it; Remove opens the retraction's confirmation, which writes nothing until its
  own button is pressed.
- **The term bar** sits under a term's heading: **Rename**, **Copy**, **Remove** and
  **Assert**. Assert is an ordinary link to the assert form seeded with the term; the
  other three each open their confirmation in the editor panel (`GET /term-op`): what it
  does, how many **asserted** sentexes mention the term (`find-sentexes`, walked to
  `term-op-scan`, past which it says "more than"), and a run time estimated from the last
  term operation timed on that KB (50 ms a sentex until one has been). Each runs one of
  `vaelii.core`'s term operations ([api.md](api.md#contract-notes-term-operations)), so it
  needs the KB in this process; a browser reading a daemon gets the panel without its
  button. A term `check-term-edit` refuses as shipped or reserved gets the reason and no
  button. A rename or a copy takes the new name. A pause in typing it asks
  `GET /term-op/name`, which says under the field whether the name reads, is a term
  already, and what `check-term-edit` refuses of the operation it would run. A rename into
  an existing term is `merge-terms!`, and the field says whether the two are
  **compatible**: not disjoint, and both types or both relations of one arity. A run
  estimated past a minute also needs a box ticked that says how long it is, and a rename
  or a remove asks once more in a browser dialog (`hx-confirm`) after its button. The POST
  refuses what `check-term-edit` refuses, then runs the operation as a job. The job's
  `:stop?` reads its cancel flag every `term-op-poll-ms` (200), so a cancel before the
  first deletion rolls the whole operation back. The deletions that follow run to their
  end.
  A remove reads its batch first (`term-edit-plan`) and notes what it retracted in the
  removed list. Derived sentexes follow what they rest on.
- **What a removal took is kept, to put back.** Before a retraction or a save writes,
  the sentences it would remove are read (`removal-rows`); after the settle, the ones
  that actually went are noted in the KB's **removed list** (`vaelii.browser.removed`):
  the sentence as the editor prints it, its context and its strength, the newest 50 per
  KB, in an EDN file per KB under `~/.vaelii/removed/` (`vaelii.removed.dir`), outside
  the store it describes. The file is named by a digest of the catalog entry's key and
  name, and a KB no catalog entry holds keeps its list in memory. `/removed` lists them;
  **Put back** asserts one again through `check-edit` and `edit!` and drops it from the
  list only once the assert went through.
  The derived sentexes the sweep took are not noted: they return with what they rest on.
- **Forward chaining** is a POST form on `/stats`, beside the run counter, the last
  run's derived count, and the violations ledger it fills — so what a load did and what
  it dropped read together.
- **A save re-renders what changed, not the page.** Each retracted handle's row is
  swapped **out of band** (`hx-swap-oob`) — replaced by the row its line became, or
  deleted when the line was deleted. Rows are addressed by their `data-h` attribute rather than by an id, because one
  handle can appear in more than one index group on a term page and htmx's selector form
  of `hx-swap-oob` swaps **all** the matches, so every copy of a row moves. A line is
  paired with a handle **by position** (sentences only — a context line is not one of
  them): the textarea is seeded one sentence per named
  handle, so a line rewritten in place retracts at that position and asserts at it. Only
  that exact coincidence pairs — a line you appended has no row to replace, so it is
  listed in the result panel instead of pretending to be one. The tally and the swaps
  follow what the store holds after the settle: a changed handle that is derived is still
  stored, so it is not counted as retracted, keeps its row (re-rendered when it lost a
  premise mark), and is listed with why it stays, while its line is a new sentence beside
  it in the result panel. The lookahead counts it the same way.
- The writes go through the access facade — `access/edit!` (Save, Retract),
  `access/edit-with-consequences!` (the assert form),
  `access/forward-chain`, and `access/preview`, which stores nothing but holds the
  single writer while it applies a batch and rolls it back. So they work both
  in-process and when the browser is **attached to a daemon** — the daemon is the
  single writer and serializes each one under its lock.
- **Every route checks `Host`, and every write additionally checks who asked.** The
  whole handler sits behind a `Host` allowlist derived from the interface it is bound
  to (`guard/wrap-host-allowed`, the same guard the daemon serves behind): on the
  loopback default only loopback names are answered, and anything else gets 400. That
  is what closes **DNS rebinding**, the attack an origin check cannot see — a rebound
  name is genuinely same-origin with the attacker's page — and it wraps the reads as
  well as the writes, because a rebound page reads a KB as happily as it writes to
  one, and reading it is what an attacker came for. `VAELII_ALLOWED_HOSTS`
  (comma-separated) overrides the list for a setup that legitimately presents another
  name — a reverse proxy preserving the original `Host`, a local alias. A request
  with **no** `Host` header passes: every browser sends one, so its absence marks a
  non-browser client with no ambient browser context to ride.
  The second layer is the write guard. Eleven routes go through it, and every
  extension's `:write` route besides: four through `writing` above — `/demo`,
  `/reasoning`, `/sandbox/reset`, and `/edit/preview` (a writer for the length of the
  rollback it does) — and seven through `writing-job`: the edits `/edit`, `/assert`,
  `/retract`, `/removed/restore` and POST `/term-op`, and `/chain` and POST `/funnel`,
  which submit the same run from either page. An extension's
  `:post` route gets the origin check alone. Nothing authenticates them, so each compares the request's
  `Origin` (falling back to `Referer`) to its own `Host` and answers 403 on a mismatch.
  A browser sets that header on a form or fetch
  POST and a page on another site cannot forge it, so another tab cannot drive the
  editor. `Origin: null` — a sandboxed frame — is a real origin claim that matches
  nothing, and is refused. A request carrying **neither** header is a non-browser
  client with no ambient context to ride, and passes — the same carve-out for the
  same reason.
  A third, smaller one sits outside both: **a request body past
  `guard/max-body-bytes`** (`VAELII_MAX_BODY_BYTES`, 16 MiB by default) is refused with
  413. It is `guard/wrap-body-limit`, the same ceiling from the same variable the daemon
  holds ([operations.md](operations.md)), and it wraps *outside* `wrap-params`, which
  slurps a form body with no ceiling of its own.
  No destructive path is reachable by GET: `/retract`'s GET renders the *preview* and
  `/chain` has no GET at all, so a link, a prefetch, or a crawler cannot change the KB.

## Validating before writing

`vaelii.core/check` is `assert`'s own check chain run for its answer instead of its
effect — the same functions in the same order, reporting each failure under the `:type`
keyword `assert` would have thrown, storing nothing. The browser is its first caller:
every write form — the editor's Save, the assert form and the retract POST — runs `check-edit` over the batch it is about to apply and
renders the problems against the lines that produced them, so the reader sees
`line 2 · not-ground · not ground: (parentOf Tom ?x) contains a variable` instead of a
stack trace. It adds no work when the content is fine, and the alternative — attempt
the write and catch — writes the good half of a batch before failing on the bad half.

## Extensions

A library adds pages to the browser without the browser naming it. `vaelii.web/register-extension`
files a map under a name — a lower-case keyword, which becomes a URL segment — and every
request reads the registry, so an extension registered after `start` is served from the
next request, and `unregister-extension` takes it out the same way. The browser registers
none by itself.

```clojure
(require '[vaelii.web :as web])

(web/register-extension
 :notes
 {:routes     [["/ext/notes/count" {:get (fn [env _req]
                                           [:p (vaelii.core/sentex-count (web/local-kb env))])}]]
  :term-panel (fn [env term] [:div [:h3 "Notes on " (web/term-link env term)]])
  :on-start   (fn [] (println "notes ready"))
  :stylesheet "notes/notes.css"     ; classpath resources
  :script     "notes/notes.js"})
```

| Key | What the browser does with it |
|---|---|
| `:routes` | serves each `[path methods]`; every path sits under `/ext/<name>/`, so two extensions, or an extension and a page of the browser's own, never claim one path |
| `:menu` | `[[label href] …]`, links in the menubar on a line of their own under the browser's own items, in name order; each `href` sits under `/ext/<name>/` like a route |
| `:term-actions` | `(fn [env term] hiccup)`, drawn beside the heading of every term page, in name order: links, or forms posting to the extension's `:write` routes |
| `:term-panel` | `(fn [env term] hiccup)`, drawn last on every term page, in name order |
| `:on-start` | `(fn [])`, run when `-main` or `dev-repl` starts the server; a hook that throws is logged and the others still run. Work that must not delay the bind starts its own thread |
| `:stylesheet`, `:script` | classpath resources, served at `/ext/<name>.css` and `/ext/<name>.js` and linked from every page's `<head>` (the script deferred) |

**The guard is the method's, not the handler's.** A route's methods are `:get`, `:post`
and `:write`, each `(fn [env req] …)`. `:get` runs as written. `:post` gets the origin
check every POST here gets, and a cross-origin one is answered 403 before the handler
runs. `:write` is a POST that runs under `writing` — the origin check, the refusal states
(a KB still loading, being exported, or never recovered) and the write monitor — with
`env` over the KB the guard judged. So an extension cannot forget either check, and a
handler that previews (`v/preview` asserts and rolls back) is a `:write` like one that
stores. A route naming both `:post` and `:write` is refused, since both are a POST.

A handler answers hiccup, which the browser sends as a fragment, or a ring response map.
A fragment suits a route the extension's own markup loads into a target. A route a reader
opens from the menubar, the address bar or a bookmark answers `(web/page req title body…)`
instead. That call draws `body` inside the browser's header and menubar on a plain
request, and answers the `#main` region alone when htmx asks, as the browser's own pages
do. A handler mounted in front of `vaelii.web/handler` rather than registered calls it
the same way, since it reads nothing off `req` but the htmx headers.
`env`, the render env, is the value every page renders from — opaque but for `:kb`, the KB it reads, and
`:sandbox`, this session's scratch context. The shim publishes the helpers an extension
renders with, each the one the browser's own pages call:

| Helper | |
|---|---|
| `local-kb` | the in-process KB behind `env`, or nil under `--attach` — the check before work that needs the KB in this process |
| `read-form` | a request parameter read as EDN, nil when it does not read |
| `render-form`, `term-link` | a sentence or term as every page draws it |
| `consequences` | the panel the editor's lookahead renders, for any batch ([Editing sentexes](#editing-sentexes)) — from a `:write` route |
| `stored-sentexes` | what a write stored and what followed from it ([What followed from a commit](#what-followed-from-a-commit)) |
| `page` | a ring response drawing hiccup as a page of the browser, whole or as `#main` by the request |

A malformed map is refused at registration with `:unknown-option` naming what is wrong —
a bad name, an unknown key, a path outside the prefix, an unknown method — rather than
surfacing later as a page that never appears.

## The proof tree

`/sentex/:id` shows one hop: the justifications that conclude a handle.
`/why/:id` shows the whole argument — `vaelii.core/why` returns the justification graph
down to the premises, each handle once, with each justification's rule lifted out of its
antecedents and read back in the author's variable names. The page draws the graph as a
tree from the root. Each derived node is a `<details>` (the first three levels open,
deeper branches one click away) whose branches are its justifications. A derived node
expands at its first occurrence in content order; a later occurrence, whether a shared
antecedent or a cycle back to an ancestor, links to that one (**shown above**), so the
page grows with the graph and not with the number of paths through it. A derived node
first reached 64 levels down continues as a tree of its own after the first (**continued
below**), so the nesting the renderer recurses through stays bounded on a chain of any
length. A branch ends at
a **premise** (with the strength it was asserted at) or at a node that is not believed,
which links back to the sentex page where `why-not` answers instead.

**Above the tree the page draws the same graph**, top-down by default and left to right
with the orientation control ([Turning the layered drawings on their
side](#turning-the-layered-drawings-on-their-side)). The conclusion is on the top
row. Under each derived sentence are the justifications that conclude it, each labelled
with the rule it fires or its informant, and under each justification are its antecedents.
A sentence is one node however many justifications rest on it. Each node sits on the row
of its longest path from the conclusion, as on the closure page. An edge back to an
ancestor, which a cycle of justifications closes, is drawn and moves no row. An arrow runs
from an antecedent to its justification and from the justification to its conclusion. Each
label is then moved clear of every edge, node and label placed before it
(`svg/clear-labels`). Two `blocked` labels on edges whose midpoints sit close together
then keep separate places instead of covering each other or a rule box.

The drawing shows what the tree shows and no more. A stated sentence is violet
(`g-stated`, `--g-stated`), a derived one green (`g-derived`, `--g-derived`), a
justification an ink box on the code background (`g-rule`), and the conclusion has the
centre's fill. A sentence the KB does not believe has a dashed muted box (`g-out`). So does
a justification whose verdict is not `:supports` (`g-blocked`), and its arrow to its
conclusion is dashed and labelled `blocked`. A premise is drawn alone. A derived
conclusion that is not believed is drawn with its stored justifications
(`v/supporting-justifications`), each dashed, its verdict at the conclusion's context
(`v/justification-verdicts`) in its `title` and its antecedents under it. The arrow into
the conclusion is labelled `blocked` or `not believed`. The caption names what holds the
conclusion out, from `v/why-not`: the sentences that defeat it, or the condition its
rule's `exceptWhen` names. A label wraps at 40 characters a line (`svg/sentence-cap`) over at
most three lines, broken at spaces, and is cut only past the third. The node's `title` holds the whole sentence, its context and what
the tree says of it.

The drawing is bounded as the concept graph is. It walks the graph breadth-first from the
conclusion and takes each justification with its antecedents. It stops before the
justification that would take it past 40 nodes, sentences and justifications together,
and the caption then says *showing 20 of 26 sentences and 19 of 25 justifications, those
nearest the conclusion*. A row wider than 720 px wraps onto lines stacked under one
another, as the network and vantage drawings do, so the drawing prints 5.5 inches wide at
73% of its size or more. A throw costs the figure and not the page, as on the term page. The figure is
`<figure class="kb-graph-fig">`, the markup of the term and closure pages' drawings.

**The SVG is the same bytes for the same KB content.** Every row is ordered by printed
sentence and context, never by handle, and so is every node's list of justifications and
antecedents. A label, a `title`, the `aria-label` and the caption carry no handle number,
and a `(sentexHandle N)` inside a sentence is written as the sentence N holds. Only the
links, `/sentex/<h>` and `/justification/<jid>`, name a handle (`web_test`,
`the-proof-drawing-is-the-same-bytes-whatever-the-assertion-order`).

## The Provers page

**`/provers` lists the registry `ask` reads: every prover registered on the KB, in vector
order.** Each row gives the prover's record class, the predicate names it claims, the
predicates it reads to answer them, its cost tier, its completeness claim, and whether it
is a built-in or was registered on this KB. The claimed names come from `support-functors`
for a supporting prover, from the `:pred` of an evaluatable, and otherwise from
`default-prover-functors` for a built-in. Each claimed name and source is a link to its
term page.

**A goal in `q`, with `ctx`, is planned above the registry.** The page renders the same
`query-plan` table `/levels` shows: the provers applicable to the goal, each one's
estimate, which prover runs alone, and what shadows or guards the rest. A goal that does
not read is the 400 of `bad-parameter`; a value that reads and is not a sentence shows
guidance in place of the plan.

**An evaluatable's row gives its arities and result slot.** `:arities` and `:result` come
from the `EvaluatableFn`; a check predicate shows its arities alone, and a result-binding
function adds `binds first`, `binds last` or the slot's index.

**A prover that claims no name reads a stored declaration, a taxonomy property or the
goal's shape.** `default-prover-functors` maps that prover's class to `#{}` because its
`applicable?` decides from content rather than from a functor name, and the page says so
in place of a name list. A prover built through `vaelii.core/prover` names none this map
knows, so its row says that its `applicable?` decides.

**A reading that is a fn is shown as `per goal`.** `:cost` and `:completeness` are
constants for every built-in, for an `EvaluatableFn` and for a `fn-prover` given a
constant; a `fn-prover` whose reading is a fn takes the goal, so the page shows no value.
The registry order breaks the stable-sort tie in the union path and decides nothing else.

**The reads column is the `support-sources` a `SupportingProver` reports.** A `—` means
the prover implements no `SupportingProver`, not that it reads nothing: a prover whose
`applicable?` reads a stored declaration reports no source. A census line counts the
registry by cost tier and by completeness, so the unoccupied `:search` tier is visible.

The page reads `(vaelii.core/provers kb)` through the daemon op `:provers`, so it works
under `--attach`. `add-prover` and `add-evaluatable` append to the registry, and the page
marks each addition `this KB`.

## The sign drawing

**`/signs` draws the sign network of a context above a table of its quantities.** The
page reads `v/sign-reading` ([sign.md](sign.md#reading-out)) and, for the facts the
reading reads, `v/lookup` at level 4: every believed fact of the seven predicates the
context sees. A fact with an argument that is not a symbol is left out, as the reading
leaves it out. Both reads answer whether or not the `:sign` reasoner is registered.

Each quantity is a node linked to its term page. Under its name the node has a sign line,
a trend line or both. A quantity in a `signOf`, an arithmetic relation, a comparison or a
`derivativeOf`'s rate position gets the sign line, and a quantity in a `trendOf` or a
`derivativeOf`'s quantity position gets the trend line. A line lists the signs the reading
leaves possible as `−`, `0` and `+`, in that order. `∅` is a set the reading emptied, and
`unread` is a quantity the reading recorded nothing for, which may take every sign. A
stated sign adds `(stated)` when the reading leaves exactly the stated set, and otherwise
`(stated −)` with the stated signs. The node is violet (`g-stated`) when a fact states its
sign or trend, else green (`g-derived`) when the reading narrowed one, else dashed grey
(`g-out`). A quantity with an emptied set is also boxed in dashed amber (`g-unsat`).

Each arithmetic relation is a small node, `+`, `×` or `a − b`, linked to its sentex, with
an edge from each operand into it and one out to the result. A difference labels its
operand edges `a` and `b`. A `derivativeOf` is an edge from the rate to its quantity, and a
`greaterInMagnitudeThan` an edge from the larger quantity to the smaller, each labelled
with its predicate. Two facts relating one pair are one edge carrying both labels, with a
head at each end when they run opposite ways.

Each connected part is laid out by `svg/layered`. A node's row is its longest path from a
quantity no edge enters, over every edge but the comparisons and over each comparison, in
print order, that closes no cycle. `svg/clear-labels` then moves each edge label that
touches an edge, a node or an earlier label to a clear place beside a segment of its edge.
The parts are packed into rows 720 px wide. The figure's `aria-label` begins `sign network
over`, and the caption names each kind of node and edge the drawing holds and says when
the reading is inconsistent. Above the drawing, an inconsistent reading names the
quantities it emptied. An inconsistent reading is drawn inside a dashed amber frame
(`svg/framed`). The frame's label is text in the SVG: it
says that no sign goal is answered in the context and, when a quantity is dashed, what a
dashed box is.

A network of more than 40 quantities and relations gets a line saying so in place of the
drawing. A throw costs the figure and not the page. Every node, part and edge is taken in
print order, so the SVG is the same bytes for the same KB content apart from the handle in
each operator's link (`web_network_test`,
`the-sign-drawing-is-the-same-bytes-whatever-the-assertion-order`).

**The `ctx` parameter takes a ground context application as well as a name**, since a sign
network over time is stated per slice, `(CxTimeFn CxBath Filling1)`, and `v/sign-reading`
reads an application at the context it names. A value that does not read, or reads as
anything but a symbol or a list, or as a variable, is the 400 of `bad-parameter`, and so is
an application no context function heads. A query context is the 400 of
`unsupported-context`.

## The levels page

`/levels` takes its goal from a text input, as `/inference` does — a goal is a sentence,
not a term, so there is nothing to click your way to. With no goal it documents the stack; with
one it runs all eight levels and shows what each returns, headed by the `escalate`
verdict ("Answered at level 4 `typed`").

The `/levels` page shows what the levels are *for*. Ask it `(genl dog thing)`
against the starter and you see the whole argument at once:

- level 1 returns 25+ unrelated `genl` facts — it retrieves by context and functor
  and **ignores the goal's arguments**, which is exactly why `escalate` starts at 2;
- levels 2–4 return nothing — the edge is not stored, only entailed;
- level 5 derives it from the cached `genl` closure.

Results that come from the store link to their sentex: every result of levels 0–4, and
the level-4 matches level 5 includes. A closure answer at level 5 and every answer of
levels 6–7 is derived, so it renders inline with a `derived` tag and no handle.

The page shows 25 results per level at a time and takes only 26 from each — it relies
on [level laziness](levels.md#laziness) to stay bounded, which is why it calls
`v/lookup` per level rather than `v/explain-levels` (which counts, and so would realize
every answer of every level). The 26th is what tells it to end the list with a
continuation sentinel.

### The query plan sits above the levels

Same two inputs, complementary answer: the levels say what each mechanism *answers*,
the plan says what the engine would *do*. So it is a section on this page rather than a
second form asking for the same goal twice.

For a **single sentence** it is `query-plan`'s prover table — each applicable prover
with its `est-bindings`, its `cost` tier (`:lookup` < `:compute` < `:search`, a
qualitative first-answer tier and not a predicted duration) and its `completeness` *for
this goal*, and whether it actually runs. Applicable is not consulted: when one prover
is complete and no source outside the provers bears on the goal, the engine runs it
alone and every other row reads `shadowed by …`. When such a source bears on the goal
(`provers/shadowing-channels`: a rule concluding the predicate, for one), every
applicable prover runs in the union, and the complete one's row names the channels
it is `guarded by`. Ask it `(genl dog thing)` against the starter and
`TransitivityProver` is the sole complete method, guarded by `rules`, so `FactProver`
runs beside it.

For a **vector**, the conjunctive goal `prove` takes, it is the join order `plan/order`
chose: each literal with the variables already bound when it starts, and three numbers.
**est. matches** is the sound upper bound on the literal's own fan-out under the bindings
the rows above it produce. **rows** is the expected size of the relation the literal
denotes on its own. **plan rows** is the expected size of the plan up to and including the
literal, the number a join was costed in
([inference.md](inference.md#two-estimators-two-contracts)). A literal placed early on a
small *est. matches* whose *plan rows* then jumps shows the cost model wrong about a join
rather than about a literal. **block** is the group of literals it moved with
([inference.md](inference.md#blocks-and-the-law-that-orders-them)). A literal whose
position is operational rather than costed is marked **fixed**: an evaluable may not
outrun what binds it, and a recursive rule's recursive literal stays last. A literal is
marked **cartesian** when it shares no variable with the rest and was ranked behind a
block that does, so the estimate beside it is not what placed it. A disconnected literal
that matches at most once, or whose block the ranking put first, was not held back and
goes unmarked. The eight levels answer about one literal, so a conjunction gets the plan
and stops there, and says so.

### The standing disjointness question

`/stats?clashes=1` runs `exposed-clashes`: every term holding two types some context can
see as disjoint, where each membership was admissible where it was written.

It is behind a control rather than in the page load, and the difference from the ledgers
above it is the point. `settle` reports a clash as it **arises** — the incremental
question, the one an author wants while writing — so a KB that *arrived all at once* has
nothing newly anything, the arising pass sits it out, and every clash it holds is
invisible until something asks. An imported corpus is exactly that case. The answer is
computed on demand and not filed, so the page says it was computed just now rather than
letting it read as one more accumulated ledger.

The violations list beside it names the **run** that dropped each conclusion, because the
ledger accumulates across runs and caps at the newest 1000 — which run a drop belongs to
is not something the reader can infer from its position in the list.

## Long lists continue

A capped list ends in a **sentinel row** that fetches its own next page —
`hx-trigger="revealed, click, keyup[key=='Enter']"`, replacing itself with the rows that
come back. So a tail nobody scrolls to adds no work, and one that is scrolled to is
reachable rather than reported as "N more not shown". `click` is the same request for a
reader who would rather ask, and for a viewport too tall to produce a scroll event;
Enter is that reader's keyboard, and the sentinel is focusable so they can reach it.

These lists cap and continue: an index group on the term page (60
rows), the `/find` results (200), each level on `/levels` (25), one level of either
hierarchy (50), the documented-terms list (50), the contexts-by-size table (25), each of
the three reasoning ledgers (12), and the `/funnel` rules (200, in the funnel's rank
order, which keys on each rule's sentence and so is the same order on every request).
Two lists cap without a continuation. The front page lists the disjointness pairs only
when there are 50 or fewer; above that it shows the 12 types separated from the most,
ranked, and each type's page carries its own separations. The standing-clash list on
`/stats?clashes=1` stops at 50 with a `showing 50 of N` line. The
continuation routes answer bare rows, not pages — `<li>`s, or `<tr>`s where the list is a
real table, since a `<tbody>` may hold nothing else. `hx-target`/`hx-select` are set on the body so every boosted
link swaps `#main`, and both are inherited — so a sentinel says explicitly that it
targets **itself** and selects nothing, and so do the editor's own controls
(`hx-select="unset"`).

### The front page is bounded, and that is not a nicety

`/` is the first page anyone opens against a KB whose size they did not choose — the
catalog will load an ontology with hundreds of thousands of `genl` edges — so nothing on
it may be proportional to the KB.

The **hierarchy trees** open one level at a time. A node with children carries a caret
that fetches them on its first `change`. A `genl` level is the closure's one-step
adjacency (`direct-specs`), which includes the parts a cover declaration installs; a `genlCx`
level is read by binding the parent (`(genlCx ?sub node)`), which the index answers from
the predicate-scoped argument root (the node `[genlCx 2 node]`). Either way the cost
is that node's own fan-out rather than the number of edges in the KB. A `genl` level is
always sorted, and a `genl` node gets a disclosure when `direct-specs` holds a child. A
`genlCx` node gets one when `count-with-arg 2 node` is positive, an upper bound (one O(1)
count per predicate at the slot) that spans every binary predicate holding the node in
second position, so it can offer a disclosure that opens to nothing and never hides a
real child.

The caret is a **checkbox and its label**, not a `<details>`/`<summary>`. A `<summary>`
consumes the click on whatever it contains, so the term inside one toggled the disclosure
instead of opening the term's page — and a term is a link to its page everywhere else on
the site. Here the caret is the only thing that toggles, the term beside it is an ordinary
link, and `.tree-tog:not(:checked) ~ ul.tree-kids { display: none }` does the opening, so
a reader with no script still works the tree. The checkbox's id keys on the edge
(`pred`, `node`), which is what a disclosure *is*: a type reachable by two parents is a
different disclosure under each.

The **flat lists** read their predicate's extent rather than a wholly-open pattern. `(comment
?term ?text)` binds no argument, so the trie fans over every child token at every level: a
`take` would bound the records fetched and not the candidates enumerated, which is a walk
of the whole extent to show fifty rows. Sorting is bounded the same way — alphabetical
order is worth having and adds no work at the shipped schema's size, so a list sorts
when its O(1) count is under a thousand and is in index order, saying so, above it. The
same rule governs a tree level, and where a level was not sorted its sentinel says "show
more" rather than a count it did not pay for.

The **context lattice** is the one thing still read whole, because a root is a context no
edge makes a sub of anything and that is a property of the entire edge set — there is no
partial answer. Past `lattice-cap` edges the page cannot root a lattice, and what it shows
instead is the section below.

### A cap is not an answer: rank first, then cap

Bounding a list stops a page being megabytes. It does not make the page *useful*, and on a
real corpus — an OpenCyc import, whose figures are [kbs.md](kbs.md)'s — the two came apart
completely: fifty of ~13k contexts alphabetically, fifty of ~27k separated pairs, `thing`
→ fifty of ~6,000 subtypes in index order. Each was a short answer to nobody's question —
an arbitrary sample of a long one — and no amount of scrolling fixes it, because nobody
scrolls tens of thousands of pairs looking for the interesting one.

So where a **cheap ranking** exists, the page shows the top of it and says what the whole
is; where one does not, it caps and continues. Cheap is the constraint, and it is a real
one — the rankings taken are the ones the index already answers in O(1):

- **Contexts, by what they hold.** `count-in-context` is one set-size read each, so the whole
  ranking is `n` O(1) reads (~150 ms over ~13k contexts, and past `context-rank-cap` the
  page says it cannot rank rather than spending it). This is the ranking that earns its
  keep: a corpus's mass is not spread evenly over its contexts, and on that import the
  four largest name the subject outright — `CxUniversalVocabulary` around 600k sentexes,
  then `CxGeneOntologyContent`, `CxBaseKB` and `CxComputerSoftwareData` at roughly a
  fifth, a tenth and a twentieth of it. Fifty alphabetical context names said none of
  that. It is the front page's lattice fallback and the whole of the stats table.
- **Types, by how many things they are separated from.** One frequency pass over the pairs.
  Below the cap the pairs themselves are the answer and are listed as before; above it,
  what a reader can use is which types the ontology's partitions are *about*, each linking
  to its own page where its partners are now listed.

And one ranking deliberately **not** taken: ordering the type tree's ~6,000 children of
`thing` by subtree size reads far better than index order — `individual` and
`partially_intangible` instead of `aura_flight` — and measured **a couple of seconds**,
because it is a closure read per child rather than per row shown. The tree stays in index
order and stays lazy. A ranking that costs more than the page is not a ranking the page can have.

The front page also opens with **what the KB is** — sentexes, types, contexts, terms, four
O(1) reads, the question a reader landing on an unfamiliar corpus asks before anything
about its contents. A row of the section titled "Core predicates" is the term's `(comment …)` sentex, clipped to one line with the whole text in its `title`. The section says "Documented terms" wherever the KB has more commented
terms than it can sort: on the shipped schema every one of them is engine vocabulary, and
on an imported corpus there are of the order of a hundred thousand, and calling those core
predicates is a claim the page cannot make.

Measured on an imported OpenCyc corpus of roughly a million sentexes — [kbs.md](kbs.md)
carries the import's figures, and the exact counts move with the profile and the plugin
version — `/` renders **tens of KB in a quarter of a second** and `/stats` **tens of KB in
under a tenth**. What the ranking and the cap buy is visible in what they decline to do:
sorting tens of thousands of separated pairs by name to show fifty of them is a second of
front page, and thousands of context rows beside fifty contradictions — each of those a
pair of whole sentences with every subterm linked — is a megabyte of stats page.

Measured against a synthetic wide taxonomy, the bounded front page holds flat where
reading the whole edge set does not:

| genl edges | reading every edge | `/` |
|---|---|---|
| 47 | ~2 ms | ~3 ms |
| 2,047 | ~19 ms | ~4 ms |
| 8,047 | ~78 ms | ~3 ms |
| 32,047 | ~360 ms | ~10 ms |

The middle column is the reads alone; drawing a node per edge grows the document with the
KB on top of that. The bounded page holds at ~15–22 KB throughout.

**This is the only pagination there is**, so it has to hold at any size — a term with
thousands of sentexes is walkable one sentinel at a time, every row reachable, none
served twice, and the walk terminates. `web_test` proves it over 2400 sentexes on one
predicate: 40 pages of 60, then the sentinel stops, and the handles the walk yields are
compared as a *set* against the group's extent rather than counted.

**A listing is ordered by handle, and that is the ordering by design.** Handle order is
allocation order, so a listing reads oldest-first; the sentex lists, the justification
lists and every index group on a term page share it (`group-order`), which leads with the
term's own `(comment …)` and then falls to context and handle. It is chosen for
exactly one property — paging is a re-slice of the same sequence at an offset, so the
order has to be one a later request reproduces exactly, and a content ordering moves under
every write, which would show a reader who scrolled past an offset a row twice or not at
all. Two things it is not. It is not a **ranking**: the previous section is where the page
ranks, and nothing about being asserted first makes a sentex more interesting. And it is
not a **cap**: nothing is dropped by it, the sentinel walks the whole group, and the count
beside a group's heading is its stored total rather than the page's.

**Past `group-sort-cap` (20,000) a group is not ordered at all** — it pages in the order
the index read it in, which is reproducible for an unchanged store and is therefore the
one property paging needs. Ordering means realizing the whole group and printing a context
per member to show sixty rows: at `genl`, whose predicate extent on a large store holds
millions of sentexes, that cost grows with the extent and is paid twice per page. The same
cap governs the graph's flank prefix (`flank-scan`), where the alternative was sorting
millions of records to pick forty.

### A term page reads from what the term IS to what uses it

**The index groups are in one fixed order**, and the order is the claim the page makes
about them — not a ranking recomputed per term:

1. **the argument positions**, ascending — `(comment dog "…")`, `(genl dog mammal)`,
   `(arg parentOf 1 animal)`. A term sits in an argument of the sentences that *declare*
   it, and those are what a reader arriving at the page came for. Inside the first of
   them the term's own **comment sorts first**: it is what the term says it is, and
   allocation order would otherwise put it wherever it happened to be asserted. Part of
   the sort key, never a row lifted out of the sequence — paging re-slices that sequence
   at an offset, and a prepend would show the comment again at the top of every page;
2. **what a rule concludes about it**, then **what a rule requires of it**. A rule's two
   halves are two groups, because they say different things: the conclusion is about the
   term, and the condition is about whatever the rule concludes. A rule doing both is
   listed under the conclusion;
3. **the deeper nestings** — the term index minus what a root or a rule half claimed;
4. **the extents, last**. `[:predicate-extent]` is every fact written with the term as
   predicate and `[:context-root]` is everything asserted in a context, each a list
   whose first sixty rows say nothing about the term itself.

**The extents are ordered largest-last**, the one place size decides rather than
directness. The bottom of the page is where a list goes on loading as a reader scrolls,
so an extent of millions there is a list they walk into, where the same list above a
short one is a wall to get past.

The `[edit]` beside the heading follows the same order — it opens on the head of the
group the page renders first (`term-main-handles`), which is now the declarations rather
than the extent.

### A term page lists its definitional block

A type's or a predicate's page opens its prose column with the term's **definitional
block**, under the heading **Definition**: one line per part `definitional_predicate`
names, read off `describe`'s `:definitional-block`. A sentence about the term is in the
block when the KB classifies its predicate `definitional_predicate`. The block is a
summary: each sentence it draws is also listed in its index group below it, and the
index groups list each sentence naming the term exactly once. A type lists
its comment, positive and negative examples, kind, parents, siblings and see also. A
predicate lists its comment, arity, kind, parents, argument declarations, relation
properties and see also. The lines follow `predicateDisplayOrder`, which core.txt states as the comment, the
examples, the arity, the kind and then the rest. A line takes the first position any
predicate it shows is named at, and a line none of whose predicates is named follows the
named ones. A definitional sentence about the term that no other line shows, such as one of
a predicate the KB declares `definitional_predicate` and names in no `predicateDisplayOrder`
fact, is on an **other** line, as its handle badge.

A predicate's arity line is the length `relation-length` binds on its tuples, read
through `genl` from a super-predicate as well. It shows the exact length, `≥m` for a least
length `m` (an `arityMin`), and `any` for a least length of at most one.
An `unbounded_arity_predicate` with no `arityMin` shows `any`, never missing, since an
`arity` sentence about it would be ill-formed.

The kind line lists every unary predicate holding of the term (`types-of`), stored or
concluded, definitional or not: `made` lists `origin_type`, and a type marked
`not_assertible` or `closed_extent_predicate` lists the mark. A membership another line
shows, such as `(irreflexive P)` under the relation properties, is not also a kind. A
kind another listed kind is strictly below is left out, as a parent is (below): a
predicate declared `eternal_predicate` and `time_invariant_relation` lists
`eternal_predicate`. Then a kind that knowing the arity implies is left out, since the
arity line says the same, and the block has no arity class line. Such a kind is an
`arity_type` such as `at_least_binary`, a class `predicateTypeByArity` or
`functionTypeByArity` maps to a length such as `binary_predicate`, or the intersection of
an `arity_type` with `predicate`, `function` or `relation` such as
`unbounded_arity_predicate`. An `intersection` fact states such an intersection, and so does
a believed rule of any direction that concludes the kind from exactly the `arity_type` and
the kind of relation. A kind below one of them by `genl` alone stays:
`invertebrate_class` is below `unary_predicate`, and `arachnid` lists it.

A line of several values lists them on one line, comma-separated: the examples lines
list each example, a string quoted or a quoted form drawn, as the kind and parents lines
list their terms.

A sentence line draws each `(P term)` sentence as its predicate `P`, linked, as the kind line
does, and any other sentence as its handle badge. So a predicate's relation properties,
its `algebraic_predicate_property` sentences, show `irreflexive` as a term, and a
per-position one such as `(functionalInArg P 2)` as its sentence. A `(Q P)` property
another shown `(R P)` is strictly below by `genl` is left out: `(equivalence_relation P)`
stands for the `reflexive`, `symmetric` and `transitive` sentences its rules derive. The argument declarations
are the predicate's `wff_predicate` sentences. The argument constraint chokepoint
`res/arg-constraints` reads some of them, and `args` and `argN` are sugar stored as one of
those. These are one **arg constraints** line holding a table. Its header row names each
column, `arg1`, `arg2`, …, over one row of cells. Each cell lists the types that constrain
that position, including a super-predicate's. A `(genlArg P n T)`, `argsGenl` or `argAndRestGenl` type
is marked `⊆ T`, since the argument must specialize it. A `quotedArg` position has a
column of its own headed `quoted argN`. A covering `(args P T)` or `(argAndRest P k T)`
puts `T` in every cell it covers. A cell drops a type another of its types of the same
kind is strictly below, with one representative for types that subsume each other, as the
parents line does. A predicate has a column for each position up to its arity or the
highest position a constraint names, and an unconstrained position is an empty cell. An
`unbounded_arity_predicate` has a column for each position a constraint names. Then one
`argK…` column holds the tail from `K`. A predicate no constraint types draws no table.
Every other argument declaration, such as `interArgEqual`, shows as its sentence on the
**arg declarations** line. The **see also** line lists the terms the
term's `seeAlso` sentences and every `termsRelated` cluster naming it relate it to, once
each and in printed order.

The parents line lists the term's minimal direct parents: a direct parent another direct
parent is strictly below is left out, since the block is a summary and the lower parent
already says it. `causal` stores `(genl causal temporal)` and, through `(partition thing
causal acausal)`, an edge to `thing`, and its parents line shows `temporal` alone. Only
strict subsumption prunes: of two parents each below the other, as a reader below two
contexts with opposite `genl` edges sees them, the first in printed order stands for both.

A part the KB holds nothing for is tagged **missing**, beside an **add** link
that opens the assert form on a sentence supplying it (`(comment dog "")`, `(genl dog )`),
deliberately incomplete as the assert form's term seed is. Each sibling carries what decides it against the term, as
`subsumption-statuses` reads the pair: `genl`, `spec`, `disjoint`, `orthogonal` for a
declared overlap, or `overlaps` with the shared instance or shared subtype that shows one,
which is what the `:open-sibling-pair` pass of `kb-integrity` reads as decided. A sibling
nothing decides is tagged missing, with one link seeding `disjoint` and one seeding
`orthogonal`. The siblings are the types sharing a parent the parents line shows, capped at
`describe`'s limit with the remainder counted. The line shows the first 12 siblings in
order and folds the rest behind a **+ N more** control, a `<details>` that opens them in
place without a request.

### Hiding what the engine concluded

Most of what a term page lists on a settled ontology is **derived**: `dog` is told four
things and concluded five from them. **hide derived**, beside the "Sentexes by index"
heading, leaves the conclusions out of every group on the page. No belief moves and no
count changes — the heading still says how many sentexes are *stored* in the group — and
the discriminant costs no read of its own: an asserted record carries a `:strength` and a
derived one does not, which is the same thing the badge draws a ring for, so a row the
reader sees as derived is a row the filter leaves out. It is deliberately not
`vaelii.core/premise?`, which asks the network whether anything concludes the sentex — a
sentex can be asserted **and** derivable, and the two answers then disagree with each
other and with what the page drew.

A group whose rows the reading left out counts them under its heading: **38 derived
sentexes not shown**. The count is what the page's scan dropped, so a group whose scan
stopped at `derived-scan` reads **at least** that number.

**The concept graph does not read the switch.** The picture draws the same nodes, arrows
and edge labels with the derived rows hidden or shown
([the concept graph](#a-terms-shape-drawn)). The switch selects the sentences the page
lists.

It is one query parameter (`?derived=hide|show`), one cookie and a re-render: no script,
no per-row state, and a page that is the same page when its URL is shared. The cookie is
**persistent** (one year), unlike the sandbox's session cookie: a sandbox is scoped to
the sitting, and how much of a term page someone wants to read is not.

Two things it does not do. It does not make the page cheaper — the filter is over records
the group was going to read anyway. And it does not turn a page into a scan: the walk is
bounded at `derived-scan` (5,000) records per page, so a group holding one premise in a
million still fills its pages one bounded, resumable request at a time. An offset means
the same thing under either setting — it indexes the group's **records**, not the rows
that survived the filter — so a reader who toggles part way down a list neither sees a
row twice nor steps over one. The sentinel then carries no number: what is behind it is
records, and how many of them are premises is not known until they are read.

### A term page reads what it can count, and says when it did not look

The root groups carry an **O(1) stored count**: one group per argument position the term
sits at (positions 1 to `arg-position-cap`, 12), the predicate extent when a stored sentence
has the term as its predicate, and the context root when the term is a context holding
something. The three remainder groups ("Rule
conclusion", "Rule condition", "Nested elsewhere") are the term index **minus**
what a root claimed, and no count answers
that: the only way to know a sentex is not in a root is to look at it. So:

- **Which argument positions a term sits at is asked of the counts**, not of the records.
  `count-with-arg` is one O(1) set-size read per predicate at the slot, so twelve of them
  (`arg-position-cap`) answer it without fetching anything. Reading it off the term's own
  sentexes meant walking the whole extent and looking at every argument of every one —
  17 s at `genl`, against 0 ms here.
- **Whether a root claimed a sentex is decided per record**, from the sentence's own
  shape, rather than against a set of every id the roots hold. Building that set *is* the
  extent read the walk exists to avoid.
- **The walk is bounded twice.** It stops after `remainder-scan` (50,000) entries, and it
  is not started at all when the widest root already holds more than that — every sentex a
  root holds contains the term, so a root past the cap proves the term index is past it
  too, and the walk would only be truncated. When it did not finish, the page **says so**
  and offers no remainder groups, rather than showing an empty one and implying there is
  nothing there.

At a term as wide as `genl`, the remaining cost is the store's own first read of its
posting set, which grows with the root and not with the page.

## Rendering sentences

A sentence is rendered structurally, not as one opaque string:

- a **handle badge** stands before the sentence in place of the bare `#id` — one glyph
  that links to the sentex page. Its **shape** says what the sentex is: a **circle** a
  fact, a **square** a rule, a **diamond** a meta-sentex, one naming a handle. A
  **filled** shape is asserted and a **ring** is derived, which is what keeps a derived
  negation distinguishable from an asserted one. A **bar** through the shape marks a
  negation, and a **dot** marks a defeasible rule; a rule running both ways splits its
  glyph down the middle, each half in its own colour. **Colour** says the kind, on a
  scale a reader learns once: **red** a negation, the page's title ink a monotonic fact
  (white on the dark theme, near-black on the light one), **yellow** a default fact,
  **green** one the engine derived rather than was told, **blue** a forward rule,
  **purple** a backward rule, **black** an inert rule — stored, and chaining in neither
  direction; its muted border is what separates it from a monotonic badge on the light
  theme — **teal** a choice rule, **pink** a constraint rule and **sky** a rule a solve
  alone runs. A **dimmed** badge is stored and not believed. The sentence behind the
  badge dims with it (`.sx-out`), and each part keeps its role colour mixed toward the
  ground. A sentence nested in a meta-sentex dims by its own belief, so an IN sentence
  inside an OUT one reads at full colour. The arguments of a `Quote` or a `Quasiquote` are
  a mention and dim by the same factor on top of the sentence's own (`quotation`), and an
  `Unquote` hole inside a `Quasiquote` returns to the sentence's colour. Negation outranks every other case, because a
  reader who misses a `not` has the sentex backwards and no other confusion costs that. Its `title` carries
  the same reading in words and the handle, so the number and the scale are one hover
  away and lists stay scannable. The glyph is Vaelii Mono's. With `VAELII_FONT=system`,
  or when the font fails to load (`vaelii.js` adds `.font-fallback`), the stylesheet
  draws the badge as a circle, keeping the colour, the fill, the belief and the two-way
  split. The silhouette, the bar and the dot are the glyph's alone;
- **each subterm is its own link** to `/term?q=<subterm>` — click the predicate,
  an individual, or the context independently (nested compound subterms are also
  listed individually under a sentex's *Subterms*);
- terms are **colored by role** — type (pale amber), individual (violet), predicate
  (yellow-orange; red-orange for one whose `relation-arity` is three or more), logical
  connective (green: a stored `logical_connective` member, as `and`, `or`, `not` and
  `implies` are), context (blue), literal (white: a number or a string), variable
  (grey). The membership symbol `∈` between a sentence and its context takes the context
  colour, and a no-break space joins it to the context, so a line never ends between the
  two. A node of the
  genl taxonomy colors by stored content. It colors as a predicate when `relation?` reads
  it as a relation of two or more places, as for `orthogonal` under its `genl` edge. It
  colors as a predicate too when a positive fact of two or more arguments is stored under
  it (`stored-lengths`), as for an undeclared `dislikes` used as `(dislikes Ann Bob)`. Any
  other node colors as a type, as for `dog`. A picture reads `stored-lengths` once for its
  nodes, and a page of rows once for its terms. A term outside the taxonomy colors by its
  spelling, so `parentOf` colors as a predicate. The node check comes **before** the non-symbol
  fallback, because a type node need not be a symbol: an imported ontology names a type
  it has no atomic name for with a function term, and 17,211 of the types in
  the OpenCyc import [kbs.md](kbs.md) is the route to are compounds.
  Reading those as numbers is a page in the wrong colour. A legend is shown
  on the home page.
- a **`comment`'s text is marked up** inside its white quotes (`comment-text`): a
  formula in it renders as a sentence does, a `?variable` takes the variable colour, a
  word spelled as a term (camelCase, snake_case, or a second capital as in `CxChange` and
  `QuantityFn`) links as that term when a stored sentex mentions it, and a `docs/…` page
  links to that page in the public repository. A parenthesis is a formula when it parses
  to an EDN list headed by a connective or a stored term and holds no comma, so a prose
  aside such as "(a cup, a box)" stays text.

### A reified term is never shown as its constant

A ground `(F a…)` under a `reifiable_function` is stored as an opaque constant in the
reserved `nat/` namespace ([nat.md](nat.md)) — that is how a function term gets indexed,
retracted and truth-maintained like any symbol. A `nat/`-namespaced gensym is not a name
anybody wrote and says nothing to a reader, so **no page shows one**. Every term goes through
`term-link`, and a reified one renders as the expression it was minted from:

> **(** `FruitFn` `AppleTree` **)**

The **bold parens are the whole of the notation**, and they are required rather than
decorative. They take the violet of the individual role, the colour the function name
between them takes. A reified term is a *term* that happens to have structure, and it sits in
sentences beside ordinary compounds — on the constant's own page `(natFormula K E)`
renders K and E identically otherwise, so the constant and the literal expression it is
mapped to would read as the same thing said twice. Weight and colour separate them. The
**opening paren links to the constant's page**, the one place its `natFormula` map, its
materialized result types and its uses are listed — so the reified term stays reachable
without ever being spelled out. Nesting works the same way at every level, and each
level's paren links to its own constant. A ground compound term left structural, headed
by a function or a context spelling (`term-compound?`), takes plain parens in the title
ink (`.struct-paren`) instead of a depth colour. Its opening paren links to its own term
page in the same way.

It reaches past the prose, because a leak anywhere is a reader seeing a gensym: the page
`<title>`, the concept graph's node label and its `aria-label`, the index key each group
displays, and the **assert form's textarea** — which matters most, since a textarea is
content on its way back *in* and `assert` reifies a ground NAT to the constant already
minted, where a hand-typed constant would be a reader writing about an opaque
identity. The constant is held by what a machine reads back: the `href` of
the link to its own page, and a hidden field a form posts back.

Two things the display cannot assume, both tested by injecting at the access facade.
A constant whose `natFormula` map is **not believed** renders `(…)` rather than falling
back to the raw symbol — the map can be defeated while a use of the constant survives,
and the page cannot say what it denotes. And the expansion
**carries the constants already on its path**: the write path cannot build a term that
reaches itself (inner NATs mint first), but a restored dump can, and an unguarded walk
over `(natFormula K (F K))` is a stack overflow rather than a page.

The cost is one `term-expression` read per **distinct** constant on the page, cached on
the render env: there is no batched read for the map, so the cache is the whole budget, and a
page listing one reified NAT in a dozen rows is one round-trip under `--attach` rather than
twelve. A KB that has minted none never touches it: `reified-term?` is a pure test on the
symbol's namespace.

## Chrome & typography

The page is a **terminal**: a dark ground, square corners, one monospace face, and no
rounded corner on any HTML element (`* { border-radius: 0 }`, one reset rather than a zero
per rule). Two shapes are round on purpose: the drawn handle badge is a circle, and a
graph node is an SVG rect with a 3px corner. Light mode swaps the ground and ink colours, the
accent pair, the term-role colours (`--t-*`) and the nine-step spectrum (`--rb1` …
`--rb9`).

- **A region is a title row over a rule.** `panel` renders one — a
  `<section class="panel">` whose `<h2 class="panel-title">` carries a disclosure caret,
  the title and anything the caller puts beside them, over a rule running to the region's
  width. The front page's five regions and each index group on a term page carry one;
  `.idxgrp` draws the same row on the container that already existed, so the page is one
  shape repeated rather than two. A heading standing on its own — a page title, a
  subsection — is a name followed by a rule running to the right edge (`h2::after`).
- **A region folds by its caret.** The caret beside a region's title is a `<button>`: it
  sets `data-folded` on the nearest `[data-panel]`, which the sheet reads to hide
  everything in the region but its title row. The title row stays, so the same caret
  unfolds it and the page stays folded where a reader folded it. Which regions are folded
  is held in `localStorage` **per path** under each region's index, and re-applied after
  every htmx swap — a region fetched into the page arrives unfolded, whatever the reader
  last said about a region with that index on another page. Both the front page's five
  regions and a term page's index groups carry one, since both draw the same row.
- **The spectrum.** `--rb1` … `--rb9` are vaelii.com's nine-step scale in its order —
  red, orange, amber, green, teal, cyan, blue, violet, pink — declared once per mode
  beside the surfaces. Anything that counts (a paren's nesting depth, a badge's kind)
  counts along it **from `--rb1`**, so red is what a reader meets first at every one of
  them. The four palettes pick an accent *pair* out of their own values and leave the
  spectrum alone; only the rainbow palette's gradient treatments read the whole scale.
- **One control shape.** A `<button>` is a square frame around a label, filled only when
  it is the one that writes (`.primary`, accent outline filling on hover) or the one that
  tears down (`.danger`). The base rule is the whole of it and no page restates
  it, so a control added later takes the page's shape by being a button.
- A **header** carries the vaelii logo, monospace wordmark and running version (a home
  link) at the upper left, the **search box** at the lower left, the KB link `/kbs`
  (carrying the active KB's name) and the two round colour controls at the lower right,
  and a **menubar** to the top-level tools (Ontology
  `/`, Reasoning `/reasoning`, Query `/levels`, Assert `/assert`, which writes into the
  reader's sandbox, Removed `/removed`, Provers `/provers`, Stats `/stats`, Jobs `/jobs` carrying the
  running-job count; vaelii.js marks the one matching the current path active, the KB
  link included). The menubar starts beside the logo and runs left to right. From 63rem it
  runs along the top row, over the KB link and the dots. Links an extension adds sit on a
  line of their own under the browser's own links, so the built-in row keeps its order
  and ends with Jobs. Between 57rem and 63rem it spans both rows between the corners, in a column
  reserving 23rem, which holds the eight shipped links on two lines. Either way the header
  is two lines tall while the menu fits, and it stays on screen as the page scrolls
  (`position: sticky`). Below 57rem the menubar takes a row of its own between the brand
  and the search, and the header scrolls away, since four or five lines of it would hold a
  third of a phone screen. A long KB name truncates with an ellipsis before the menubar
  loses width. Press `/` outside an input, textarea, select or contenteditable region
  to focus the search box and select its current text. The shortcut uses the typed
  character (including Shift where the keyboard layout requires it), leaves Ctrl,
  Cmd and Alt combinations alone, and does not run during IME composition or after
  another handler consumes the key. The search is an htmx *active search*: a debounced
  `hx-get` to `/find` swaps just the
  `#main` region, so it stays focused and no full reload happens. What you type is
  matched against **term names**: a query with no regex metacharacter is a
  case-insensitive substring match (`DOG` finds `dog`), and one carrying a metacharacter
  is a regular expression under `re-find` (`^parentOf$` an exact match); the results link
  to each term's page. A pattern that
  resolves to a **single term** — the only match, or one it names exactly — jumps
  straight to that term's page (so `parentOf` lands on it even though it is a substring
  of `grandparentOf`), setting `HX-Push-Url` so the address bar follows.
- The **running version** is the browser process's own, read once at namespace load from
  `META-INF/maven/com.vaelii/vaelii/pom.properties`, and its tooltip gives the git
  revision. Leiningen writes that file when it starts the JVM and the jar carries it, so
  a source reload moves neither value. Under `--attach` the label names the browser's
  build, not the daemon's. A classpath without the file renders no label.
- A whole page's **HTML source** takes a newline before each block element's opening tag
  and after its closing tag (`line-break-at`), so the source reads one element per line.
  Inline elements and text stay as hiccup rendered them. A fragment htmx swaps carries no
  added newline.
- A **request indicator** — a hairline bar across the top of the viewport, which htmx
  marks `.htmx-request` for the life of a request (`hx-indicator`, set on the body and
  so inherited by every navigation, search, and continuation). It is `position: fixed`
  and takes no layout space, so nothing shifts when it appears, and it holds still under
  `prefers-reduced-motion`.
- **Two typefaces, one weight each, one job each.**
  Vaelii Mono (monospace, `--mono`) sets everything the KB stores or the terminal draws:
  sentences, terms, handles, index keys, frame titles, tables, buttons, the editor. A KB
  is set in the same typeface as the code it resembles. It is a Hasklig derivative and
  carries the badge glyphs in a private-use block. The stack falls back to the system's
  monospace faces; `VAELII_FONT=system` selects them alone and draws the badge as a
  circle.
  [Atkinson Hyperlegible Next](https://www.brailleinstitute.org/freefont/) (proportional,
  `--prose`) sets English written for a reader: a paragraph, a hint, and the text of a
  string argument between its quotes (`.str-text`). The quotes, and any term or formula
  a `comment` marks up, keep `--mono`. The string's text keeps the sentence's
  `--x-height`, so the two faces stand at one x-height on a line. Body copy is the only place the two meet, and the
  sheet names what keeps `--mono` inside it — `.sx`, `.nat`, `code`, `pre`, a badge, a
  tag, a form control — so a quoted sentence inside a paragraph is still set as a
  sentence. **Mono is set one step larger**, by `font-size-adjust: .535` against
  the mono face's own .486 x-height — about 10% up
  — because at one px size a monospace face reads smaller than a proportional one beside
  it. It is `font-size-adjust` rather than a second px size because it adjusts the *used*
  size and leaves the computed one alone: a rule that scales its subtree with `em` still
  scales it, and a mono span inside a mono span does not compound. Vaelii Mono and
  Atkinson are vendored under `resources/public/font/` and served self-hosted. Vaelii
  Mono ships Regular and Italic; Atkinson ships Regular. The three files are 179K, the
  whole webfont budget. The heavier levels the sheet asks for (`font-weight: 600` on a
  frame title, the wordmark, a table head) are **synthesized**; the italic is not, so the
  muted `.est` estimate is set in the real Italic. Declaring each family at 400 alone is
  what keeps synthesis available — a `400 700` range would claim the face covers bold
  and flatten emphasis instead.
- **htmx** ([vendored](https://htmx.org), `resources/public/htmx.min.js`, 2.0.9) drives
  the declarative interactivity. `hx-boost` on the body turns ordinary links and forms
  into ajax swaps with history (degrading to plain navigation when htmx is absent),
  scoped to `#main` — which is what lets the server answer with the fragment that lands,
  and what keeps the header and an open editor from being torn down by a navigation. Scoping it costs one thing back, which the swap pays explicitly: a
  boosted swap whose target is not the body scrolls that target *into the viewport*, so `#main`
  alone would land every navigation with the header — logo, search box, menubar — scrolled
  off the top of a page the reader never scrolled. `show:window:top` says where to land
  instead, which is where an unboosted navigation lands. A continuation sentinel sets its
  own swap and so keeps the page still, which is the whole point of it. The active search
  is the one bespoke widget.

  **Most htmx attributes are inherited**, resolved by walking *up* the DOM until one is
  found — the targets, the swap, the selects, the indicator, `hx-include`,
  `hx-disabled-elt`. That is what makes one `hx-boost` on the body carry every link, and
  it is a trap of the same reach: an attribute written for the element that needs it
  quietly re-aims every request underneath. Three rules follow, and
  `web_htmx_test` rebuilds htmx's own resolution over each page's rendered HTML to hold
  them. **A poll is not a request the reader made** — the four panels that watch a
  running load or export set `hx-indicator` to `unset` (one `polling` helper renders all
  four, so they cannot drift), or each would sweep the top-of-page bar every second or
  two for the whole of a load and report the page as loading when nothing is in flight.
  **A relative selector belongs to the element that wrote it** — `find` and `closest`
  resolve from whichever element is *making* the request, so the review form's
  `hx-disabled-elt="find button[type='submit']"` carries `hx-disinherit`: the level
  buttons, the shape buttons and the consequence preview sit inside that form, contain no
  submit button, and would each disable nothing while logging that they matched nothing.
  **An id htmx addresses must be on exactly one element** — the entries panel refreshes
  the header's KB name out of band, so it emits that copy only when answering a swap; a
  whole document renders its own header, and shipping both would put two `#kb-label`s in
  the page, with every later target resolving against whichever came first.
- **One hand-written script**, `resources/public/vaelii.js` (vanilla, no build step, no
  dependency), for what htmx cannot express: the palette and theme dots below, marking
  the menubar link for the current path active, **folding a region** by its
  caret, the `/kbs` sliders, and **the graph box's zoom, resize, pan and node drag**. An
  extension's own script is its own
  ([Extensions](#extensions)). The header sits
  outside the swapped region, so the active menubar link is re-marked after every htmx
  swap; nothing else has state to re-sync.
- **Palette and theme.** Two header controls, both dots painted in what they control,
  both persisted in `localStorage` and applied by a tiny pre-paint `<head>` script so
  the page never flashes the wrong colours. They are vaelii.com's two controls, values
  included, so the browser and the site read as one system:
  - a **theme dot** — half the page's ink, half its ground — flipping **light against
    dark**. Every colour is a CSS variable, and the base `:root` block holds the dark
    palette. A `@media (prefers-color-scheme: light)` block scoped by
    `:root:not([data-theme])` switches to the light palette and needs no JS, so a page
    that has never been clicked **follows the OS**. Clicking sets
    `:root[data-theme="dark"|"light"]`, which **overrides** the media query — so a
    chosen theme outranks the OS, and only a stored value counts as chosen. The click
    flips whatever is on screen, OS-chosen or not. A stored value the script does not
    **recognise** is ignored rather than written through: *any* attribute value switches
    the media query off, so one no rule matches would leave the page on the dark base and
    deaf to the OS. `color-scheme: dark light` pulls scrollbars and native widgets along.
    The logo and favicon each carry their own `prefers-color-scheme: light` rule and read
    no `data-theme`, so they follow the OS and a theme chosen with the dot does not reach
    them.
  - a **palette dot** cycling **violet → red → green → rainbow** through
    `:root[data-palette]`, and painted in the pair it selects. A palette is an accent
    **pair**: `--accent` (the fill and emphasis hue), `--accent-2` (its deeper partner),
    `--accent-b` (the second tone the dot's gradient runs to), plus `--on-accent`, the
    text a filled accent carries. The wordmark, the selected-card tint, and more
    **derive** from `--accent` with `color-mix`, so one value re-colours the whole
    chrome. Rainbow keeps violet's accents and paints the wordmark, the primary button,
    and the header rule with a gradient (`--rainbow`) instead.
  Palette and theme are orthogonal: any palette works in light or dark. Each palette
  declares both modes' values in one place (`--lt-*` / `--dk-*`) and the mode blocks
  pick a side, so the two can't drift apart. Light accents are deep and carry white
  text; dark accents are pastel and carry near-black — which is what `--on-accent`
  names, and why no filled surface hard-codes `#fff`.
- The fonts, logo, favicons, htmx, and vaelii.js are static files under
  `resources/public`, served by a reitit `create-resource-handler` that catches
  whatever the page router did not match. The stylesheet keeps its own `/vaelii.css`
  route. Every static answer carries a **cache header**, and `VAELII_DEV` in the
  environment picks the policy: truthy (`1` / `true` / `on` / `yes`), the stylesheet is
  re-read per request and nothing is cached, so editing the sheet shows on a refresh with
  no restart; unset or falsy (`0` / `false` / `off` / `no`), it is read once and each
  asset is served `public, max-age=3600`, so a pageview is not a file read and a repeat
  visit is not a download. It is the *value* that decides, not the variable's presence,
  and anything outside those spellings is refused when the namespace loads. Nothing is loaded from a CDN: a CDN could change
  what runs in the operator's browser and would log every page they open. Each vendored
  asset's licence is recorded in [licenses/THIRD-PARTY.md](../licenses/THIRD-PARTY.md).

### The sentence editor

Every box that takes a sentence is the same component — the editor panel, `/assert`, and
the `/levels` goal box at one line. A `.ed` is three elements over one value: the
`<textarea>` that holds the text and takes the keys, the `<pre class="ed-hl">` painted
behind it (transparent text over a coloured copy, so the caret, the selection and the
undo stack are the browser's own), and the `<ul>` of completions under the field. **A
page with no script still has the textarea**, which is why the value lives there and
nowhere else.

Four jobs, all of them keyed on the caret and none of them htmx-expressible:

- **Rainbow parens.** Each delimiter is coloured by its nesting depth, cycling through
  six, and one with nothing to close is coloured as the error it is. Strings, numbers,
  `?variables`, `:keywords` and `;comments` take their own colour, and a symbol standing
  alone at the top level takes the **context** colour, because that is what the server
  reads it as. The six depth colours are six steps along the spectrum (`--rb1`, `--rb2`,
  `--rb3`, `--rb5`, `--rb7`, `--rb8`), counted from red, so a sentence's outermost paren
  is red and the editor follows the light/dark switch along with the sentences beside it.
- **Indentation.** Enter opens the next line under the enclosing form's **first
  argument** — Lisp's own rule — or one past its paren when the form has none yet; Tab
  re-indents the line the caret is on. Both walk the same scan the painter does, so the
  picture and the indentation can never disagree about where a string ends.
- **Completion.** The symbol before the caret is a prefix, and `/complete` answers the
  terms it could become — `find-terms`' prefix match over the **term-name set**, so a
  keystroke costs the size of the vocabulary and never a scan of the KB. Twelve at a
  time, each in its role colour. Tab and Enter take the highlighted one, the arrows move,
  Escape closes the list without closing the editor. It is the one plain `fetch` on the
  page: the query is the symbol at the caret, which is not a field htmx can include.
- **Enter submits a one-line editor.** The goal box is a `rows="1"` editor, so Enter has
  to submit the form rather than open a line inside it.

**The lookahead.** Under the editor's controls, `/edit/preview` says what the open save
would do — the same diff `edit-post` computes, read through `v/preview` instead of
`v/edit!`. `preview` hands the KB back at the same handles, so it is a read, and it runs
on a 600 ms pause in the typing rather than behind a confirmation. A form that does not
read is reported there too: the reader is told while the caret is still in the form that
caused it, instead of on the far side of a save that did not go through. It posts through
`writing` because a preview holds the single writer for its duration.

## Untrusted input

Two things reaching a page are attacker-controlled, and the first is easy to miss:

- **query params** — `?q=`, `?ctx=`, the handle list;
- **KB content** — a Clojure symbol may legally contain `<` and `>`, and a `comment`
  carries free text, so a term or a comment is markup unless something escapes it.
  Content arriving from an importer or an agent is as untrusted as a URL.

So rendering escapes **by default**: pages are built with `hiccup2.core/html`, which
escapes strings in body position as well as in attribute values, and a node that must
emit literal markup opts in with `h/raw` — exactly one does, the pre-paint theme
script. `html` returns a `RawString`, so `resp` / `frag` coerce it for the ring body.
The regression tests live in `test/vaelii/web_test.clj`.

Reading a term or a goal is likewise guarded: `?q=(` is an EDN parse away from an
uncaught exception, so `/term` and `/levels` both parse through `->form`, which
answers nil for anything unreadable and renders a message.

### The browser reads what is stored, not what would be admitted

Escaping is the *display* half of that second bullet. The other half is shape, and it
has bitten three times, so it matters as a rule rather than as three fixes.
`assert` refuses a great deal — `wff` will not store `(disjoint A A)`, the naming
invariants keep a type node a symbol — but **an import does not go through `assert`**.
`import-dump` stores re-canonicalized records directly, and a translated ontology
carries both of those: a type disjoint from itself (which is how it says the type has no
instances) and a NAT used as a collection (which is how it names a type it has no atomic
name for). So a page may not assume of stored content anything only the assert path
enforces:

- **No two-element set literal over KB terms.** `#{a b}` with non-constant elements is
  the *checked* `RT.set` and throws `Duplicate key` when they are equal. Pairs are
  name-ordered vectors.
- **No bare `sort` over KB terms.** `compare` throws on a `PersistentList`, and a type
  node need not be a symbol. Every list is ordered by `print-key` / `by-print-key`, the
  `pr-str` form with the print bounds released — the ordering the list is read in, and
  the only one that exists for every term a KB can hold.
- **No assumption that a fact is binary, positive, or symbol-argumented** where an arrow
  or a pair is being drawn from it; the concept graph states each of those as a filter
  rather than discovering it.

Each has a regression test that injects at the **access facade**, since by construction
there is no `assert` that would produce the content.

## Design

- Rendering is [hiccup](https://github.com/weavejester/hiccup) 2 (`hiccup2.core`);
  pages are plain server-rendered HTML linking one stylesheet, with `{:mode :html}`
  under the html5 doctype. Interactivity is declarative htmx (`hx-*` attributes) plus
  the one small `vaelii.js` module.
- Handlers are pure functions `request -> response` (`web/app target` builds the
  ring handler), so they are unit-tested with mock request maps — no live server
  needed (see `test/vaelii/web_test.clj`).
- **The target is resolved per request, not closed over.** `app` takes a KB, an access
  value, or a *holder* — anything deref-able, which is what `vaelii.browser.catalog/holder`
  gives it. That is the whole of the KB switch: activating another entry in `/kbs`
  re-points every page at once, with no restart and no handler rebuild. The header
  carries the active KB's name, swapped out of band when it changes.
- The justification/dependency data comes
  from the in-memory JTMS graph (`jtms/supports`, `jtms/dependents`,
  `jtms/justification`) surfaced through `core`'s introspection fns
  (`sentex`, `justification`, `supporting-justifications`, `dependent-justifications`,
  `why`).
- Term values are passed as an EDN `?q=` query param (so compound terms like a
  nested sentence work); handles are path params.

## What the browser does not do

- **The header term search completes nothing into its own box.** It re-runs the search
  as you type (`keyup changed delay:400ms`) and swaps the results into `#main`, so what
  you pick from is the results list; the input sets `autocomplete="off"`, so the browser
  offers no history either.
- **A group's `· N stored` count is read when the page renders**, so a write that
  changes it shows on the next navigation rather than updating the rows in place.
- **The retract preview walks the justification graph itself** rather than asking the
  JTMS for the set its sweep would take, so it is a second implementation of that walk
  rather than a reading of the first.
- **Editing covers atomic facts and simple rules.** A rule's `exceptWhen` guard is
  dropped on re-assert, so a guarded rule is not editable through the browser without
  losing its guard. The assert form writes a guard afresh, as
  `(exceptWhen <query> (sentexHandle N))` naming the re-asserted rule's handle. (`unknown` is not affected —
  it is a literal in the body, not a meta-sentex.)
