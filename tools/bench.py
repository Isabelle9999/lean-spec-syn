"""the harness: pick a fixed dev set, run a set with one config, report it, compare two runs.

  python tools/bench.py select [--size 10] [--seed 0]   writes bench/split.json
  python tools/bench.py run dev --tag baseline [--set proof.rust_hammer=true]
  python tools/bench.py run all --tag full1 --final [--jobs 2] [--resume]
  python tools/bench.py run all --tag sym1 --suite CRATE_DIR... [--jobs 2] [--workers 2] [--resume]
  python tools/bench.py precision baseline              mutants each proved spec rules out (no LLM)
  python tools/bench.py report baseline
  python tools/bench.py compare baseline hammer

the suite is lss.toml [bench] suite (Aeneas-translated crates). select uses only what
the code looks like, never a result: every kind of hard function and every crate gets
a seat, then the hardest by the same features, at most one function per loop family or
mutual-recursion group and per_crate per crate. the test set is every other function and is run only with
--final. all is every function of the split (dev, held back and test: --final), or of
the crates --suite names; its report gives each set's yield apart. a function with no
result counts as unknown and stays in every denominator.
"""
import argparse
import glob
import json
import math
import os
import random
import re
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

SPLIT = os.path.join("bench", "split.json")
SHAPES = ("loop", "diverge", "generic", "mutual", "self_rec")  # read off the unit graph
PER_CRATE = 3  # at most this many dev functions from one crate


# ---- the dev set ----

def unit_features(bench, graph):
    """what the code looks like: the hard kinds it has, its size in lines and how many
    functions it calls, directly or not."""
    n = bench["lean_name"]
    text = graph.def_text(n) or ""
    scc = graph.scc_of(n)
    return {
        "loop": bench.get("loop_id") is not None or bool(bench.get("loop_is_body")),
        "diverge": bool(bench.get("can_diverge")),
        "generic": bool(graph.generic(n)),
        "mutual": scc is not None and len(graph.sccs[scc]) > 1,
        "self_rec": n in graph.callees(n),
        "lines": len(text.splitlines()),
        "callees": len(graph.transitive_callees(n)),
    }


def _family(bench, by_lean, graph):
    """what one dev seat stands for: a mutual-recursion group as a whole (its members
    share one proof effort), else the outermost function a loop or loop body belongs to."""
    scc = graph.scc_of(bench["lean_name"])
    if scc is not None and len(graph.sccs[scc]) > 1:
        return "group:" + min(graph.sccs[scc])
    seen, n = set(), bench["lean_name"]
    while n in by_lean and by_lean[n].get("parent_lean_name") and n not in seen:
        seen.add(n)
        n = by_lean[n]["parent_lean_name"]
    return n


def _quartile(values):
    v = sorted(values)
    return v[(3 * len(v)) // 4] if v else 0


def _kinds(units):
    """sets each unit's kinds: its shapes, and deep (top quarter of the functions that
    call any, by callees) and large (top quarter by lines) among these units."""
    deep = _quartile([u["callees"] for u in units if u["callees"] > 0])
    large = _quartile([u["lines"] for u in units])
    for u in units:
        u["kinds"] = [k for k in SHAPES if u[k]] + (["deep"] if 0 < deep <= u["callees"] else []) \
            + (["large"] if u["lines"] >= large else [])
    return units


def pick(units, size, seed, per_crate=PER_CRATE):
    """units: dicts with crate, bench, lean_name, family and the features. returns the
    dev picks in order: the unit covering the most kinds and crates not yet covered,
    then the hardest, ties broken by a seeded draw."""
    if not units:
        return []
    top_c, top_l = max(1, max(u["callees"] for u in units)), max(1, max(u["lines"] for u in units))
    rng = random.Random(seed)
    pool = sorted(_kinds(units), key=lambda u: (u["crate"], u["bench"]))
    for u in pool:
        u["hardness"] = len(u["kinds"]) + u["callees"] / top_c + u["lines"] / top_l
        u["draw"] = rng.random()
    uncovered = {k for u in pool for k in u["kinds"]} | {"crate:" + u["crate"] for u in pool}
    dev, families, crates = [], set(), defaultdict(int)
    while len(dev) < size:
        cands = [u for u in pool if u not in dev and u["family"] not in families
                 and crates[u["crate"]] < per_crate]
        if not cands:
            break
        best = max(cands, key=lambda u: (len((set(u["kinds"]) | {"crate:" + u["crate"]}) & uncovered),
                                          u["hardness"], u["draw"]))
        dev.append(best)
        families.add(best["family"])
        crates[best["crate"]] += 1
        uncovered -= set(best["kinds"]) | {"crate:" + best["crate"]}
    return dev


def _suite():
    import lss_config
    return [os.path.expanduser(p) for p in lss_config.bench_cfg()["suite"]]


def check(paths=None, checker=None):
    """build each crate's Lean environment, as a run would, with no LLM call:
    {path: None, or the first error line}."""
    import lean
    own = checker is None
    if own:
        import lss_config
        checker = lean.LeanChecker(project_dir=lss_config.project_dir("aeneas"))
    out = {}
    try:
        for p in paths or _suite():
            out[p] = lean.crate_env_error(checker, os.path.abspath(p))
            print(("ok    " if out[p] is None else "FAIL  ") + p + ("" if out[p] is None else f": {out[p]}"), flush=True)
    finally:
        if own:
            import lean_server
            lean_server.shutdown_all()
    return out


def _require_building(paths, checker=None):
    bad = sorted(p for p, e in check(paths, checker).items() if e)
    if bad:
        sys.exit(f"{len(bad)} crate(s) do not build in Lean, so none of their functions can be attempted: "
                 + ", ".join(bad) + ". fix them, or take them out of [bench] suite in lss.toml")


def _units(paths):
    """every function of the crates that has a body, with what its code looks like."""
    import callgraph
    import loader
    units = []
    for path in paths:
        g = callgraph.for_project(path)
        benches = loader.load_rust_project(path)
        by_lean = {b["lean_name"]: b for b in benches}
        for b in benches:
            if b["lean_name"] not in g.names or g.is_opaque(b["lean_name"]):
                continue
            units.append({"crate": g.crate, "bench": b["name"], "lean_name": b["lean_name"],
                          "family": f"{g.crate}:{_family(b, by_lean, g)}", **unit_features(b, g)})
    return units


def select(size, seed, checker=None):
    _require_building(_suite(), checker)
    units = _units(_suite())
    dev = pick(units, size, seed)
    keep = ("crate", "bench", "lean_name", "family", "kinds", "lines", "callees")
    names = {u["bench"] + "@" + u["crate"] for u in dev}
    fams = {u["family"] for u in dev}
    rest = sorted((u for u in units if u["bench"] + "@" + u["crate"] not in names),
                  key=lambda u: (u["crate"], u["bench"]))
    split = {
        "seed": seed, "size": size,
        "suite": {c: sum(1 for u in units if u["crate"] == c) for c in sorted({u["crate"] for u in units})},
        "kinds_covered": sorted({k for u in dev for k in u["kinds"]}),
        "dev": [{k: u[k] for k in keep} for u in dev],
        # the rest of a dev function's loop family or recursion group is in neither set:
        # tuning on one member would leak into a held-out number on the others
        "held_back": [{k: u[k] for k in keep} for u in rest if u["family"] in fams],
        "test": [{k: u[k] for k in keep} for u in rest if u["family"] not in fams],
    }
    os.makedirs(os.path.dirname(SPLIT), exist_ok=True)
    with open(SPLIT, "w", encoding="utf-8") as f:
        json.dump(split, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"suite: {sum(split['suite'].values())} functions in {len(split['suite'])} crates")
    print(f"dev: {len(dev)} functions, kinds covered: {', '.join(split['kinds_covered'])}")
    for u in dev:
        print(f"  {u['crate']}: {u['bench']}  [{', '.join(u['kinds'])}] lines={u['lines']} callees={u['callees']}")
    print(f"test: {len(split['test'])} functions; held back with their dev family: {len(split['held_back'])}")
    return split


# ---- running a set ----

def _overrides(pairs):
    """["proof.rust_hammer=true"] -> {"proof": {"rust_hammer": True}}. the key must be a
    table.key already in lss.toml and the value JSON (true, 120, "local"), so a typo
    cannot leave a variant silently identical to the baseline."""
    import lss_config
    cfg = lss_config.config()
    out = defaultdict(dict)
    for p in pairs or []:
        key, _, raw = p.partition("=")
        table, _, name = key.partition(".")
        if not isinstance(cfg.get(table), dict) or name not in cfg[table]:
            sys.exit(f"--set {p}: {key} is not a key in lss.toml")
        try:
            out[table][name] = json.loads(raw)
        except json.JSONDecodeError:
            sys.exit(f"--set {p}: the value must be JSON, e.g. true, 120 or \"local\"")
    return dict(out)


def _set_units(set_name, suite=None):
    """the units of a set, each with the set it comes from: dev, test or held_back of
    the split; all = the three; with suite (crates outside the split), every function
    of those crates that has a body."""
    with open(SPLIT, encoding="utf-8") as f:
        split = json.load(f)
    if suite:
        units = _units(suite)
        mixed = sorted({u["crate"] for u in units} & set(split["suite"]))
        if mixed:  # its test functions would run without --final
            sys.exit(f"--suite: {', '.join(mixed)} is in the split; run it with the split's sets")
        return [{**u, "set": "suite"} for u in _kinds(units)]
    names = ("dev", "held_back", "test") if set_name == "all" else (set_name,)
    return [{**u, "set": n} for n in names for u in split[n]]


def run(set_name, tag, overrides, final=False, checker=None, suite=None, jobs=1, resume=False, workers=1):
    import synth
    try:  # every process of the run asks the LLM: a run that cannot start claims no tag
        synth._key()
    except RuntimeError as e:
        sys.exit(str(e))
    if set_name in ("test", "all") and not final and not suite:
        sys.exit(f"the {set_name} set holds the test set, which runs once, for the final numbers: pass --final")
    out_dir = os.path.join(".lss", "bench", tag)
    meta_path = os.path.join(out_dir, "meta.json")
    if os.path.exists(meta_path) and not resume:
        sys.exit(f"tag {tag} was already run; use a new tag so two runs are never mixed, or --resume to finish it")
    units = _set_units(set_name, suite)
    import loader
    paths = {loader.crate_layout(p, loader.load_manifest(p))[2]: os.path.abspath(p) for p in (suite or _suite())}
    _require_building(sorted({paths[u["crate"]] for u in units}), checker)
    runs = _with_callees(units, paths)
    meta = {"set": set_name, "units": [u["bench"] + "@" + u["crate"] for u in units],
            "sets": {u["bench"] + "@" + u["crate"]: u["set"] for u in units},
            "kinds": {u["bench"] + "@" + u["crate"]: u["kinds"] for u in units},
            "callees": [b + "@" + c for c, bs in runs.items() for b in bs
                        if b not in {u["bench"] for u in units if u["crate"] == c}],
            "paths": paths, "overrides": overrides, "workers": workers}
    if os.path.exists(meta_path):  # --resume: the same run, finished where it stopped
        with open(meta_path, encoding="utf-8") as f:
            old = json.load(f)
        if {k: old.get(k) for k in meta} != meta:
            sys.exit(f"--resume: tag {tag} was run with another set, crates, overrides or --workers; use a new tag")
        import run as _run
        now = _run._pins()
        before = [evs[0]["pins"] for _, evs in _tag_events(tag) if evs[0].get("pins") not in (None, now)]
        if before:  # one tag, one code: a result must trace to the code that produced it
            sys.exit(f"--resume: the code or a Lean project changed since tag {tag} began "
                     f"(repo {before[0].get('repo')}, now {now['repo']}); use a new tag")
        done = _finished(tag, paths)
        runs = {c: [b for b in bs if f"{b}@{c}" not in done] for c, bs in runs.items()}
        runs = {c: bs for c, bs in runs.items() if bs}
        print(f"resume {tag}: {len(done)} functions finished, {sum(map(len, runs.values()))} to run", flush=True)
    else:
        os.makedirs(out_dir, exist_ok=True)
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=1)

    def process(crate, benches, log, **files):
        env = {**os.environ, "LSS_BENCH_TAG": tag, "LSS_OVERRIDES": json.dumps(overrides), **files}
        with open(log, "a", encoding="utf-8") as f:
            return subprocess.run([sys.executable, "run.py", "--rust-project", paths[crate], "--bench", *benches,
                                   "--force-full"], stdout=f, stderr=subprocess.STDOUT, env=env).returncode

    def one(crate):
        # one process per crate, its functions callees first (run.py sorts them): a
        # caller's proof steps through the specs its callees proved in that process,
        # and through those of an earlier process of this run, replayed from the
        # crate's journal. its own proof cache, journal and log, so processes of two
        # crates never write one file
        log = os.path.join(out_dir, f"{crate}.log")
        print(f"{crate}: {len(runs[crate])} functions (log {log})", flush=True)
        if workers > 1:
            return by_depth(crate)
        code = process(crate, runs[crate], log, LSS_CACHE_PATH=os.path.join(out_dir, f"cache-{crate}.json"),
                       LSS_JOURNAL=os.path.join(out_dir, f"journal-{crate}.jsonl"))
        print(f"{crate}: exit {code}", flush=True)

    def by_depth(crate):
        # --workers N: the crate's functions depth by depth (_depths), each depth split
        # over N processes at once. a process replays, from the journals of the earlier
        # depths, every helper and the specs of its functions' callees (a replay proves
        # each spec again, and no other spec can fire in their proofs), so a caller
        # still steps through its callees' specs. it writes its own journal and names
        # its specs from its own range (lean.ADMIT_RANGE), so the processes of one depth
        # never write one file or pick one name. a process that stops ends the crate's
        # run there: the next depth's callers need its specs
        import lean
        def journals():
            return sorted(glob.glob(os.path.join(out_dir, f"journal-{crate}-d*.jsonl")))
        first = 1 + max((int(p.rsplit("-d", 1)[1].split("-")[0]) for p in journals()), default=0)
        levels, callees = _depths(paths[crate], runs[crate])
        for d, level in enumerate(levels, start=first):
            parts = [p for p in (level[i::workers] for i in range(workers)) if p]
            rows = []
            for p in journals():
                with open(p, encoding="utf-8") as f:
                    rows += [ln for ln in f if ln.strip()]

            def part(i):
                need = set().union(*(callees[b] for b in parts[i]))
                replay = os.path.join(out_dir, f"replay-{crate}-d{d:03d}-w{i}.jsonl")
                with open(replay, "w", encoding="utf-8") as f:
                    for ln in rows:
                        try:
                            e = json.loads(ln)
                        except json.JSONDecodeError:  # a line cut short when its process was killed
                            continue
                        if "helper" in e or e.get("unit") in need:
                            f.write(json.dumps(e) + "\n")
                return process(crate, parts[i], os.path.join(out_dir, f"{crate}-w{i}.log"),
                               LSS_CACHE_PATH=os.path.join(out_dir, f"cache-{crate}-w{i}.json"),
                               LSS_JOURNAL=os.path.join(out_dir, f"journal-{crate}-d{d:03d}-w{i}.jsonl"),
                               LSS_JOURNAL_REPLAY=replay, LSS_ADMIT_BASE=str((d * workers + i) * lean.ADMIT_RANGE))
            with ThreadPoolExecutor(max_workers=len(parts)) as pool:
                codes = list(pool.map(part, range(len(parts))))
            print(f"{crate}: depth {d}: {len(level)} functions in {len(parts)} processes, exit {codes}", flush=True)
            if any(codes):
                print(f"{crate}: stopped at depth {d}; finish the run with --resume", flush=True)
                return
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        list(pool.map(one, runs))


def _depths(path, benches):
    """one crate's functions of a run, by depth: every callee of a function that is in
    the run sits at a smaller depth, and a recursive group shares one, so the
    functions of one depth can run at once (run --workers). also each function's
    callees, by Lean name."""
    import networkx as nx
    import callgraph
    import loader
    g = callgraph.for_project(path)
    wanted = set(benches)
    bench_of = {b["lean_name"]: b["name"] for b in loader.load_rust_project(path) if b["name"] in wanted}
    calls = nx.DiGraph()
    calls.add_nodes_from(bench_of)
    below = {n: g.transitive_callees(n) for n in bench_of}
    calls.add_edges_from((n, c) for n in bench_of for c in below[n] if c in bench_of and c != n)
    groups = nx.condensation(calls)  # a recursive group is one node; edges go caller to callee
    depth = {}
    for s in reversed(list(nx.topological_sort(groups))):
        depth[s] = 1 + max((depth[t] for t in groups.successors(s)), default=0)
    out = {}
    for s, members in groups.nodes(data="members"):
        out.setdefault(depth[s], []).extend(bench_of[n] for n in members)
    return [sorted(out[d]) for d in sorted(out)], {b: set(below[n]) for n, b in bench_of.items()}


def _finished(tag, paths, runs_dir=os.path.join(".lss", "runs")):
    """bench@crate of every function of the tagged run with a result: a process that
    stopped (a crash, a lost machine) left the rest without one."""
    by_path = {p: c for c, p in paths.items()}
    done = set()
    for _, evs in _tag_events(tag, runs_dir):
        crate = by_path.get(evs[0].get("project"))
        done |= {f"{e.get('unit')}@{crate}" for e in evs if e.get("kind") == "unit_result"}
    return done


def _tag_events(tag, runs_dir=os.path.join(".lss", "runs")):
    """(path, events) of each events file of the tagged run, in run order, run_start first."""
    def number(path):
        m = re.search(r"run_(\d+)\.events", path)
        return (int(m.group(1)) if m else -1, path)
    out = []
    for path in sorted(glob.glob(os.path.join(runs_dir, "*.events.jsonl")), key=number):
        with open(path, encoding="utf-8") as f:
            evs = [json.loads(line) for line in f if line.strip()]
        start = next((e for e in evs if e.get("kind") == "run_start"), None)
        if start and start.get("tag") == tag:
            out.append((path, [start] + [e for e in evs if e is not start]))
    return out


def _with_callees(units, paths):
    """{crate: bench names} to run: each crate's set functions, then every function
    they call, directly or not, that is a unit of its own (opaque ones have no body).
    a callee's specs reach a caller only through the crate env of the process that
    proved them, so the callees run in the same process, before their callers; they
    are run, not counted (meta.json "callees")."""
    import callgraph
    import loader
    out = {}
    for crate in sorted({u["crate"] for u in units}):
        g = callgraph.for_project(paths[crate])
        by_lean = {b["lean_name"]: b["name"] for b in loader.load_rust_project(paths[crate])}
        mine = [u["bench"] for u in units if u["crate"] == crate]
        extra = {by_lean[c] for u in units if u["crate"] == crate for c in g.transitive_callees(u["lean_name"])
                 if c in by_lean and not g.is_opaque(c)}
        out[crate] = mine + sorted(extra - set(mine))
    return out


# ---- statistics ----

def wilson(k, n, z=1.96):
    """95% Wilson score interval for k of n (good coverage at small n, unlike the
    normal approximation)."""
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    d = 1 + z * z / n
    mid = (p + z * z / (2 * n)) / d
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, mid - half), min(1.0, mid + half))


def sign_test(gains, losses):
    """exact two-sided sign test on the functions whose verdict changed."""
    n = gains + losses
    if n == 0:
        return 1.0
    k = max(gains, losses)
    return min(1.0, 2 * sum(math.comb(n, i) for i in range(k, n + 1)) / 2 ** n)


# ---- reports ----

def results(tag, runs_dir=os.path.join(".lss", "runs")):
    """per function of the tagged run: status, spec counts, dollars, tokens, Lean and
    wall seconds. functions of the set with no result are unknown (reason: no result)."""
    with open(os.path.join(".lss", "bench", tag, "meta.json"), encoding="utf-8") as f:
        meta = json.load(f)
    rows = {u: {"status": "unknown", "reason": "no result", "usd": 0.0, "input": 0, "output": 0,
                "lean_s": 0.0, "seconds": 0.0, "proved": 0, "generated": 0, "result_spec": None,
                "not_compiled": 0, "negatives": [0, 0]} for u in meta["units"]}
    callees = set(meta.get("callees", []))
    meta["pins"] = []
    for _, evs in _tag_events(tag, runs_dir):  # a resumed run has several files, in run order
        if evs[0].get("pins") not in meta["pins"]:
            meta["pins"].append(evs[0].get("pins"))
        crate = next((c for c, p in meta["paths"].items() if p == evs[0].get("project")), None)
        for e in evs:
            key = f"{e.get('unit')}@{crate}"
            if key in callees and e["kind"] == "llm":
                meta["callee_usd"] = meta.get("callee_usd", 0.0) + e.get("usd", 0.0)
            if key not in rows:
                continue
            r = rows[key]
            if e["kind"] == "llm":
                r["usd"] += e.get("usd", 0.0)
                r["input"] += e.get("input_tokens", 0)
                r["output"] += e.get("output_tokens", 0)
            elif e["kind"] == "lean":
                r["lean_s"] += e.get("elapsed", 0.0)
            elif e["kind"] == "verdict" and e.get("fail_gate") == "g1":
                r["not_compiled"] += 1  # the well-formedness gate: the statement does not elaborate
            elif e["kind"] == "verdict" and e.get("status") == "proved":
                if e.get("negatives"):
                    r["negatives"] = [a + b for a, b in zip(r["negatives"], e["negatives"])]
                # True once a proved spec rules out a wrong result on the inputs at large;
                # "narrow" while those that do hold only on few of the sampled inputs (a
                # loop's empty range); False while every one checked accepts every wrong
                # output tried; None if none could be checked
                got = e.get("rules_out_wrong")
                got = "narrow" if got and e.get("narrow") else got
                rank = {None: 0, False: 1, "narrow": 2, True: 3}
                if got is not None and rank[got] > rank[r["result_spec"]]:
                    r["result_spec"] = got
            elif e["kind"] == "unit_result":
                r.update({k: e[k] for k in ("status", "seconds") if k in e})
                r.update({k: e.get(k, 0) for k in ("proved", "generated")})
                r["reason"] = e.get("reason", "")
    return meta, rows


def report(tag):
    from metrics import yield_counts
    meta, rows = results(tag)
    print(f"{tag}: set {meta['set']}, {len(rows)} functions, overrides {meta['overrides'] or 'none'}")
    repos = sorted({(p or {}).get("repo", "not recorded") for p in meta["pins"]})
    print(f"code: {', '.join(repos) or 'no run'}"
          + ("  WARNING: the tag's processes ran different code or Lean projects" if len(meta["pins"]) > 1 else ""))
    print(f"{'function':<44} {'status':<15} {'proved':>7} {'$':>7} {'in':>8} {'out':>7} {'lean s':>7} {'wall s':>7}")
    for u, r in rows.items():
        why = f"  ({r['reason']})" if r["reason"] else ""
        print(f"{u:<44} {r['status']:<15} {r['proved']:>3}/{r['generated']:<3} {r['usd']:>7.2f} "
              f"{r['input']:>8} {r['output']:>7} {r['lean_s']:>7.0f} {r['seconds']:>7.0f}{why}")
    statuses = [r["status"] for r in rows.values()]
    k, n = yield_counts(statuses)
    lo, hi = wilson(k, n)
    kt = sum(1 for s in statuses if s == "proved_total")
    lt, ht = wilson(kt, n)
    print(f"functions with a kernel-proved spec: {k} of {n} ({k / n if n else 0:.0%}, 95% CI {lo:.0%}-{hi:.0%})")
    # the paper's measures over candidates (their names in SpecRL in brackets): yield is
    # proved / generated, compilable the candidates the well-formedness gate admits
    # (Compilable), completeness the negative tests proved specs reject (Completeness)
    gen = sum(r["generated"] for r in rows.values())
    prov = sum(r["proved"] for r in rows.values())
    per = [r["proved"] / r["generated"] for r in rows.values() if r["generated"]]
    print(f"yield (proved / generated): {prov} of {gen} ({prov / gen if gen else 0:.0%}); "
          f"mean over functions {sum(per) / len(per) if per else 0:.0%}")
    nc = sum(r["not_compiled"] for r in rows.values())
    print(f"compilable: {gen - nc} of {gen} candidates pass the well-formedness gate")
    rej, tried = (sum(r["negatives"][i] for r in rows.values()) for i in (0, 1))
    print(f"completeness: proved specs reject {rej} of {tried} negative tests ({rej / tried if tried else 0:.0%})")
    measured = os.path.join(".lss", "bench", tag, "precision.json")
    if os.path.exists(measured):
        import precision
        with open(measured, encoding="utf-8") as f:
            print("\n".join(precision.summary(json.load(f)["functions"])))
    else:
        print(f"precision: not measured (python tools/bench.py precision {tag})")
    print(f"total correctness: {kt} of {n} ({lt:.0%}-{ht:.0%})")
    about = [r["result_spec"] for r in rows.values()]
    print(f"a proved spec that rules out a wrong result: {about.count(True)} of {n}; only on a narrow set of "
          f"inputs: {about.count('narrow')}; proved specs that only say the call succeeds: {about.count(False)}; "
          f"not checked: "
          f"{sum(1 for r in rows.values() if r['result_spec'] is None and r['status'].startswith('proved'))}")
    print("status counts: " + ", ".join(f"{s}={statuses.count(s)}" for s in sorted(set(statuses))))
    usd = sum(r["usd"] for r in rows.values())
    print(f"cost: ${usd:.2f} total, ${usd / max(1, len(rows)):.2f} per function; "
          f"wall {sum(r['seconds'] for r in rows.values()) / 3600:.1f} h; "
          f"Lean {sum(r['lean_s'] for r in rows.values()) / 3600:.1f} h")
    if meta.get("callees"):
        print(f"callees run first so callers can use their specs (not counted above): "
              f"{len(meta['callees'])} functions, ${meta.get('callee_usd', 0.0):.2f}")
    by_set = defaultdict(list)
    for u, st in meta.get("sets", {}).items():
        by_set[st].append(rows[u]["status"])
    if len(by_set) > 1:  # all: each set's yield apart, the test set's being the held-out number
        for st in sorted(by_set):
            kk, nn = yield_counts(by_set[st])
            lo_s, hi_s = wilson(kk, nn)
            print(f"  set {st}: {kk} of {nn} ({kk / nn if nn else 0:.0%}, 95% CI {lo_s:.0%}-{hi_s:.0%})")
    by_kind = defaultdict(list)
    for u, ks in meta.get("kinds", {}).items():
        for kd in ks:
            by_kind[kd].append(rows[u]["status"])
    for kd in sorted(by_kind):
        kk, nn = yield_counts(by_kind[kd])
        print(f"  {kd}: {kk} of {nn}")
    return rows


def compare(a, b):
    _, ra = results(a)
    _, rb = results(b)
    both = [u for u in ra if u in rb]
    proved = lambda r: r["status"].startswith("proved")  # noqa: E731
    gains = [u for u in both if proved(rb[u]) and not proved(ra[u])]
    losses = [u for u in both if proved(ra[u]) and not proved(rb[u])]
    print(f"{a} -> {b}: {len(both)} functions in both")
    print(f"gained a proof: {len(gains)} {gains}")
    print(f"lost a proof: {len(losses)} {losses}")
    print(f"sign test on the {len(gains) + len(losses)} changed functions: p = {sign_test(len(gains), len(losses)):.3f}")
    diffs = sorted(rb[u]["usd"] - ra[u]["usd"] for u in both)
    med = diffs[len(diffs) // 2] if diffs else 0.0
    cheaper = sum(1 for d in diffs if d < 0)
    print(f"cost: ${sum(ra[u]['usd'] for u in both):.2f} -> ${sum(rb[u]['usd'] for u in both):.2f}; "
          f"median change per function ${med:+.2f}; cheaper on {cheaper} of {len(diffs)} "
          f"(sign test p = {sign_test(cheaper, sum(1 for d in diffs if d > 0)):.3f})")
    ta = sum(ra[u]["seconds"] for u in both) / 3600
    tb = sum(rb[u]["seconds"] for u in both) / 3600
    print(f"wall time: {ta:.1f} h -> {tb:.1f} h")
    return gains, losses


def main(argv=None):
    p = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check")
    s = sub.add_parser("select")
    s.add_argument("--size", type=int, default=None)
    s.add_argument("--seed", type=int, default=None)
    r = sub.add_parser("run")
    r.add_argument("set", choices=["dev", "test", "all"])
    r.add_argument("--tag", required=True)
    r.add_argument("--set", dest="overrides", action="append", metavar="TABLE.KEY=VALUE")
    r.add_argument("--final", action="store_true")
    r.add_argument("--suite", nargs="+", metavar="CRATE", help="run crates outside the split (set all)")
    r.add_argument("--jobs", type=int, default=1, help="crates run at once, each in its own process")
    r.add_argument("--resume", action="store_true", help="finish a run of this tag that stopped")
    r.add_argument("--workers", type=int, default=1,
                   help="processes per crate at once: its functions run depth by depth, each depth split over them")
    pr = sub.add_parser("precision")
    pr.add_argument("tag")
    pr.add_argument("--seed", type=int, default=0)
    rp = sub.add_parser("report")
    rp.add_argument("tag")
    c = sub.add_parser("compare")
    c.add_argument("a")
    c.add_argument("b")
    args = p.parse_args(argv)
    if args.cmd == "check":
        sys.exit(1 if any(check().values()) else 0)
    elif args.cmd == "select":
        import lss_config
        cfg = lss_config.bench_cfg()
        select(args.size or cfg["dev_size"], cfg["seed"] if args.seed is None else args.seed)
    elif args.cmd == "run":
        if args.suite and args.set != "all":
            sys.exit("--suite runs every function of the crates it names: use the set all")
        run(args.set, args.tag, _overrides(args.overrides), final=args.final,
            suite=[os.path.expanduser(p) for p in args.suite or []], jobs=args.jobs, resume=args.resume,
            workers=args.workers)
    elif args.cmd == "precision":
        import precision
        os.environ.pop("LSS_JOURNAL", None)  # evaluation needs no proved spec replayed
        precision.run(args.tag, seed=args.seed)
    elif args.cmd == "report":
        report(args.tag)
    else:
        compare(args.a, args.b)


if __name__ == "__main__":
    main()
