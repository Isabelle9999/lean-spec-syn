"""harness: per-function statuses from kernel-proved specs only. --static needs
no Lean."""
import os
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[attr-defined]

static = "--static" in sys.argv
fails = []

print(f"mode {'static' if static else 'full'}")


def check(name, ok, msg=""):
    if ok:
        print(f"  pass: {name}")
    else:
        print(f"  FAIL: {name}" + (f" ({msg})" if msg else ""))
        fails.append(name)


def _spec(status, stmt="f x ⦃ r => r = x ⦄"):
    return {"name": "s", "stmt": stmt, "status": status, "method": ""}


def run_static_metrics():
    import metrics
    import benchmarks
    import synth

    print("[metrics]")
    st = metrics.unit_status
    check("a function counts as proved only with a kernel-proved spec",
          st([_spec("unproved"), _spec("rejected")]) == "unknown"
          and st([_spec("unproved"), _spec("proved")]) == "proved_total")
    check("a function whose proved specs all allow divergence is proved_partial",
          st([_spec("proved", "f x ⦃ r => r = x ⦄div")]) == "proved_partial"
          and st([_spec("proved", "f x ⦃ r => r = x ⦄div"), _spec("proved")]) == "proved_total")
    check("a function whose only refuted specs are wrong guesses is unknown, not refuted",
          st([_spec("refuted"), _spec("unproved")]) == "unknown" and st([]) == "unknown")
    check("unknown functions stay in the yield denominator, skipped ones leave it",
          metrics.yield_counts(["proved_total", "proved_partial", "unknown", "unknown", "skipped"]) == (2, 4))
    rep = metrics.generate_report("f", [_spec("proved"), _spec("unproved")], 1.0, 3, 4)
    gone = ("soundness", "avg_clarity", "avg_uniqueness", "admissibility", "precision", "validated_count",
            "mutation_score")
    check("the report has a status and no ad hoc scores",
          rep["status"] == "proved_total" and rep["proved_count"] == 1 and rep["unproved_count"] == 1
          and not any(k in rep for k in gone)
          and not any(hasattr(metrics, f) for f in ("clarity_score", "uniqueness_score",
                                                    "admissibility_check", "soundness_score")),
          str(sorted(rep)))
    import lean
    import run
    check("no example store: wrong outputs an earlier run stored never reach a prompt or a check",
          not hasattr(lean, "ExampleStore") and "example_store" not in synth.LLMClient.generate_specs.__code__.co_varnames
          and "example_store" not in synth.validate.__code__.co_varnames
          and "example_store" not in synth.synthesize.__code__.co_varnames)
    check("the old mutation stage is gone: no refinement, mutation score or mutation engine",
          not any(hasattr(m, f) for m, f in ((synth, "refine"), (synth, "run_adversarial_tier"), (run, "refine"),
                                             (benchmarks, "evaluate"), (run, "evaluate"), (lean, "MutationEngine"))))
    check("post-completeness is gone", not hasattr(synth, "compute_post_completeness"))


def run_static_cancel():
    import threading
    import time
    import lean_server
    import run
    import synth

    print("[a timed-out function stops]")
    ended, swallowed = [], []

    def slow():
        try:
            while True:
                lean_server.cancel_point()  # what every Lean and LLM call does first
                time.sleep(0.01)
        except Exception:  # the pipeline's own handlers: Cancelled must pass them
            swallowed.append(1)
        finally:
            ended.append(1)
    before = threading.active_count()
    wait, run.CANCEL_WAIT = run.CANCEL_WAIT, 5  # a thread that does not stop fails this in seconds, not an hour
    try:
        res = run._with_timeout(slow, 0.1)
    except RuntimeError as e:
        res = str(e)
    finally:
        run.CANCEL_WAIT = wait
    check("a function whose time ran out stops at its next Lean or LLM call before the next one starts, "
          "through the pipeline's except Exception handlers",
          res == (None, True) and ended == [1] and not swallowed and not lean_server._cancel.is_set(),
          f"{res} {ended} {swallowed}")
    time.sleep(0.05)
    check("and its thread is gone", threading.active_count() <= before, str(threading.active_count()))

    import lean

    class _Server:
        def restarts(self):
            return 0

    checker = lean.LeanChecker()
    setattr(checker, "_aeneas_build_env", lambda project_dir: time.sleep(0.3) or {"ok": False, "error": "x"})

    def rebuilt():  # 0.3 s building the crate env, then 0.1 s of its own
        checker._aeneas_env_for("/crate")
        time.sleep(0.1)
        return "done"
    get_server, lean_server.get_server = lean_server.get_server, lambda *a, **k: _Server()
    try:
        res = run._with_timeout(rebuilt, 0.25)
    finally:
        lean_server.get_server = get_server
    check("a function's time does not count the seconds spent rebuilding the crate env: 0.1 s of its own "
          "fits its 0.25 s after a 0.3 s rebuild", res == ("done", False), str(res))
    res = run._with_timeout(lambda: time.sleep(0.4) or "late", 0.25)
    check("and a function past its time with no rebuild still times out", res == (None, True), str(res))

    sent = []

    class _Messages:
        def create(self, **kw):
            sent.append(kw)

    llm = synth.LLMClient.__new__(synth.LLMClient)
    llm.c, llm._method_ctx = type("C", (), {"messages": _Messages()})(), ""
    ran = []

    class _Server:  # what a check runs once it starts
        def _check(self, *a):
            ran.append(a)
    stops = []
    lean_server._cancel.set()
    try:
        for call in (lambda: lean_server.LeanServer.check(_Server(), "x"), lambda: llm._ask("p")):  # type: ignore[arg-type]
            try:
                call()
            except lean_server.Cancelled:
                stops.append(1)
    finally:
        lean_server._cancel.clear()
    check("a Lean check and an LLM request both stop before they start once the time is up",
          stops == [1, 1] and not ran and not sent, f"{stops} {ran} {sent}")


def _read_events(path):
    import json
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def run_static_results():
    import argparse
    import json
    import tempfile
    import time
    import events
    import lss_config

    print("[results]")
    old_cwd = os.getcwd()
    tmp = tempfile.mkdtemp()
    os.chdir(tmp)
    try:
        import run
        check("importing run starts no run log", not os.path.exists(".lss/runs"))
        import builtins
        os.makedirs(".lss/runs")
        for f in ("run_2.txt", "run_7.txt", "run_7.events.jsonl"):
            open(os.path.join(".lss/runs", f), "w").close()
        orig_print = builtins.print
        try:
            run._start_log()
        finally:
            builtins.print = orig_print
        check("a new run id is one past the highest in use, never a reused one", run._run_id == 8, str(run._run_id))

        events.configure(1, {"t": 1})
        path = events.log_path()
        assert path is not None
        args = argparse.Namespace(verbose=False, debug=False, timeout=5)
        bm = {"name": "b1", "lean_code": "def f (x : Nat) : Nat := x", "func_name": "f"}

        def fake_synth(*a, **k):
            events.emit("probe")
            return [_spec("proved"), _spec("unproved")]

        saved = (run.synthesize, run.check_trait_obligations)
        run.check_trait_obligations = lambda *a, **k: {"trait_found": False}
        try:
            run.synthesize = fake_synth
            run.run_bench(bm, args, None, None)
            evs = _read_events(path)
            probe = [e for e in evs if e["kind"] == "probe"]
            res = [e for e in evs if e["kind"] == "unit_result"]
            check("every event of a function carries its unit, inside the timeout thread too",
                  len(probe) == 1 and probe[0].get("unit") == "b1", str(probe))
            check("a function ends with one unit_result: status, spec counts and seconds",
                  len(res) == 1 and res[0]["unit"] == "b1" and res[0]["status"] == "proved_total"
                  and res[0]["proved"] == 1 and res[0]["unproved"] == 1 and res[0]["generated"] == 2
                  and res[0]["seconds"] >= 0, str(res))

            run.synthesize = lambda *a, **k: time.sleep(3)
            import contextlib
            import io
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                run.run_bench(dict(bm, name="b2"), argparse.Namespace(**{**vars(args), "timeout": 1}),
                              None, None)
            check("a function's name is printed when it starts, not only when it ends",
                  buf.getvalue().lstrip().startswith("--- b2 ---") and "timeout after 1s" in buf.getvalue(), buf.getvalue())
            res = [e for e in _read_events(path) if e["kind"] == "unit_result" and e["unit"] == "b2"]
            check("a timeout still ends with one unit_result, status unknown",
                  len(res) == 1 and res[0]["status"] == "unknown" and res[0]["reason"] == "timeout", str(res))

            def proves_then_slows(*a, **k):  # two specs decided, one proved (it was unproved first), then slow
                for st in ("unproved", "proved"):
                    events.emit("verdict", stmt="f x ⦃ r => r = x ⦄", status=st)
                events.emit("verdict", stmt="f x ⦃ r => r = 0 ⦄", status="unproved")
                time.sleep(3)
            run.synthesize = proves_then_slows
            with contextlib.redirect_stdout(io.StringIO()):
                run.run_bench(dict(bm, name="b2p"), argparse.Namespace(**{**vars(args), "timeout": 1}), None, None)
            res = [e for e in _read_events(path) if e["kind"] == "unit_result" and e["unit"] == "b2p"]
            check("a function that runs out of time keeps the specs it proved before: its unit_result counts each "
                  "spec's last verdict, so a proved one makes it proved",
                  len(res) == 1 and res[0]["status"] == "proved_total" and res[0]["reason"] == "timeout"
                  and (res[0]["generated"], res[0]["proved"], res[0]["unproved"]) == (2, 1, 1), str(res))

            def boom(*a, **k):
                raise ValueError("x")
            run.synthesize = boom
            raised = False
            try:
                run.run_bench(dict(bm, name="b3"), args, None, None)
            except ValueError:
                raised = True
            res = [e for e in _read_events(path) if e["kind"] == "unit_result" and e["unit"] == "b3"]
            check("a crash ends with unit_result unknown and is raised again",
                  raised and len(res) == 1 and res[0]["status"] == "unknown"
                  and res[0]["reason"] == "crash: ValueError", str(res))

            asked = []
            run.synthesize = lambda *a, **k: asked.append(1) or []
            try:
                out = run.run_bench(dict(bm, name="b4", source="rust-aeneas"), args, None, _Builds({"/s/bad"}),
                                    project_dir="/s/bad")
            except Exception as e:  # an attempt that went ahead, and failed on the fake checker
                out = repr(e)
            res = [e for e in _read_events(path) if e["kind"] == "unit_result" and e["unit"] == "b4"]
            check("a function whose crate does not build is unknown at once, with the build error, before any LLM call",
                  out is None and not asked and len(res) == 1 and res[0]["status"] == "unknown"
                  and res[0]["reason"] == "crate env: :12:4: error: Unknown identifier `x`", str(res))

            import lean

            class _Unavailable:  # a crate env that times out twice on a loaded machine
                def _aeneas_env_for(self, p):
                    raise lean.CrateEnvUnavailable(f"{p}: rc 1, timed out True")

            class _Builds2(_Builds):  # builds, and gives a unit its prompt context
                def unit_context(self, p, name):
                    return ""

            def env_lost(*a, **k):  # mid-function, through the pipeline's own handlers
                try:
                    _Unavailable()._aeneas_env_for("/s/slow")
                except Exception:
                    asked.append("swallowed")
                return []
            stops = []
            for name, checker, synth_fn in (("b5", _Unavailable(), lambda *a, **k: asked.append(1) or []),
                                            ("b6", _Builds2(), env_lost)):
                asked.clear()
                run.synthesize = synth_fn
                try:
                    with contextlib.redirect_stdout(io.StringIO()):
                        run.run_bench(dict(bm, name=name, source="rust-aeneas"), args, None, checker,
                                      project_dir="/s/slow")
                except SystemExit as e:
                    stops.append(e.code)
            res = [e for e in _read_events(path) if e["kind"] == "unit_result" and e["unit"] in ("b5", "b6")]
            check("a crate env that cannot be built on this machine (twice timed out) stops the process with "
                  "code 3 and leaves the function without a result, before or during the function, so --resume runs "
                  "it again; it is never recorded as a crate that does not build",
                  stops == [3, 3] and not res and "swallowed" not in asked, f"{stops} {res} {asked}")
        finally:
            run.synthesize, run.check_trait_obligations = saved
    finally:
        os.chdir(old_cwd)

    import incremental
    curr = incremental.compute_current_hashes([{"name": "a", "lean_code": "x"}, {"name": "b", "lean_code": "y"}],
                                              "v4.31.0", "c1")
    check("a function that crashed or timed out keeps no fingerprint, so it runs again",
          incremental.kept_hashes(curr, {"a"})["benches"] == {"a": curr["benches"]["a"]})
    check("specs made by another synthesizer commit, or by uncommitted code, are never carried forward",
          incremental.affected_benches(curr, curr) == set()
          and incremental.affected_benches(curr, {**curr, "code": "c2"}) == {"a", "b"}
          and incremental.affected_benches(curr, {**curr, "code": None}) == {"a", "b"})
    import subprocess
    import tempfile
    with tempfile.TemporaryDirectory() as g:
        def sh(*a):
            subprocess.run(["git", "-C", g, "-c", "user.name=t", "-c", "user.email=t@t", *a], capture_output=True, check=True)
        sh("init", "-q")
        with open(os.path.join(g, "f.py"), "w") as f:
            f.write("x = 1\n")
        sh("add", "f.py")
        sh("commit", "-qm", "c")
        clean, other = incremental.code_version("s1", g), incremental.code_version("s2", g)
        with open(os.path.join(g, "f.py"), "a") as f:
            f.write("y = 2\n")
        dirty = incremental.code_version("s1", g)
    check("the code version is the commit and the run's settings, and none with uncommitted changes",
          clean is not None and other is not None and clean != other and dirty is None, f"{clean} {other} {dirty}")
    rust = {"name": "rust_f", "lean_code": "import Aeneas\nimport C.Code.Funs\n", "lean_name": "C.f"}
    check("a Rust unit's fingerprint covers its crate's code, not only its import lines",
          incremental.bench_hash({**rust, "func_source": "def f := 1"}) != incremental.bench_hash({**rust, "func_source": "def f := 2"})
          and incremental.bench_hash(rust) != incremental.bench_hash({**rust, "lean_name": "C.g"}))
    import lean
    native, aeneas = (os.path.abspath(lss_config.project_dir(n)) for n in ("lean-native", "aeneas"))
    check("a Lean run checks in lean-native, its hammer too, and a Rust run in the aeneas project",
          run._lean_project(argparse.Namespace(lean_project=None, rust_project=None)) == native
          and os.path.abspath(lean._PROJECT_DIR) == native
          and os.path.abspath(lss_config.hammer_project_dir() or "") == native
          and run._lean_project(argparse.Namespace(lean_project=None, rust_project="/c")) == aeneas,
          f"{lean._PROJECT_DIR} {lss_config.hammer_project_dir()}")
    base = json.dumps(lss_config.config(), sort_keys=True)
    os.environ["LSS_OVERRIDES"] = json.dumps({"proof": {"rust_hammer": True}})
    lss_config._CFG = None
    try:
        on = lss_config.proof_cfg()["rust_hammer"]
        changed = json.dumps(lss_config.config(), sort_keys=True) != base
    finally:
        del os.environ["LSS_OVERRIDES"]
        lss_config._CFG = None
    check("a bench variant's overrides change the config the run hashes",
          on is True and changed and lss_config.proof_cfg()["rust_hammer"] is False)


def _unit(crate, name, family=None, lines=10, callees=0, **shape):
    u = {"crate": crate, "bench": name, "lean_name": f"{crate}.{name}", "family": family or name,
         "lines": lines, "callees": callees}
    u.update({k: shape.get(k, False) for k in ("loop", "diverge", "generic", "mutual", "self_rec")})
    return u


def _units():
    return [
        _unit("A", "a1", loop=True, lines=40), _unit("A", "a1_loop", family="a1", loop=True, diverge=True, lines=60),
        _unit("A", "a2", lines=5), _unit("A", "a3", generic=True, lines=12),
        # harder than a3 and c1 by size alone: without coverage first, generic and self_rec go unpicked
        _unit("A", "a4", diverge=True, lines=50), _unit("A", "a5", loop=True, lines=45),
        _unit("C", "c5", loop=True, diverge=True, lines=30),
        _unit("B", "b1", mutual=True, lines=20), _unit("B", "b2", mutual=True, lines=22),
        _unit("B", "b3", callees=9, lines=30), _unit("B", "b4", lines=3),
        _unit("C", "c1", self_rec=True, lines=15), _unit("C", "c2", lines=80, callees=2),
        _unit("C", "c3", lines=4), _unit("C", "c4", diverge=True, lines=9),
    ]


class _Builds:
    """a checker whose crate envs build, except the paths in `bad`."""

    def __init__(self, bad=()):
        self.bad = set(bad)

    def _aeneas_env_for(self, p):
        return {"ok": p not in self.bad, "error": "" if p not in self.bad else ":12:4: error: Unknown identifier `x`"}


class _FakeGraph:
    def __init__(self, crate, defs, groups=()):  # defs: name -> (lines, callees, opaque)
        self.crate = crate
        self.defs = defs
        self.names = set(defs)
        grouped = {n for g in groups for n in g}
        self.sccs = [frozenset(g) for g in groups] + [frozenset([n]) for n in sorted(defs) if n not in grouped]

    def def_text(self, n):
        return "\n".join(["x"] * self.defs[n][0])

    def scc_of(self, n):
        return next(i for i, c in enumerate(self.sccs) if n in c)

    def generic(self, n):
        return False

    def callees(self, n):
        return set()

    def transitive_callees(self, n):
        return set(self.defs[n][1])

    def is_opaque(self, n):
        return self.defs[n][2]


def run_static_callees():
    import json
    import tempfile
    import callgraph
    import loader
    from tools import bench

    print("[callees]")
    g = _FakeGraph("A", {"A.g": (30, ["A.f", "A.o", "A.deep"], False), "A.f": (10, ["A.deep"], False),
                         "A.o": (5, [], True), "A.deep": (8, [], False), "A.alone": (4, [], False)})
    benches = [{"name": "rust_" + n.split(".")[1], "lean_name": n} for n in g.defs]
    with Patch((callgraph, "for_project", lambda p: g), (loader, "load_rust_project", lambda p: benches)):
        runs = bench._with_callees([{"crate": "A", "bench": "rust_g", "lean_name": "A.g"}], {"A": "/s/a"})
    check("a set function's callees run after it, its opaque callees and functions it does not call left out",
          runs == {"A": ["rust_g", "rust_deep", "rust_f"]}, str(runs))

    old_cwd = os.getcwd()
    tmp = tempfile.mkdtemp()
    os.chdir(tmp)
    try:
        os.makedirs(os.path.join(".lss", "bench", "t"))
        os.makedirs(os.path.join(".lss", "runs"))
        with open(os.path.join(".lss", "bench", "t", "meta.json"), "w", encoding="utf-8") as f:
            json.dump({"set": "dev", "units": ["rust_g@A"], "callees": ["rust_f@A"], "paths": {"A": "/s/a"},
                       "overrides": {}}, f)
        evs = [{"kind": "run_start", "tag": "t", "project": "/s/a"},
               {"kind": "llm", "unit": "rust_f", "usd": 0.25, "input_tokens": 9, "output_tokens": 9},
               {"kind": "unit_result", "unit": "rust_f", "status": "proved_total", "seconds": 5, "proved": 1, "generated": 1},
               {"kind": "llm", "unit": "rust_g", "usd": 0.5, "input_tokens": 1, "output_tokens": 1},
               {"kind": "unit_result", "unit": "rust_g", "status": "unknown", "seconds": 7, "proved": 0, "generated": 2}]
        with open(os.path.join(".lss", "runs", "run_1.events.jsonl"), "w", encoding="utf-8") as f:
            f.write("\n".join(json.dumps(e) for e in evs) + "\n")
        meta, rows = bench.results("t")
    finally:
        os.chdir(old_cwd)
    check("a callee run only for its caller is not a result: no row, its dollars counted apart",
          list(rows) == ["rust_g@A"] and rows["rust_g@A"]["status"] == "unknown" and rows["rust_g@A"]["usd"] == 0.5
          and meta.get("callee_usd") == 0.25, f"{rows} {meta.get('callee_usd')}")


def run_static_bench():
    import contextlib
    import io
    import json
    import subprocess
    import tempfile
    import callgraph
    import loader
    import lss_config
    from tools import bench

    print("[bench]")
    dev = bench.pick(_units(), 6, seed=0, per_crate=2)
    kinds = {k for u in dev for k in u["kinds"]}
    present = {k for u in _units() for k in ("loop", "diverge", "generic", "mutual", "self_rec") if u[k]}
    check("the dev pick covers every kind of hard function and every crate",
          present <= kinds and {"deep", "large"} <= kinds and {u["crate"] for u in dev} == {"A", "B", "C"},
          f"{[u['bench'] for u in dev]} {kinds}")
    check("at most one function per loop family and per_crate per crate",
          len({u["family"] for u in dev}) == len(dev)
          and max(sum(1 for u in dev if u["crate"] == c) for c in "ABC") <= 2)
    again = bench.pick(_units(), 6, seed=0, per_crate=2)
    check("the pick is fixed by the seed", [u["bench"] for u in dev] == [u["bench"] for u in again])
    check("the easiest functions are left out", not {"a2", "b4", "c3"} & {u["bench"] for u in dev},
          str([u["bench"] for u in dev]))

    tmp = tempfile.mkdtemp()
    old_cwd = os.getcwd()
    graphs = {"/s/a": _FakeGraph("A", {"A.f": (10, [], False), "A.g": (30, ["A.f"], False), "A.o": (5, [], True)}),
              "/s/b": _FakeGraph("B", {"B.h": (12, [], False)})}
    benches = {p: [{"name": "rust_" + n.split(".")[1], "lean_name": n} for n in g.defs] for p, g in graphs.items()}
    cfg = lambda: {"suite": ["/s/a", "/s/b"], "dev_size": 2, "seed": 0}  # noqa: E731
    calls = []

    def fake_run(argv, stdout=None, stderr=None, env=None):
        calls.append((argv, env))
        return subprocess.CompletedProcess(argv, 0)

    os.chdir(tmp)
    try:
        with Patch((callgraph, "for_project", lambda p: graphs[p]), (loader, "load_rust_project", lambda p: benches[p]),
                   (loader, "load_manifest", lambda p: {}), (loader, "detect_crate", lambda p, m: graphs[p].crate),
                   (lss_config, "bench_cfg", cfg), (subprocess, "run", fake_run)):
            with contextlib.redirect_stdout(io.StringIO()):
                split = bench.select(2, 0, checker=_Builds())
            dev_keys = {(u["crate"], u["bench"]) for u in split["dev"]}
            test_keys = {(u["crate"], u["bench"]) for u in split["test"]}
            check("the test set is every other function, never a dev one, and no opaque one",
                  len(dev_keys) == 2 and not dev_keys & test_keys
                  and dev_keys | test_keys == {("A", "rust_f"), ("A", "rust_g"), ("B", "rust_h")},
                  f"{dev_keys} {test_keys}")
            try:
                bench.run("test", "t", {}, checker=_Builds())
                refused = False
            except SystemExit:
                refused = True
            check("the test set runs only with --final", refused and not calls)
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("dev", "base", bench._overrides(["proof.rust_hammer=true", "proof.split_seconds=60"]),
                          checker=_Builds())
            by_crate = {a[a.index("--rust-project") + 1]: a[a.index("--bench") + 1:a.index("--force-full")]
                        for a, _ in calls}
            argv, env = calls[0] if calls else ([], {})
            with open(os.path.join(".lss", "bench", "base", "meta.json"), encoding="utf-8") as f:
                meta = json.load(f)
            dev_a = [b for c, b in sorted(dev_keys) if c == "A"]
            want_a = dev_a + (["rust_f"] if "rust_g" in dev_a and "rust_f" not in dev_a else [])
            check("each crate runs in one process, its set functions first, then the functions they call, "
                  "with the tag, the overrides and the tag's own cache",
                  len(calls) == len({c for c, _ in dev_keys}) and "--force-full" in argv
                  and by_crate.get("/s/a", []) == want_a
                  and by_crate.get("/s/b", []) == [b for c, b in sorted(dev_keys) if c == "B"]
                  and env.get("LSS_BENCH_TAG") == "base"
                  and env.get("LSS_CACHE_PATH") == os.path.join(".lss", "bench", "base", "cache-A.json")
                  and json.loads(env.get("LSS_OVERRIDES", "{}")) == {"proof": {"rust_hammer": True, "split_seconds": 60}},
                  f"{calls} {dev_keys}")
            check("a callee run only for its caller is listed apart and not counted",
                  meta.get("callees") == [f"{b}@A" for b in want_a if b not in dev_a]
                  and sorted(meta["units"]) == sorted(f"{b}@{c}" for c, b in dev_keys), str(meta))
            n = len(calls)
            try:
                bench.run("dev", "base", {}, checker=_Builds())
                reused = True
            except SystemExit:
                reused = False
            check("a tag already run is refused, so two runs are never mixed", not reused and len(calls) == n)
            stopped = []
            for step in (lambda: bench.select(2, 0, checker=_Builds({"/s/b"})),
                         lambda: bench.run("dev", "base2", {}, checker=_Builds({"/s/a", "/s/b"}))):
                try:
                    with contextlib.redirect_stdout(io.StringIO()):
                        step()
                except SystemExit as e:
                    stopped.append(str(e))
            check("a crate whose Lean code does not build stops select and run before any function is attempted",
                  len(stopped) == 2 and all("/s/b" in m for m in stopped) and len(calls) == n
                  and not os.path.exists(os.path.join(".lss", "bench", "base2", "meta.json")), str(stopped))
        probe = ("import contextlib, io, sys\nsys.path.insert(0, '.')\nfrom tools import bench\n"
                 "class C:\n    def _aeneas_env_for(self, p):\n        return {'ok': True, 'error': ''}\n"
                 "with contextlib.redirect_stdout(io.StringIO()):\n    out = bench.check(['/x'], C())\nprint(out)")
        r = subprocess.run([sys.executable, "-c", probe], cwd=old_cwd, capture_output=True, text=True)
        check("the build check runs with stdout captured, in a fresh process, as the full harness test runs it",
              r.returncode == 0 and "{'/x': None}" in r.stdout, (r.stderr or r.stdout)[-300:])
        bad = []
        for arg in ("proof.rust_hamer=true", "proof.rust_hammer=False", "rust_hammer=true"):
            try:
                bench._overrides([arg])
            except SystemExit:
                bad.append(arg)
        check("a --set key not in lss.toml, or a value that is not JSON, is refused", len(bad) == 3, str(bad))

        # a mutual-recursion group is one seat: its second member never takes a seat
        groups = {"/s/m": _FakeGraph("M", {"M.even": (40, ["M.odd"], False), "M.odd": (40, ["M.even"], False),
                                           "M.plain": (12, [], False)}, groups=[("M.even", "M.odd")]),
                  "/s/b": graphs["/s/b"]}
        gbench = {"/s/m": [{"name": "rust_" + n.split(".")[1], "lean_name": n} for n in groups["/s/m"].defs],
                  "/s/b": benches["/s/b"]}
        with Patch((callgraph, "for_project", lambda p: groups[p]), (loader, "load_rust_project", lambda p: gbench[p]),
                   (lss_config, "bench_cfg", lambda: {"suite": ["/s/m", "/s/b"], "dev_size": 3, "seed": 0})):
            with contextlib.redirect_stdout(io.StringIO()):
                gsplit = bench.select(3, 0, checker=_Builds())
        gdev = {u["bench"] for u in gsplit["dev"]}
        gtest = {u["bench"] for u in gsplit["test"]}
        gheld = {u["bench"] for u in gsplit["held_back"]}
        check("a mutual-recursion group takes one dev seat, not one per member",
              len(gdev & {"rust_even", "rust_odd"}) == 1 and "rust_plain" in gdev, str(gdev))
        check("the rest of a dev function's group is held back, never in the test set",
              len(gheld) == 1 and gheld <= {"rust_even", "rust_odd"} and not gtest & {"rust_even", "rust_odd"},
              f"{gheld} {gtest}")

        # events of two tagged runs (and one untagged), for report and compare
        os.makedirs(".lss/runs", exist_ok=True)
        meta = {"set": "dev", "units": ["u1@A", "u2@A", "u3@A"], "kinds": {"u1@A": ["loop"], "u2@A": [], "u3@A": ["loop"]},
                "paths": {"A": "/s/a"}, "overrides": {}}
        for tag, res in (("base", {"u1": "proved_total", "u2": "unknown"}),
                         ("new", {"u1": "proved_total", "u2": "proved_partial", "u3": "unknown"})):
            os.makedirs(f".lss/bench/{tag}", exist_ok=True)
            with open(f".lss/bench/{tag}/meta.json", "w") as f:
                json.dump(meta, f)
            with open(f".lss/runs/run_{tag}.events.jsonl", "w") as f:
                f.write(json.dumps({"kind": "run_start", "tag": tag, "project": "/s/a"}) + "\n")
                f.write(json.dumps({"kind": "verdict", "unit": "u1", "status": "proved", "negatives": [3, 4]}) + "\n")
                f.write(json.dumps({"kind": "verdict", "unit": "u2", "status": "rejected", "fail_gate": "g1"}) + "\n")
                for u, st in res.items():
                    f.write(json.dumps({"kind": "llm", "unit": u, "usd": 0.5, "input_tokens": 100, "output_tokens": 10}) + "\n")
                    f.write(json.dumps({"kind": "llm", "unit": u, "usd": 0.25, "input_tokens": 50, "output_tokens": 5}) + "\n")
                    f.write(json.dumps({"kind": "unit_result", "unit": u, "status": st, "seconds": 60,
                                        "proved": 1, "generated": 3}) + "\n")
        with open(".lss/runs/run_other.events.jsonl", "w") as f:
            f.write(json.dumps({"kind": "run_start", "tag": "", "project": "/s/a"}) + "\n")
            f.write(json.dumps({"kind": "unit_result", "unit": "u3", "status": "proved_total"}) + "\n")
        _, rows = bench.results("base")
        check("a function's dollars and tokens are summed from its own events",
              rows["u1@A"]["usd"] == 0.75 and rows["u1@A"]["input"] == 150 and rows["u1@A"]["output"] == 15,
              str(rows["u1@A"]))
        check("a function with no result is unknown, and another run's result is not used",
              rows["u3@A"]["status"] == "unknown" and rows["u3@A"]["reason"] == "no result", str(rows["u3@A"]))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            bench.report("base")
        check("the functions with a proved spec count unknown functions in their denominator, with a Wilson interval",
              "functions with a kernel-proved spec: 1 of 3 (33%, 95% CI 6%-79%)" in out.getvalue(), out.getvalue())
        check("yield is proved / generated over candidates, also as a mean over functions; compilable counts "
              "the candidates the well-formedness gate admits; completeness the negative tests proved specs reject",
              "yield (proved / generated): 2 of 6 (33%); mean over functions 33%" in out.getvalue()
              and "compilable: 5 of 6 candidates pass the well-formedness gate" in out.getvalue()
              and "completeness: proved specs reject 3 of 4 negative tests (75%)" in out.getvalue(), out.getvalue())
        check("a run whose precision was not measured says so, and how to measure it",
              "precision: not measured (python tools/bench.py precision base)" in out.getvalue(), out.getvalue())
        with open(".lss/bench/new/precision.json", "w") as f:
            json.dump({"seed": 0, "cap": 40, "functions": {"u1": {
                "mutants": 9, "measured": 8, "specs": 1, "specs_not_evaluated": 0, "stillborn": 1, "timed_out": 1,
                "not_shown_to_differ": 3, "certified": 4, "killed": 3, "survivors": ["x"], "kills_by_spec": {}}}}, f)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            bench.report("new")
        check("a measured run's report gives precision, killed / certified mutants, after completeness",
              "completeness:" in out.getvalue() and "precision: proved specs kill 3 of 4 certified mutants (75%)"
              in out.getvalue() and out.getvalue().index("completeness:")
              < out.getvalue().index("precision: proved specs kill 3 of 4 certified mutants (75%)"), out.getvalue())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            gains, losses = bench.compare("base", "new")
        check("compare pairs functions and tests the changed ones",
              gains == ["u2@A"] and losses == [] and "p = 1.000" in out.getvalue(), out.getvalue())
    finally:
        os.chdir(old_cwd)

    lo, hi = bench.wilson(0, 10)
    lo5, hi5 = bench.wilson(5, 10)
    check("the Wilson interval matches published values",
          lo == 0.0 and abs(hi - 0.2775) < 1e-4 and abs(lo5 - 0.2366) < 1e-4 and abs(hi5 - 0.7634) < 1e-4,
          f"{(lo, hi)} {(lo5, hi5)}")
    check("the sign test is exact",
          bench.sign_test(6, 0) == 0.03125 and bench.sign_test(8, 2) == 0.109375 and bench.sign_test(0, 0) == 1.0)


def run_full_select():
    """the dev pick on FeatureSuite's real unit graph (the suite itself is picked on
    Bobbi's machine by the last step of this PR)."""
    import contextlib
    import io
    import tempfile
    import lss_config
    from tools import bench

    print("[full: select on FeatureSuite]")
    rust_dir = os.path.expanduser("~/rust_benchmarks")
    if not os.path.isdir(os.path.join(rust_dir, "FeatureSuite", "Code")):
        check("~/rust_benchmarks/FeatureSuite/Code exists", False, "not a directory")
        return
    cfg = lambda: {"suite": [rust_dir], "dev_size": 5, "seed": 0}  # noqa: E731
    old_cwd = os.getcwd()
    os.chdir(tempfile.mkdtemp())
    try:
        with Patch((lss_config, "bench_cfg", cfg)), contextlib.redirect_stdout(io.StringIO()):
            split = bench.select(5, 0)
            first = Path(bench.SPLIT).read_text(encoding="utf-8")
            bench.select(5, 0)
            second = Path(bench.SPLIT).read_text(encoding="utf-8")
    finally:
        os.chdir(old_cwd)
    sets = split["dev"] + split["test"] + split["held_back"]
    units = {u["lean_name"]: u for u in sets}
    check("every FeatureSuite function lands in exactly one of dev, test and held back",
          len(units) == len(sets) == split["suite"].get("FeatureSuite"),
          f"{len(split['dev'])}+{len(split['test'])}+{len(split['held_back'])} vs {split['suite']}")
    loop = units.get("FeatureSuite.search.linear_search_loop", {})
    ident = units.get("FeatureSuite.identity", {})
    check("the kinds are read off the unit graph: a loop is a loop, identity is plain",
          "loop" in loop.get("kinds", []) and not set(ident.get("kinds", ["?"])) - {"large"},
          f"{loop} {ident}")
    # FeatureSuite is one crate, so the pick stops at the per-crate cap
    check("on one real crate the dev set stops at the per-crate cap and is fixed by the seed",
          len(split["dev"]) == min(5, bench.PER_CRATE) and first == second,
          str([u["bench"] for u in split["dev"]]))


class Patch:
    """set attributes for the length of a `with` block."""

    def __init__(self, *triples):
        self.triples = triples
        self.saved = []

    def __enter__(self):
        for obj, name, value in self.triples:
            self.saved.append((obj, name, getattr(obj, name)))
            setattr(obj, name, value)
        return self

    def __exit__(self, *_):
        for obj, name, value in reversed(self.saved):
            setattr(obj, name, value)


def run_static_full_run():
    """the full runs: the set all, crates outside the split, crates in parallel, resume."""
    import contextlib
    import io
    import json
    import subprocess
    import tempfile
    import threading
    import callgraph
    import loader
    import lss_config
    import run
    from tools import bench

    print("[full runs]")
    graphs = {"/s/a": _FakeGraph("A", {"A.f": (10, [], False), "A.g": (30, ["A.f"], False), "A.o": (5, [], True)}),
              "/s/b": _FakeGraph("B", {"B.h": (12, [], False), "B.k": (14, [], False)}),
              "/s/c": _FakeGraph("C", {"C.p": (8, [], False), "C.q": (20, ["C.p"], False), "C.z": (3, [], True)}),
              "/s/d": _FakeGraph("D", {"D.a": (5, ["D.b", "D.c"], False), "D.b": (5, ["D.c"], False),
                                       "D.c": (5, [], False), "D.e": (5, [], False),
                                       "D.x": (5, ["D.y"], False), "D.y": (5, ["D.x"], False)})}
    benches = {p: [{"name": "rust_" + n.split(".")[1], "lean_name": n} for n in g.defs] for p, g in graphs.items()}
    cfg = lambda: {"suite": ["/s/a", "/s/b"], "dev_size": 2, "seed": 0}  # noqa: E731
    calls = []
    lock = threading.Lock()
    both = threading.Barrier(2, timeout=10)  # broken unless two crates run at the same time

    stop_at = [None]  # a function whose process stops (CrateEnvUnavailable: exit 3)

    def fake_run(argv, stdout=None, stderr=None, env=None):
        with lock:
            calls.append((argv, env))
        if env and "LSS_JOURNAL_REPLAY" in env:  # a process of a run with --workers journals a helper and a spec
            with open(env["LSS_JOURNAL"], "a", encoding="utf-8") as f:  # for each function, and a cut line
                for b in argv[argv.index("--bench") + 1:argv.index("--force-full")]:
                    f.write(json.dumps({"helper": f"h_{b}", "text": ""}) + "\n")
                    f.write(json.dumps({"unit": "D." + b[5:], "admit": f"s_{b}"}) + "\n")
                f.write('{"unit": "D.')
        if stop_at[0] in argv:
            return subprocess.CompletedProcess(argv, 3)
        if parallel:
            try:
                both.wait()
            except threading.BrokenBarrierError:  # the other crate never came: reported below
                pass
        return subprocess.CompletedProcess(argv, 0)

    def ran():  # crate -> its functions, in any order (a crate's run.py sorts them callees first)
        return {a[a.index("--rust-project") + 1]: sorted(a[a.index("--bench") + 1:a.index("--force-full")])
                for a, _ in calls}

    def refused(step):
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                step()
        except SystemExit as e:
            return str(e)
        return ""

    def events_file(n, tag, project, done, pins=None, rules=None):
        with open(f".lss/runs/run_{n}.events.jsonl", "w") as f:
            f.write(json.dumps({"kind": "run_start", "tag": tag, "project": project, "pins": pins}) + "\n")
            for u, ok in (rules or {}).items():  # a proved verdict, ruling out a wrong result or not
                f.write(json.dumps({"kind": "verdict", "unit": u, "status": "proved", "rules_out_wrong": bool(ok),
                                    "narrow": ok == "narrow"}) + "\n")
            for u, st in done.items():
                f.write(json.dumps({"kind": "unit_result", "unit": u, "status": st, "seconds": 1,
                                    "proved": 1, "generated": 1}) + "\n")

    old_cwd = os.getcwd()
    os.chdir(tempfile.mkdtemp())
    parallel = False
    try:
        with Patch((callgraph, "for_project", lambda p: graphs[p]), (loader, "load_rust_project", lambda p: benches[p]),
                   (loader, "load_manifest", lambda p: {}), (loader, "detect_crate", lambda p, m: graphs[p].crate),
                   (lss_config, "bench_cfg", cfg), (subprocess, "run", fake_run)):
            # a split with a function in each set: rust_f is held back with dev's rust_g
            u = lambda c, b: {"crate": c, "bench": b, "lean_name": f"{c}.{b[5:]}", "kinds": []}  # noqa: E731
            split = {"suite": {"A": 2, "B": 2}, "dev": [u("A", "rust_g")], "held_back": [u("A", "rust_f")],
                     "test": [u("B", "rust_h"), u("B", "rust_k")]}
            os.makedirs("bench")
            with open(bench.SPLIT, "w", encoding="utf-8") as f:
                json.dump(split, f)
            key = os.environ.pop("ANTHROPIC_API_KEY")
            try:
                why = refused(lambda: bench.run("all", "k0", {}, final=True, checker=_Builds()))
            finally:
                os.environ["ANTHROPIC_API_KEY"] = key
            check("a run without ANTHROPIC_API_KEY stops before it claims its tag or starts a process",
                  "ANTHROPIC_API_KEY" in why and not os.path.exists(os.path.join(".lss", "bench", "k0")) and not calls,
                  why)
            why = refused(lambda: bench.run("all", "a1", {}, checker=_Builds()))
            check("the set all holds the test set, so it runs only with --final", "--final" in why and not calls, why)

            parallel = True
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "a1", {}, final=True, checker=_Builds(), jobs=2)
            parallel = False
            with open(".lss/bench/a1/meta.json", encoding="utf-8") as f:
                meta = json.load(f)
            want = {f"{u['bench']}@{u['crate']}": n for n in ("dev", "held_back", "test") for u in split[n]}
            check("all is every function of the split, each with the set it comes from",
                  meta["sets"] == want and sorted(meta["units"]) == sorted(want)
                  and ran() == {"/s/a": ["rust_f", "rust_g"], "/s/b": ["rust_h", "rust_k"]}, f"{meta['sets']} {ran()}")
            envs = {e["LSS_CACHE_PATH"]: e["LSS_JOURNAL"] for _, e in calls}
            check("with --jobs 2 two crates run at the same time, each with its own proof cache and journal",
                  not both.broken and len(calls) == 2 and len(envs) == 2 and len(set(envs.values())) == 2
                  and os.path.join(".lss", "bench", "a1", "journal-B.jsonl") in envs.values(), str(envs))

            # the run's events: rust_f of A in one process
            os.makedirs(".lss/runs", exist_ok=True)
            now = run._pins()
            events_file(9, "a1", "/s/a", {"rust_f": "proved_total"}, now)
            calls.clear()
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                bench.run("all", "a1", {}, final=True, checker=_Builds(), resume=True)
            check("--resume runs only the functions with no result, the rest of every crate",
                  ran() == {"/s/a": ["rust_g"], "/s/b": ["rust_h", "rust_k"]}
                  and "1 functions finished, 3 to run" in out.getvalue(), f"{ran()} {out.getvalue()}")
            calls.clear()
            why = [refused(lambda: bench.run("all", "a1", {"proof": {"rust_hammer": True}}, final=True,
                                             checker=_Builds(), resume=True)),
                   refused(lambda: bench.run("all", "a1", {}, final=True, checker=_Builds()))]
            events_file(10, "a1", "/s/b", {}, {**now, "repo": "0000000"})
            why.append(refused(lambda: bench.run("all", "a1", {}, final=True, checker=_Builds(), resume=True)))
            check("a resume with other overrides, a rerun without --resume and a resume on changed code are refused",
                  not calls and "another set, crates, overrides or --workers" in why[0] and "--resume to finish it" in why[1]
                  and "changed since tag a1 began" in why[2], str(why))
            os.remove(".lss/runs/run_10.events.jsonl")

            events_file(10, "a1", "/s/a", {"rust_g": "proved_partial"}, now, rules={"rust_g": "narrow"})
            events_file(11, "a1", "/s/b", {"rust_h": "proved_total", "rust_k": "unknown"}, now,
                        rules={"rust_h": True})
            check("a tag's events files are read in run order (run_9 before run_10)",
                  [os.path.basename(p) for p, _ in bench._tag_events("a1")]
                  == ["run_9.events.jsonl", "run_10.events.jsonl", "run_11.events.jsonl"])
            calls.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "a1", {}, final=True, checker=_Builds(), resume=True)
            check("a resume of a finished run runs nothing", not calls, str(calls))
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                bench.report("a1")
            sets = [ln.split(":")[0].strip() for ln in out.getvalue().splitlines() if ln.startswith("  set ")]
            check("the report of all gives each set's yield apart, and the code the run used",
                  sets == ["set dev", "set held_back", "set test"]
                  and f"code: {now['repo']}\n" in out.getvalue(), out.getvalue())
            check("the report counts a function whose spec rules out a wrong result apart from one whose specs do "
                  "only on a narrow set of inputs (a loop's empty range) or only say the call succeeds",
                  "a proved spec that rules out a wrong result: 1 of 4; only on a narrow set of inputs: 1; "
                  "proved specs that only say the call succeeds: 0; not checked: 1" in out.getvalue(), out.getvalue())

            # crates outside the split: every function with a body, no --final needed
            calls.clear()
            why = refused(lambda: bench.run("all", "s0", {}, checker=_Builds(), suite=["/s/a"]))
            check("--suite refuses a crate of the split, whose test functions would run without --final",
                  "A is in the split" in why and not calls, why)
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "s1", {}, checker=_Builds(), suite=["/s/c"])
            with open(".lss/bench/s1/meta.json", encoding="utf-8") as f:
                meta = json.load(f)
            check("--suite runs every function of its crates that has a body, as the set suite",
                  meta["sets"] == {"rust_p@C": "suite", "rust_q@C": "suite"} and ran() == {"/s/c": ["rust_p", "rust_q"]}
                  and "loop" not in meta["kinds"]["rust_q@C"], f"{meta} {ran()}")

            # --workers: one crate depth by depth, each depth over several processes at once
            d_all = ["rust_a", "rust_b", "rust_c", "rust_e", "rust_x", "rust_y"]
            depths = bench._depths("/s/d", d_all)[0]
            check("a crate's functions by depth: every callee at a smaller depth, a recursive group at one depth",
                  depths == [["rust_c", "rust_e", "rust_x", "rust_y"], ["rust_b"], ["rust_a"]], str(depths))

            def waves():
                return [(sorted(a[a.index("--bench") + 1:a.index("--force-full")]), e) for a, e in calls]
            calls.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "w1", {}, checker=_Builds(), suite=["/s/d"], workers=2)
            w = waves()

            def replayed(e):
                with open(e["LSS_JOURNAL_REPLAY"], encoding="utf-8") as f:
                    rows = [json.loads(x) for x in f]
                return sorted(r["admit"] for r in rows if "admit" in r), len([r for r in rows if "helper" in r])
            check("--workers 2 runs a crate depth by depth, a depth's functions split over two processes at once; "
                  "each writes its own journal and names its specs from its own range",
                  sorted(n for n, _ in w[:2]) == [["rust_c", "rust_x"], ["rust_e", "rust_y"]]
                  and [n for n, _ in w[2:]] == [["rust_b"], ["rust_a"]]
                  and len({e["LSS_JOURNAL"] for _, e in w}) == 4 and len({e["LSS_ADMIT_BASE"] for _, e in w}) == 4,
                  str([(n, {k: v for k, v in e.items() if k.startswith("LSS_")}) for n, e in w]))
            check("a deeper process replays every earlier helper but only its functions' callees' specs, "
                  "and skips a journal line cut short",
                  replayed(w[2][1]) == (["s_rust_c"], 4) and replayed(w[3][1]) == (["s_rust_b", "s_rust_c"], 5)
                  and replayed(w[0][1]) == ([], 0), str([replayed(e) for _, e in w]))
            calls.clear()
            stop_at[0] = "rust_x"
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "w2", {}, checker=_Builds(), suite=["/s/d"], workers=2)
            stop_at[0] = None
            check("a process that stops ends its crate's run at that depth: no deeper function starts, "
                  "so --resume finishes it", len(calls) == 2 and not any("rust_b" in a for a, _ in calls), str(waves()))
            calls.clear()
            why = refused(lambda: bench.run("all", "w2", {}, checker=_Builds(), suite=["/s/d"], resume=True))
            with contextlib.redirect_stdout(io.StringIO()):
                bench.run("all", "w2", {}, checker=_Builds(), suite=["/s/d"], resume=True, workers=2)
            check("a resume keeps --workers, and numbers its depths after the journals already written, so none "
                  "is written twice",
                  "--workers" in why and len(calls) == 4 and all("-d001-" not in e["LSS_JOURNAL"] for _, e in calls),
                  f"{why} {waves()}")
    finally:
        os.chdir(old_cwd)

    tmp = tempfile.mkdtemp()
    open(os.path.join(tmp, "run_3.txt"), "w").close()
    open(os.path.join(tmp, "run_4.txt"), "w").close()  # made by another run after this one listed the folder
    with Patch((os, "listdir", lambda d: ["run_3.txt"])):
        n, fd = run._claim_run_id(tmp)
    os.close(fd)
    check("two runs started at once never share a run id: the file is claimed only if absent", n == 5, str(n))
    pins = run._pins()
    check("the pins name the repo commit and each Lean project's toolchain",
          len(pins["repo"].split(" ")[0]) == 40 and all("toolchain" in p for p in pins["projects"].values()), str(pins))

    import events
    import synth
    os.chdir(tempfile.mkdtemp())
    try:
        events.configure(1, {})
        proved = {"stmt": "f x ⦃ r => r = x ⦄", "proof": "unfold f; step*", "axioms": ["propext", "Quot.sound"],
                  "bounded": {"status": "pass", "rules_out_wrong": True, "negatives": [5, 6]}}
        synth._verdict(proved, status="proved", method="aeneas:a")
        synth._verdict({"stmt": "g x ⦃ r => r = x ⦄", "proof": "stale"}, status="unproved", method="")
        evs = [e for e in _read_events(events.log_path()) if e["kind"] == "verdict"]
    finally:
        os.chdir(old_cwd)
    check("a proved verdict records its proof, the axioms the kernel found, whether it rules out a wrong "
          "result and the negative tests it rejects; any other verdict none of them",
          evs[0].get("proof") == "unfold f; step*" and evs[0].get("axioms") == ["propext", "Quot.sound"]
          and evs[0].get("rules_out_wrong") is True and evs[0].get("negatives") == [5, 6]
          and "rules_out_wrong" not in evs[1] and "negatives" not in evs[1]
          and "proof" not in evs[1] and "axioms" not in evs[1], str(evs))


def run_static_llm_log():
    """an llm event keeps the prompt the model was shown and the reply it wrote."""
    import tempfile
    import events
    import synth

    print("[llm log]")

    class _Reply:  # as Claude Opus 5.5 answers: thinking first, then the text, under a dated name
        model = "claude-opus-5-5-20260922"
        stop_reason = "end_turn"
        content = [type("B", (), {"type": "thinking", "thinking": ""})(),
                   type("B", (), {"type": "text", "text": "theorem t : True := sorry"})()]
        usage = type("U", (), {"input_tokens": 1_000_000, "output_tokens": 1_000_000})()

    asked = []

    class _Messages:
        def create(self, **kw):
            asked.append(kw)
            return _Reply()

    llm = synth.LLMClient.__new__(synth.LLMClient)
    llm.c, llm._method_ctx = type("C", (), {"messages": _Messages()})(), "generate_specs"
    old = os.getcwd()
    os.chdir(tempfile.mkdtemp())
    try:
        events.configure(1, {})
        llm._ask("lean 4 function: f" + "x" * (synth.LOG_CHARS + 10))
        evs = [e for e in _read_events(events.log_path()) if e["kind"] == "llm"]
    finally:
        os.chdir(old)
    check("Claude Opus 5.5 is asked, with room to think; the reply is its text blocks, priced as Opus 5.5 "
          "($4 + $20 per million) whatever name served it",
          asked and asked[0]["model"] == "claude-opus-5-5" and asked[0]["max_tokens"] == 16000
          and evs and evs[0].get("response") == "theorem t : True := sorry" and abs(evs[0].get("usd", 0) - 24.0) < 1e-9
          and evs[0].get("served") == "claude-opus-5-5-20260922" and evs[0].get("stop_reason") == "end_turn",
          str({k: str(v)[:40] for k, v in (evs[0] if evs else {}).items()}))
    check("an llm event holds the prompt and the reply, each cut at LOG_CHARS",
          len(evs) == 1 and evs[0].get("prompt", "").startswith("lean 4 function: f")
          and len(evs[0]["prompt"]) == synth.LOG_CHARS and evs[0].get("response") == "theorem t : True := sorry",
          str({k: str(v)[:40] for k, v in (evs[0] if evs else {}).items()}))


if static:
    os.environ.setdefault("ANTHROPIC_API_KEY", "test-key")  # bench.run needs one; no LLM is called here
    run_static_llm_log()
    run_static_metrics()
    run_static_results()
    run_static_cancel()
    run_static_callees()
    run_static_bench()
    run_static_full_run()
else:
    import lean_server
    run_full_select()
    lean_server.shutdown_all()

print()
if fails:
    print(f"FAILED: {fails}")
    sys.exit(1)
print("all pass")
