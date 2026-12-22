"""speed and cost: where each rust proof attempt runs, the time budgets, the
prompt context and the cost report. --static needs no Lean;
the full run uses ~/lss_lean/aeneas and ~/rust_benchmarks (FeatureSuite)."""
import json
import os
import sys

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


def _verdict_line(name, ok, stage="ok", axioms=()):
    return "LSS_PROOF " + json.dumps({"name": name, "ok": ok, "stage": stage, "detail": "",
                                      "axioms": list(axioms)}) + "\n"


class FakeServer:
    """records each text sent with its env, timeout and prelude; answers with
    `reply(code)`, by default an empty, error-free result."""

    def __init__(self, reply=None):
        self.sent = []
        self.reply = reply or (lambda code: "")

    def check(self, code, timeout=None, env=None, prelude=""):
        import lean_server
        self.sent.append({"code": code, "env": env, "timeout": timeout, "prelude": prelude})
        return lean_server.CheckResult(stdout="", stderr=self.reply(code), rc=0, via="repl", new_env=99)

    def restarts(self):
        return 0

    def stats(self):
        return {"restarts": 0}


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


def _proof_cfg(**over):
    import lss_config
    base = lss_config.proof_cfg()
    return lambda: {**base, **over}


CRATE_CTX = "import Aeneas\nimport Crate.Code.Funs\nimport Crate.Code.Types\nopen Crate\n"


class _Graph:
    crate = "Crate"
    crate_text = "import Aeneas\n-- the crate\n"
    names: set = set()

    def is_constant(self, n):
        return False


def _routed_checker(fake):
    """a checker that keeps Crate's env (env 7), registered the way a real build does."""
    import lean
    import lean_server
    import callgraph
    checker = lean.LeanChecker(project_dir="/aeneas")
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _Graph())):
        checker._aeneas_build_env("/crate")
    state = {"ok": True, "env": 7, "admitted": [], "active": {}, "restarts": 0}
    setattr(checker, "_aeneas_env_for", lambda project_dir: state)
    return checker, state


def run_static_routing():
    print("=== static: every rust attempt runs in the crate env ===")
    import lean
    import lean_server
    import lss_config
    import callgraph

    # the crate env imports Hammer (and sets its premise selector) only with rust_hammer
    for on in (True, False):
        fake = FakeServer()
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _Graph()),
                   (lss_config, "proof_cfg", _proof_cfg(rust_hammer=on))):
            lean.LeanChecker()._aeneas_build_env("/crate")
        text = "\n".join(s["code"] for s in fake.sent)
        has = text.startswith("import Aeneas\nimport Hammer\n") and "set_library_suggestions" in text
        check(f"crate env with rust_hammer={on}: Hammer imported and its selector set" if on else
              "crate env with rust_hammer=False: no Hammer", has == on, text[:80])

    # a crate env build Lean names no error for (a time-out on a loaded machine) is tried once more,
    # and a second one stops the run (CrateEnvUnavailable) instead of failing the crate
    import io
    import contextlib

    class _Flaky(FakeServer):
        def __init__(self, fail, stderr=""):
            super().__init__()
            self.fail, self.err = fail, stderr

        def check(self, code, timeout=None, env=None, prelude=""):
            self.sent.append({"code": code, "env": env})
            if self.fail > 0 and env is None:
                self.fail -= 1
                return lean_server.CheckResult(stdout="", stderr=self.err, rc=1, via="repl", new_env=None,
                                               timed_out=not self.err)
            return lean_server.CheckResult(stdout="", stderr="", rc=0, via="repl", new_env=99)
    for fail, err, want_ok, want_builds, title in (
            (1, "", True, 2, "a crate env build that times out is tried once more, and then kept"),
            (2, "", None, 2, "a crate env build that times out twice raises CrateEnvUnavailable, saying why, "
                             "instead of recording a crate that does not build"),
            (1, ":3:1: error: unknown identifier 'x'\n", False, 1,
             "a crate env build Lean names an error for is not tried again")):
        flaky, out = _Flaky(fail, err), io.StringIO()
        with Patch((lean_server, "get_server", lambda *a, **k: flaky), (callgraph, "for_project", lambda p: _Graph())), \
                contextlib.redirect_stdout(out):
            try:
                st = lean.LeanChecker()._aeneas_build_env("/crate")
            except lean.CrateEnvUnavailable as e:
                st = {"ok": None, "error": str(e)}
        builds = sum(1 for x in flaky.sent if x["env"] is None)
        check(title, st["ok"] == want_ok and builds == want_builds
              and (want_ok or "timed out" in st["error"] or "unknown identifier" in st["error"])
              and "aeneas env build failed (rc 1, timed out" in out.getvalue(), f"{st} {builds} {out.getvalue()[:300]}")

    fake = FakeServer(lambda code: _verdict_line("t", True))
    checker, state = _routed_checker(fake)
    with Patch((lean_server, "get_server", lambda *a, **k: fake)):
        lean.run_in_project(CRATE_CTX + "#check 1")
        sent = fake.sent[-1]
        check("a text that imports a crate runs in the crate env, without its import lines",
              sent["env"] == 7 and "import" not in sent["code"] and "#check 1" in sent["code"], str(sent)[:200])

        v, _ = lean.check_proof(CRATE_CTX, "theorem t : 1 = 1 := rfl", "t", project_dir="/crate", timeout=11)
        sent = fake.sent[-1]
        check("a proof check on a rust unit runs in the crate env, with no prelude and its own timeout",
              v["ok"] and sent["env"] == 7 and sent["prelude"] == "" and sent["timeout"] == 11
              and "lss_check_proof" in sent["code"] and "import" not in sent["code"], str(sent)[:200])

        lean.check_proof("import Mathlib\n", "theorem t : 1 = 1 := rfl", "t", project_dir="/native")
        sent = fake.sent[-1]
        check("a text with no crate import keeps its own imports and the proof-check prelude",
              sent["env"] is None and sent["code"].startswith("import Mathlib") and sent["prelude"] == lean.proof_check_text(),
              str(sent)[:200])

        class _Own(_Graph):  # a crate with its own layout: imported as Own, its namespace own
            crate, root = "own", "Own"
        with Patch((callgraph, "for_project", lambda p: _Own())):
            checker._aeneas_build_env("/own")
        lean.run_in_project("import Aeneas\nimport Own.Code.Funs\n#check 1")
        check("a crate imported under a module root that is not its namespace (SymCrypt's) runs in its env",
              fake.sent[-1]["env"] == 7 and "import" not in fake.sent[-1]["code"], str(fake.sent[-1])[:200])

        lean.run_in_project("import Aeneas\nimport Other.Code.Funs\n#check 1")
        check("a crate no checker keeps is not routed", fake.sent[-1]["env"] is None, str(fake.sent[-1])[:200])

        state["ok"] = False
        lean.run_in_project(CRATE_CTX + "#check 1")
        check("a crate whose env is down is not routed", fake.sent[-1]["env"] is None, str(fake.sent[-1])[:200])
        state["ok"] = True

        # nothing is imported to check that a crate can load Mathlib or Hammer
        n = len(fake.sent)
        check("the crate dir needs no import precheck", checker._precheck_env("/crate") == (True, "") and
              len(fake.sent) == n, str(fake.sent[n:])[:200])
        with Patch((lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
            ok, _ = checker._precheck_env("/crate", requires_hammer=True)
        check("the crate dir has no hammer when rust_hammer is off", ok is False)

        # cached results of a rust text are keyed by the crate text, so old entries never match
        cache = {}

        class _Cache:
            def get(self, k):
                return cache.get(k)

            def put(self, k, v):
                cache[k] = v
        checker._cache = _Cache()
        checker.typecheck(CRATE_CTX + "def g := 1")
        check("a rust typecheck is cached under the crate text's hash",
              len(cache) == 1 and next(iter(cache)).startswith("crate:"), str(list(cache))[:120])
        checker._cache = None

        # layer 1 on a rust unit: no Mathlib precheck, the batch runs in the crate env
        n = len(fake.sent)
        checker.try_proof(CRATE_CTX, "∀ (x : Std.U32), x = x", func_name="f", project_dir="/crate")
        sent = fake.sent[n:]
        check("layer 1 on a rust unit runs in the crate env, one call per batch",
              len(sent) == 2 and all(x["env"] == 7 for x in sent)
              and sum(x["code"].count("lss_check_proof") for x in sent) >= 20, str(sent)[:200])
        import re
        check("a rust unit's attempts keep the budget its preamble sets (Aeneas's maxHeartbeats)",
              set(re.findall(r"heartbeats:(\d+)", "".join(x["code"] for x in sent))) == {"0"}, str(sent)[:200])

        # hammer on a rust unit: in the crate env, or skipped when rust_hammer is off
        fake.reply = lambda code: _verdict_line("_hammer_proof", True, "ok", ["propext"])
        n = len(fake.sent)
        with Patch((lss_config, "proof_cfg", _proof_cfg(rust_hammer=True))):
            pr = checker.try_hammer(CRATE_CTX, "∀ (a b : Nat), a + b = b + a")
        sent = fake.sent[n:]
        check("hammer on a rust unit runs in the crate env and proves through its verdict",
              pr.proved and len(sent) == 1 and sent[0]["env"] == 7 and "by hammer" in sent[0]["code"], str(sent)[:200])
        n = len(fake.sent)
        with Patch((lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
            pr = checker.try_hammer(CRATE_CTX, "∀ (a b : Nat), a + b = b + a")
        check("hammer on a rust unit is skipped when rust_hammer is off",
              not pr.proved and len(fake.sent) == n and "skipped" in pr.method, str(pr))
    lean._CRATE_ENVS.clear()


class _UnitGraph:
    crate = "C"
    names = {"C.f"}
    crate_text = ""

    def callees(self, unit):
        return set()

    def def_text(self, unit):
        return ""

    def is_opaque(self, unit):
        return False

    def callees_outside_scc(self, unit):
        return []

    def recursive(self, unit):
        return False

    def is_constant(self, unit):
        return False


def run_static_hammer_closer():
    print("=== static: hammer closes what step* leaves ===")
    import lean
    import lean_server
    import lss_config
    import callgraph

    def run(reply, **cfg):
        checker = lean.LeanChecker()
        state = {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}
        setattr(checker, "_aeneas_env_for", lambda project_dir: state)
        fake = FakeServer(reply)
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _UnitGraph()),
                   (lss_config, "proof_cfg", _proof_cfg(**cfg))):
            pr = checker.try_aeneas("stmt", "f", "/crate")
        return pr, fake.sent, state

    def h_wins(code):
        out = _verdict_line("_aeneas_a", False, "elab") + _verdict_line("_aeneas_b", False, "elab")
        if "name:_aeneas_h " in code:
            out = _verdict_line("_aeneas_h", True, "ok", ["propext"])
        if "name:lss_admitted_0 " in code:
            out = _verdict_line("lss_admitted_0", True)
        return out
    pr, sent, state = run(h_wins, rust_hammer=True, hammer_heartbeats=777)
    h = next((x for x in sent if "name:_aeneas_h " in x["code"]), None)
    check("when a and b fail, the closers plus hammer run as their own call",
          h is not None and lean.HAMMER in h["code"] and "grind | hammer" in h["code"] and h["env"] == 3, str(sent)[:300])
    check("the hammer closer gets hammer's heartbeats and time",
          h is not None and "heartbeats:777" in h["code"] and h["timeout"] == max(90, lss_config.server_cfg()["hammer_timeout"]),
          str(h)[:200])
    check("a proof the hammer closer finds is proved as aeneas:h and admitted with the same budget",
          pr.proved and pr.method == "aeneas:h" and len(state["admitted"]) == 1 and lean.HAMMER in state["admitted"][0][2]
          and any("name:lss_admitted_0 " in x["code"] and "heartbeats:777" in x["code"] for x in sent), str(pr)[:200])

    def a_wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_a", True)
    pr, sent, _ = run(a_wins, rust_hammer=True)
    check("when a or b closes the goal, hammer never runs",
          pr.method == "aeneas:a" and not any(lean.HAMMER in x["code"] for x in sent), str(sent)[:200])

    # the attempts' call timed out: the server restarted and the env was rebuilt (a new
    # env id) by the time the hammer and blame checks run
    checker = lean.LeanChecker()
    states = [{"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}]
    setattr(checker, "_aeneas_env_for", lambda project_dir: states[-1])

    def own_after_rebuild(stmt, func, project_dir, candidate_id=None):
        states.append({"ok": True, "env": 41, "admitted": [], "active": {}, "restarts": 1})
        return lean.ProofResult(proved=False, method="", error="")
    setattr(checker, "try_aeneas_own", own_after_rebuild)
    fake = FakeServer(lambda code: _verdict_line("_aeneas_a", False, "elab"))
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _UnitGraph()),
               (lss_config, "proof_cfg", _proof_cfg(rust_hammer=True))):
        checker.try_aeneas("stmt", "f", "/crate")
    h = next((x for x in fake.sent if "name:_aeneas_h " in x["code"]), None)
    check("after the own-spec attempt rebuilt the env, the hammer runs on the env as it is now",
          h is not None and h["env"] == 41, str(h)[:200])

    pr, sent, _ = run(lambda code: _verdict_line("_aeneas_a", False, "elab"), rust_hammer=False)
    check("with rust_hammer off there is no hammer closer",
          not pr.proved and not any(lean.HAMMER in x["code"] for x in sent), str(sent)[:200])


def run_static_attempts():
    print("=== static: the aeneas layer's attempts ===")
    import lean
    import lean_server
    import lss_config
    import callgraph

    class LoopGraph(_UnitGraph):
        names = {"C.f", "C.f.body"}

        def callees_outside_scc(self, unit):
            return ["C.f.body"] if unit == "C.f" else []

    def run(reply, graph):
        checker = lean.LeanChecker()
        state = {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}
        setattr(checker, "_aeneas_env_for", lambda project_dir: state)
        fake = FakeServer(reply)
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: graph),
                   (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
            pr = checker.try_aeneas("stmt", "f", "/crate")
        return pr, fake.sent

    def p_wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_a", False, "elab") + _verdict_line("_aeneas_p", True)
    pr, sent = run(p_wins, _UnitGraph())
    code = (sent[0]["code"] if sent else "").replace("\\n", "\n")  # the theorems are escaped in a string
    p_part = code.split("name:_aeneas_p", 1)[0].rsplit("theorem _aeneas_p", 1)[-1]
    check("after step* the prover closes goals in Aeneas's tutorial order",
          "step*\n  all_goals (try simp)\n  all_goals (try simp_lists [*])\n  all_goals first | (simp_all; done)" in p_part
          and "(agrind; done) | grind" in p_part, p_part[:400])
    check("a proof in that order is proved as aeneas:p and admitted with its own tactic",
          pr.proved and pr.method == "aeneas:p" and "simp_lists [*]" in pr.proof_text, str(pr)[:200])
    check("a unit with no loop body is never tried by opening loop", "_aeneas_e" not in code, code[:200])
    pr, sent = run(lambda code: _verdict_line("_aeneas_a", False, "elab"), LoopGraph())
    code = (sent[0]["code"] if sent else "").replace("\\n", "\n")
    e_part = code.split("name:_aeneas_e", 1)[0].rsplit("theorem _aeneas_e", 1)[-1]
    check("a loop unit is also tried by opening loop once, then its body",
          "unfold f\n  rw [Aeneas.Std.loop]\n  unfold f.body\n  step*" in e_part, e_part[:300])
    def e_wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_e", True)
    pr, sent = run(e_wins, LoopGraph())
    check("a loop's body is part of its loop, never a callee its proof is checked without",
          pr.proved and pr.modular is True and not pr.needs_callee_body and not any("lss_modular" in x["code"] for x in sent),
          f"{pr} {[x['code'][:60] for x in sent]}"[:400])
    goal = '{"head":"Aeneas.Std.WP.spec","text":"h : i < l.length\\n⊢ (x :: l)[i] = y"}'
    import events
    seen = []
    with Patch((events, "emit", lambda kind, **f: seen.append((kind, f)))):
        pr, _ = run(lambda code: f"warning: LSS_GOALS {goal}\n" + "error: grind failed\n"
                    + _verdict_line("_aeneas_a", False, "elab").replace('"detail": ""', '"detail": "grind failed: ⊢ False"'),
                    _UnitGraph())
    check("a run's events keep each open goal with its hypotheses, and each attempt's stage and detail",
          any(k == "open_goal" and f.get("text") == "h : i < l.length\n⊢ (x :: l)[i] = y" for k, f in seen)
          and any(k == "attempt" and f.get("label") == "a" and f.get("stage") == "elab"
                  and f.get("detail") == "grind failed: ⊢ False" for k, f in seen), str(seen)[:500])
    check("a failed proof reports the goal left, not the last closer's error",
          not pr.proved and pr.error.startswith("open goal: h : i < l.length\n⊢ (x :: l)[i] = y") and "grind" not in pr.error,
          pr.error)
    check("a failed proof carries the goals step* left, in their order, for a proof of each",
          pr.open_goals == [json.loads(goal)], str(pr.open_goals))
    long_goal = json.dumps({"head": "Aeneas.Std.WP.spec",
                            "text": "\n".join(f"h{i} : i < l.length + {i}" for i in range(200)) + "\n⊢ (x :: l)[i] = y"})
    pr, _ = run(lambda code: f"warning: LSS_GOALS {long_goal}\n" + _verdict_line("_aeneas_a", False, "elab"), _UnitGraph())
    check("a long goal's report keeps its target, after the hypotheses nearest it",
          pr.error.startswith("open goal: …") and pr.error.endswith("h199 : i < l.length + 199\n⊢ (x :: l)[i] = y")
          and len(pr.error) < 1300, pr.error[-200:])

    # the crate's constants, branches and values; callees with no spec opened; enum arguments split
    class CallerGraph(_UnitGraph):
        names = {"C.f", "C.g", "C.h", "C.rec", "C.done"}
        # as Aeneas writes them (FeatureSuite's Types.lean): a doc comment, the discriminant
        # attribute, each constructor with its type; and one with bare constructors
        crate_text = ("/-- [c::Mode]\n    Visibility: public -/\n@[discriminant isize]\ninductive C.Mode where\n"
                      "| A : C.Mode\n| B : C.Mode\n\n@[discriminant isize]\ninductive C.Tree where\n| leaf : C.Tree\n"
                      "| node : Std.U32 → C.Tree → C.Tree\n\ninductive C.Bare where\n  | x\n  | y\n\n"
                      "@[discriminant isize]\ninductive C.Wrap where\n| w : C.Mode → C.Wrap\n\n"
                      "structure C.Pair where\n  x : Nat\n")

        def callees(self, unit):
            return {"C.g", "C.rec", "C.done", "C.h"} if unit == "C.f" else set()

        def def_text(self, unit):
            return "" if unit == "C.h" else "def x := 1"

        def recursive(self, unit):
            return unit == "C.rec"

    import io
    import contextlib
    stmt = "∀ (m : C.Mode) (t : C.Tree) (p : C.Pair), C.f m t p ⦃ r => r = 64#usize ⦄"
    checker = lean.LeanChecker()
    state = {"ok": True, "env": 3, "admitted": [], "active": {"C.done": "lss_admitted_7"}, "restarts": 0}
    setattr(checker, "_aeneas_env_for", lambda project_dir: state)
    fake = FakeServer(lambda code: _verdict_line("_aeneas_a", False, "elab"))
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: CallerGraph()),
               (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))), contextlib.redirect_stdout(io.StringIO()):
        pr = checker.try_aeneas(stmt, "f", "/crate")
    code = (fake.sent[0]["code"] if fake.sent else "").replace("\\n", "\n")
    q_part = code.split("name:_aeneas_q", 1)[0].rsplit("theorem _aeneas_q", 1)[-1]
    u_part = code.split("name:_aeneas_u", 1)[0].rsplit("theorem _aeneas_u", 1)[-1].split(":= by", 1)[-1]
    check("branches split and equalities taken on values, then the closers; no unfolding of every global",
          "unfold f\n  step*\n  all_goals (try split)" in q_part and "global_simps" not in code
          and "| (scalar_tac +nonLin; done) | (agrind; done)" in q_part
          and "Aeneas.Std.UScalar.eq_equiv" in q_part and "(agrind; done) | grind" in q_part, q_part[:400])
    check("branches are split and stepped four times, enough for three `!=` in a row, each with its `if`",
          q_part.count("all_goals (try split)\n  all_goals (try step*)") == 4, q_part[:600])
    check("callees with no spec of their own are opened with the function, enum arguments split",
          "unfold f C.g\n  all_goals (try cases_type* C.Mode)\n  all_goals (try step*)" in u_part, u_part[:300])
    check("a recursive callee, one with a proved spec, one with no code and a type that is not an enum are left alone",
          "C.rec" not in u_part and "C.done" not in u_part and "C.h" not in u_part
          and "C.Tree" not in u_part and "C.Pair" not in u_part, u_part[:300])
    v_part = code.split("name:_aeneas_v", 1)[0].rsplit("theorem _aeneas_v", 1)[-1].split(":= by", 1)[-1]
    check("a callee with a spec is opened too, in an attempt after the one that keeps its spec",
          "unfold f C.done C.g\n  all_goals (try cases_type* C.Mode)\n" in v_part and "C.rec" not in v_part
          and "C.h" not in v_part and 0 <= code.find("theorem _aeneas_u") < code.find("theorem _aeneas_v"), v_part[:300])
    state_none = dict(state, active={})
    setattr(checker, "_aeneas_env_for", lambda project_dir: state_none)
    fake_none = FakeServer(lambda code: _verdict_line("_aeneas_a", False, "elab"))
    with Patch((lean_server, "get_server", lambda *a, **k: fake_none), (callgraph, "for_project", lambda p: CallerGraph()),
               (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))), contextlib.redirect_stdout(io.StringIO()):
        checker.try_aeneas(stmt, "f", "/crate")
    code_none = fake_none.sent[0]["code"] if fake_none.sent else ""
    check("with no callee spec, no second attempt opens the same callees",
          "name:_aeneas_u " in code_none and "_aeneas_v" not in code_none, code_none[:200])
    setattr(checker, "_aeneas_env_for", lambda project_dir: state)
    check("crate_enums: only inductive types whose constructors take nothing, as Aeneas writes them",
          lean.crate_enums(CallerGraph.crate_text) == {"C.Mode", "C.Bare"}, str(lean.crate_enums(CallerGraph.crate_text)))
    check("a function with no proved spec of its own is not tried from one",
          not any("name:_aeneas_o " in x["code"] for x in fake.sent) and not pr.proved, str(pr)[:200])

    # a point spec from the function's own proved spec: no unfold, its own lemma not hidden
    state["active"]["C.f"] = "lss_admitted_3"

    def o_wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_o", True) if "name:_aeneas_o " in code else _verdict_line("_aeneas_a", False, "elab")
    fake = FakeServer(o_wins)
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: CallerGraph()),
               (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))), contextlib.redirect_stdout(io.StringIO()):
        pr = checker.try_aeneas(stmt, "f", "/crate")
    o = next((x for x in fake.sent if "name:_aeneas_o " in x["code"]), {"code": ""})
    o_code = o["code"].replace("\\n", "\n")
    check("a spec of a function that has a proved spec is tried from it: no unfold, its lemma left on",
          pr.proved and pr.method == "aeneas:o" and "unfold" not in o_code.split("theorem _aeneas_o", 1)[-1]
          and "attribute [-step]" not in o_code, f"{pr} {o_code[:300]}")
    check("its reads are put in one form, goal and hypotheses alike, before AENEAS_CLOSE's goal-only simp",
          "simp only [Aeneas.Std.Array.getElem!_Nat_eq] at *)\n  all_goals (try simp)\n" in o_code, o_code[-500:])
    admit = next((x["code"] for x in fake.sent if "name:lss_admitted_0 " in x["code"]), "")
    check("a spec proved from the function's own spec is admitted with that spec left on",
          admit and "attribute [-step]" not in admit and state["admitted"][-1][1] == stmt, admit[:300])


def run_static_goal_proof():
    print("=== static: one goal's proof in place, and the proof from one per goal ===")
    import lean
    import lean_server
    import lss_config
    import callgraph

    def run(reply, call):
        checker = lean.LeanChecker()
        state = {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}
        setattr(checker, "_aeneas_env_for", lambda project_dir: state)
        fake = FakeServer(reply)
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _UnitGraph()),
                   (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
            out = call(checker)
        return out, [x["code"].replace("\\n", "\n") for x in fake.sent], state

    (closed, err), sent, _ = run(lambda code: "", lambda c: c.try_goal("stmt", "f", "/crate", 1, 3, "simp\nomega"))
    check("a goal's script is tried as its bullet after step*, the others sorry, in the goals' order",
          closed and not err and sent and "unfold f\n  step*\n  · sorry\n  · simp\n    omega\n  · sorry" in sent[0]
          and "lss_check_proof" not in sent[0], (sent or [""])[0][-300:])
    (closed, err), _, _ = run(lambda code: ":9:4: error: unsolved goals\n⊢ x < 3",
                              lambda c: c.try_goal("stmt", "f", "/crate", 0, 1, "simp"))
    check("a script Lean rejects is not closed, and Lean's error comes back", not closed and "unsolved goals" in err, err)

    def wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_goals", True)
    pr, sent, state = run(wins, lambda c: c.try_goals("stmt", "f", "/crate", ["omega", "rfl"]))
    whole = next((s for s in sent if "name:_aeneas_goals" in s), "")
    check("the proof from one script per goal is checked whole by the kernel and the axiom audit, and admitted",
          pr.proved and pr.method == "aeneas:goals" and "step*\n  · omega\n  · rfl" in whole
          and "sorry" not in whole and [a[0] for a in state["admitted"]] == ["lss_admitted_0"], f"{pr} {whole[-200:]}")
    pr, _, state = run(lambda code: _verdict_line("_aeneas_goals", False, "axioms"),
                       lambda c: c.try_goals("stmt", "f", "/crate", ["omega"]))
    check("a whole proof the check rejects is not proved and admits nothing", not pr.proved and not state["admitted"],
          str(pr))


def run_static_loop():
    print("=== static: a loop spec from a measure and an invariant ===")
    import lean
    import lean_server
    import lss_config
    import callgraph
    check("a loop's state type is the tuple of its own binders' types",
          lean.loop_state_type("def f (x : alloc.vec.Vec Std.U32) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := "
                               "do\n  loop (fun x => f.body x.1 x.2) (x, i)") == "(alloc.vec.Vec Std.U32) × (Std.Usize)")
    check("a state that is not the function's own binders has no type here",
          lean.loop_state_type("def f (x : Std.U32) : Result Std.U32 := loop (fun s => f.body s) (x + 1)") is None)
    check("a statement's binder names come in order, an anonymous instance keeping its place",
          lean.stmt_binder_names("∀ {T : Type} (x y : C.V T) [C.D T] (i : Std.Usize), x = y → f x i ⦃ r => True ⦄")
          == ["T", "x", "y", "_", "i"])
    check("a binder written without brackets is named, its type left out",
          lean.stmt_binder_names("∀ x y : Std.U32, ∀ (z : Std.U32), f x y z ⦃ r => True ⦄") == ["x", "y", "z"])

    class Loop(_UnitGraph):
        names = {"C.f", "C.f.body"}

        def def_text(self, n):
            return "def C.f (x : alloc.vec.Vec Std.U32) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := " \
                   "loop (fun x => f.body x.1 x.2) (x, i)"

    class NoLoop(Loop):
        names = {"C.f"}

    def run(graph, stmt, reply):
        checker = lean.LeanChecker()
        state = {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}
        setattr(checker, "_aeneas_env_for", lambda project_dir: state)
        fake = FakeServer(reply)
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: graph),
                   (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
            pr = checker.try_loop(stmt, "f", "/crate", "fun s => s.1.length - s.2.val", "s.1.length = x.length")
        return pr, [x["code"].replace("\\n", "\n") for x in fake.sent], state

    def wins(code):
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        return _verdict_line("_aeneas_loop", True)
    stmt = "∀ (x : alloc.vec.Vec Std.U32) (i : Std.Usize), f x i ⦃ r => r.length = x.length ⦄"
    pr, sent, state = run(Loop(), stmt, wins)
    code = sent[0] if sent else ""
    check("a loop spec is tried by Aeneas's loop.spec_decr_nat with the measure and invariant, typed at the state",
          "intro x i\n  intros\n  unfold f\n  apply Aeneas.Std.loop.spec_decr_nat "
          "(fun (s : (alloc.vec.Vec Std.U32) × (Std.Usize)) => s.1.length - s.2.val) "
          "(fun (s : (alloc.vec.Vec Std.U32) × (Std.Usize)) => s.1.length = x.length)" in code
          and "· intro s hs\n    try simp only\n    unfold f.body\n    step*\n    all_goals (try simp)" in code, code[:600])
    check("a loop spec it proves is proved as aeneas:loop and admitted",
          pr.proved and pr.method == "aeneas:loop" and len(state["admitted"]) == 1, str(pr)[:200])
    pr, sent, _ = run(Loop(), stmt.replace("⦄", "⦄div"), wins)
    check("a loop's ⦄div spec goes through WP.spec_dspec first",
          bool(sent) and "intros\n  apply Aeneas.Std.WP.spec_dspec\n  unfold f" in sent[0], (sent or [""])[0][:300])
    pr, sent, state = run(Loop(), stmt, lambda code: _verdict_line("_aeneas_loop", False, "elab"))
    check("a loop spec whose proof fails is not proved and nothing is admitted",
          not pr.proved and not state["admitted"], str(pr)[:200])
    checker = lean.LeanChecker()
    setattr(checker, "_aeneas_env_for", lambda project_dir: {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0})
    fake = FakeServer(lambda code: _verdict_line("_aeneas_loop", False, "elab"))
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: Loop()),
               (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))):
        checker.try_loop(stmt, "f", "/crate", "fun (x, i) => x.length - i.val", "x.length = 3")
    code = fake.sent[0]["code"].replace("\\n", "\n") if fake.sent else ""
    check("a measure or invariant in another shape is typed at the state by ascription",
          "((fun (x, i) => x.length - i.val) : (alloc.vec.Vec Std.U32) × (Std.Usize) → Nat)" in code
          and "(fun (s : (alloc.vec.Vec Std.U32) × (Std.Usize)) => x.length = 3)" in code, code[:500])
    pr, sent, _ = run(NoLoop(), stmt, wins)
    check("a unit with no loop body is never tried as a loop", not pr.proved and not sent, str(sent)[:200])


class Clock:
    def __init__(self):
        self.t = 0.0

    def __call__(self):
        return self.t


class _BudgetChecker:
    """layer 1 fails after 10 s (or its timeout), hammer uses its whole timeout and
    proves (when `hammer_proves`); every call's timeout is recorded."""

    def __init__(self, clock, hammer_proves=True):
        self.clock, self.hammer_proves = clock, hammer_proves
        self.l1, self.hammer = [], []

    def _precheck_env(self, project_dir, requires_hammer=False):
        return True, ""

    def typecheck(self, code, project_dir=None):
        return True, []

    def try_proof(self, lean_env, stmt, func_name=None, project_dir=None, timeout=None, **_):
        import lean
        self.l1.append(timeout)
        self.clock.t += min(10, timeout or 30)
        return lean.ProofResult(proved=False, method="", error="")

    def try_hammer(self, lean_env, stmt, func_name=None, project_dir=None, timeout=None):
        import lean
        import lss_config
        t = timeout or lss_config.server_cfg()["hammer_timeout"]
        self.hammer.append(t)
        self.clock.t += t
        return lean.ProofResult(proved=self.hammer_proves, method="l2:hammer (1.0s)" if self.hammer_proves else "", error="")


class _SketchLLM:
    def _ask(self, prompt):
        return "by\n" + "".join(f"  have h{i} : {i} = {i} := sorry\n" for i in range(4)) + "  simp_all"


def run_static_rec_loop():
    print("=== static: a recursive loop proved as a recursive theorem ===")
    import io
    import contextlib
    import lean
    import lean_server
    import lss_config
    import callgraph
    import synth

    stmt = ("∀ (iter : core.ops.range.Range Std.Usize) (r : Std.Array Std.U64 4#usize), ∀ (k : Std.Usize), "
            "iter.end.val = 4 → k.val ≤ 7 → C.f iter r k ⦃ r' => True ⦄")
    binders, rest, ok = lean.stmt_binders(stmt)
    check("a statement's leading binders over every ∀, with their types, and its body",
          ok and binders == [("iter", "core.ops.range.Range Std.Usize"), ("r", "Std.Array Std.U64 4#usize"),
                             ("k", "Std.Usize")] and rest.startswith("iter.end.val = 4 →"), f"{binders} {rest}")
    check("measures read off the binders: a Range's end minus start, a bounded scalar's bound minus it",
          lean.loop_measures(binders, rest) == ["iter.end.val - iter.start.val", "7 - k.val"],
          str(lean.loop_measures(binders, rest)))
    check("a binder that cannot be read leaves the statement unsplit", not lean.stmt_binders("∀ (x : Nat) y")[2])

    class Rec(_UnitGraph):
        names = {"C.f"}

        def def_text(self, n):
            return ("def C.f (iter : core.ops.range.Range Std.Usize) (r : Std.Array Std.U64 4#usize) (k : Std.Usize) :=\n"
                    "  do let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter\n"
                    "  C.f iter1 r k\npartial_fixpoint")

        def recursive(self, n):
            return True

    def run(reply, graph=None, **kw):
        checker = lean.LeanChecker()
        state = {"ok": True, "env": 3, "admitted": [], "active": {}, "restarts": 0}
        setattr(checker, "_aeneas_env_for", lambda project_dir: state)
        fake = FakeServer(reply)
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: graph or Rec()),
                   (lss_config, "proof_cfg", _proof_cfg(rust_hammer=False))), contextlib.redirect_stdout(io.StringIO()):
            pr = checker.try_rec_loop(stmt, "f", "/crate", **kw)
        return pr, [x["code"].replace("\\n", "\n") for x in fake.sent], state

    pr, sent, _ = run(lambda code: _verdict_line("_aeneas_r", False, "elab", ()).replace('"detail": ""',
                                                                                       '"detail": "failed to prove termination"'))
    first = sent[0] if sent else ""
    check("the binders go before the colon and a Range loop steps its next, then splits on start < end",
          "theorem _aeneas_r (iter : core.ops.range.Range Std.Usize) (r : Std.Array Std.U64 4#usize) (k : Std.Usize) : "
          "iter.end.val = 4 →" in first and "step as ⟨o, iter1, h_next, h_end1⟩" in first
          and "by_cases hlt : iter.start.val < iter.end.val" in first and "all_goals rw [h_o]" in first, first[:600])
    check("the closers read l[i] as l[i]! and keep the getD and getElem!_pos rewrites off",
          "simp_lists [*]" in first and "(agrind; done)" in first and "-List.getElem!_eq_getElem?_getD" in first
          and "-getElem!_pos" in first and "all_goals (try simp)" not in first, first[-600:])
    check("the loop closer bridges a read with its bound proof to `[i]!` by rw first, before its simp line",
          "rw [List.Inhabited_getElem_eq_getElem!] at *; all_goals (try scalar_tac)" in first
          and first.index("rw [List.Inhabited_getElem_eq_getElem!] at *")
          < first.index("all_goals (try simp only [List.Inhabited_getElem_eq_getElem!"), first[-700:])
    check("every loop proof is checked in a section that turns on the cast-in-range step lemma",
          all(c.startswith("section\nattribute [local step] Aeneas.Std.UScalar.cast_inBounds_spec\n")
              and c.rstrip().endswith("\nend") for c in sent), first[:200])
    ends = [c.rsplit(":= by", 1)[-1].split("\ntermination_by", 1)[-1] if "termination_by" in c else "" for c in sent]
    check("each measure is tried with scalar_decr_tac, then agrind, then Lean finds one; both shapes",
          len(sent) == 2 * (2 * 2 + 1) and ends[0].startswith(" iter.end.val - iter.start.val\ndecreasing_by all_goals scalar_decr_tac")
          and ends[1].startswith(" iter.end.val - iter.start.val\ndecreasing_by all_goals (decreasing_by_preprocess; agrind)")
          and ends[2].startswith(" 7 - k.val") and ends[4] == "", str(ends)[:500])
    pr, sent, _ = run(lambda code: _verdict_line("_aeneas_r", False, "elab"))
    check("when the body fails, the other measures are not tried", len(sent) == 2, str(len(sent)))

    def wins(code):
        return _verdict_line("lss_admitted_0", True) if "name:lss_admitted_0 " in code else _verdict_line("_aeneas_r", True)
    pr, sent, state = run(wins)
    admit = next((c for c in sent if "name:lss_admitted_0 " in c), "")
    check("a proof found is admitted as the same recursive theorem, binders before the colon, with its measure",
          pr.proved and pr.method == "aeneas:r" and "theorem lss_admitted_0 (iter : core.ops.range.Range Std.Usize)" in admit
          and "termination_by iter.end.val - iter.start.val" in admit and "lss_register_step lss_admitted_0" in admit
          and state["admitted"] and state["admitted"][0][1] == stmt, admit[:300])
    check("a proof that is not the loop route's is checked as it is, no section, no cast lemma",
          lean._loop_scope("lss_spec_form\n  step*", "X") == "X")
    check("its admission (and so its replay) checks it in the same section; the step lemma is registered "
          "after the section ends, so the cast lemma stays local",
          admit.startswith("section\nattribute [local step] Aeneas.Std.UScalar.cast_inBounds_spec\n")
          and admit.index("\nend\n") < admit.index("lss_register_step lss_admitted_0"), admit[:300])

    def wins_bare(code):  # Lean finds the termination itself: no termination_by
        if "name:lss_admitted_0 " in code:
            return _verdict_line("lss_admitted_0", True)
        if "termination_by" not in code:
            return _verdict_line("_aeneas_r", True)
        return _verdict_line("_aeneas_r", False, "elab").replace('"detail": ""', '"detail": "failed to prove termination"')
    pr, sent, state = run(wins_bare)
    admit = next((c for c in sent if "name:lss_admitted_0 " in c), "")
    proof = next((x for x in sent if "name:_aeneas_r " in x and "termination_by" not in x), "")
    check("a proof with no termination_by is admitted in the form it was proved in, binders before the colon",
          pr.proved and "theorem lss_admitted_0 (iter : core.ops.range.Range Std.Usize)" in admit
          and "termination_by" not in admit and state["admitted"], admit[:300])
    check("a loop's recursive theorem gets loop_heartbeats (1000000), its admission the same; other proofs keep "
          "aeneas_heartbeats", "heartbeats:1000000" in proof and "heartbeats:1000000" in admit
          and lean._aeneas_budget("lss_spec_form\n  step*")[0] == lss_config.proof_cfg()["aeneas_heartbeats"],
          proof[-200:])
    check("a recursive theorem's admission gets the time its proof had",
          lean._aeneas_budget(state["admitted"][0][2] if state["admitted"] else "")[1] == 120 and "intros" in proof)

    class NotRec(Rec):
        def def_text(self, n):
            return "def C.f (x : Std.U32) := ok x"
    pr, sent, _ = run(wins, NotRec())
    check("a function that is not a recursive partial_fixpoint one is not tried this way", not pr.proved and not sent)

    # synth: the measures read off the binders first; one LLM request only when they fail
    class _Checker:
        def __init__(self, prove_with):
            self.calls, self.prove_with = [], prove_with

        def try_rec_loop(self, stmt, func, project_dir, measures=(), guess=True, candidate_id=None):
            self.calls.append((tuple(measures), guess))
            proved = self.prove_with in ("guess" if guess else "", *measures)
            why = "error: unsolved goals" if self.prove_with == "body fails" else "failed to prove termination"
            return lean.ProofResult(proved=proved, method="aeneas:r", error="" if proved else
                                    (lean.REC_MEASURE_FAILED if self.prove_with != "body fails" else "") + why)

    class _LLM:
        def __init__(self):
            self.asked = 0

        def _ask(self, prompt):
            self.asked += 1
            return '{"measure": "n.val"}'
    spec = {"name": "s", "stmt": stmt}
    for prove_with, want_calls, want_asked, title in (
            ("guess", [((), True)], 0, "a measure read off the binders needs no LLM request"),
            ("n.val", [((), True), (("n.val",), False)], 1,
             "when those fail their termination proof, one LLM request for a measure, tried alone"),
            ("body fails", [((), True)], 0, "when the body fails, no LLM request: no measure would help")):
        chk, llm = _Checker(prove_with), _LLM()
        with Patch((callgraph, "for_project", lambda p: Rec())):
            pr = synth._loop_proof(spec, "f", "/crate", llm, chk)
        check(title, (pr is None) == (prove_with == "body fails") and (pr is None or pr.proved)
              and chk.calls == want_calls and llm.asked == want_asked, f"{chk.calls} {llm.asked}")
    pr, _, _ = run(lambda code: _verdict_line("_aeneas_r", False, "elab").replace('"detail": ""',
                                                                                 '"detail": "failed to prove termination"'))
    pr_body, _, _ = run(lambda code: _verdict_line("_aeneas_r", False, "elab"))
    check("the loop route says when only the termination proof failed",
          pr.error.startswith(lean.REC_MEASURE_FAILED) and not pr_body.error.startswith(lean.REC_MEASURE_FAILED),
          f"{pr.error[:80]} | {pr_body.error[:80]}")

def run_static_budgets():
    print("=== static: one time budget per split ===")
    import time
    import lean
    import lss_config
    import synth

    def split(seconds):
        clock = Clock()
        checker = _BudgetChecker(clock)
        sub = []

        def fake_check(context, theorems, name, project_dir=None, timeout=None, heartbeats=0):
            sub.append((name, timeout, clock.t))
            clock.t += 1
            return {"ok": name == "_decomp_final", "stage": "ok", "axioms": []}, ""
        with Patch((time, "monotonic", clock), (synth, "check_proof", fake_check),
                   (lss_config, "proof_cfg", _proof_cfg(split_seconds=seconds))):
            r = synth.decompose_and_prove("ctx", "stmt", checker, _SketchLLM(), project_dir="/p")
        return r, checker, sub

    r, checker, sub = split(100)
    final_t = next((t for n, _, t in sub if n == "_decomp_final"), None)
    check("every sub-lemma is tried, layer 1 then hammer", len(checker.l1) == 4 and len(checker.hammer) == 4,
          f"{checker.l1} {checker.hammer}")
    check("the sub-lemmas together stay within the candidate's budget",
          final_t is not None and final_t - 1 <= 100, f"sub-lemmas ended at {final_t}")
    check("each sub-lemma's hammer gets only its share of what is left",
          all(t <= 25 + 1e-9 for t in checker.hammer), str(checker.hammer))
    check("layer 1 keeps its normal cap inside a share", all(lean.MIN_TRY <= t <= 30 for t in checker.l1), str(checker.l1))
    check("the split still proves when every sub-lemma closes", r.proved and r.method == "l3:decompose", str(r))

    r, checker, _ = split(0)
    check("with no time left a sub-lemma still gets layer 1, and no hammer",
          checker.l1 == [lean.MIN_TRY] and checker.hammer == [] and not r.proved, f"{checker.l1} {checker.hammer}")


CRATE_TEXT = """import Aeneas
namespace C

structure m.Inner where
  v : Std.U32

structure m.Pair where
  first : m.Inner
  second : Std.U32

inductive m.Other where
  | A
  | B

def m.leaf (x : Std.U32) : Result Std.U32 := ok x

def m.callee (p : m.Pair) : Result Std.U32 := m.leaf p.second

def m.even (n : Std.U32) : Result Bool := m.odd n

def m.odd (n : Std.U32) : Result Bool := m.even n

def m.top (p : m.Pair) : Result Std.U32 := do
  let a ← m.callee p
  m.even a

def m.unrelated (o : m.Other) : Result Bool := ok true

end C
"""


class _CtxGraph:
    crate = "C"
    crate_text = CRATE_TEXT
    names = {"C.m.leaf", "C.m.callee", "C.m.even", "C.m.odd", "C.m.top", "C.m.unrelated"}
    _sccs = [frozenset({"C.m.even", "C.m.odd"}), frozenset({"C.m.top"}), frozenset({"C.m.callee"}),
             frozenset({"C.m.leaf"}), frozenset({"C.m.unrelated"})]
    _callees = {"C.m.top": ["C.m.callee", "C.m.even"], "C.m.even": ["C.m.odd"], "C.m.odd": ["C.m.even"],
                "C.m.callee": ["C.m.leaf"]}

    @property
    def sccs(self):
        return self._sccs

    def scc_of(self, name):
        return next((i for i, c in enumerate(self._sccs) if name in c), None)

    def callees_outside_scc(self, name):
        i = self.scc_of(name)
        return sorted(c for c in self._callees.get(name, []) if self.scc_of(c) != i)

    def def_text(self, name):
        short = name[len("C."):]
        start = CRATE_TEXT.find(f"def {short} ")
        end = CRATE_TEXT.find("\n\n", start)
        return CRATE_TEXT[start:end] if start >= 0 else None


def run_static_context():
    print("=== static: prompts get the unit, its types and its callees' specs ===")
    import lean
    import callgraph
    import synth

    checker = lean.LeanChecker()
    with Patch((callgraph, "for_project", lambda p: _CtxGraph())):
        text = checker.unit_context("/crate", "m.top")
        check("the context holds the unit's own definition", "def m.top (p : m.Pair)" in text, text)
        check("a callee with no proved spec appears as its definition", "def m.callee (p : m.Pair)" in text, text)
        check("a callee in a recursion group comes alone, without the rest of its group",
              "def m.even " in text and "def m.odd " not in text, text)
        check("the types the definitions name come along, and the types those name",
              "structure m.Pair where" in text and "structure m.Inner where" in text, text)
        check("nothing the unit does not reach is included",
              "m.unrelated" not in text and "inductive m.Other" not in text and "def m.leaf" not in text, text)
        check("the context is a fraction of the whole crate", len(text) < len(CRATE_TEXT), f"{len(text)} vs {len(CRATE_TEXT)}")
        aliases = ("@[reducible]\ndef sha3.keccak4x.Lane4 := Array Std.U64 4#usize\n\n"
                   "@[reducible]\ndef sha3.OneShot (N : Std.Usize) (B :\n  Std.U32) :=\nUnit\n\n"
                   "@[reducible]\ndef sha3.Lane4.Insts.CoreCloneClone : core.clone.Clone sha3.keccak4x.Lane4 := {}\n\n"
                   "def sha3.R : Std.U32 := 24#u32\n")
        named = lean._types_named(aliases, "def f (x : sha3.keccak4x.Lane4) (y : sha3.OneShot 1#usize 2#u32) : "
                                           "Result Std.U32 := sha3.R sha3.Lane4.Insts.CoreCloneClone")
        check("a type alias Aeneas writes as a reducible def comes along, with or without binders; "
              "a trait instance or a constant does not",
              named == ["@[reducible]\ndef sha3.keccak4x.Lane4 := Array Std.U64 4#usize",
                        "@[reducible]\ndef sha3.OneShot (N : Std.Usize) (B :\n  Std.U32) :=\nUnit"], str(named))
        checker._aeneas_env["/crate"] = {"admitted": [("lss_admitted_0", "∀ p, m.callee p ⦃ r => r = p.second ⦄", "step*",
                                                       "C.m.callee")]}
        text = checker.unit_context("/crate", "m.top")
        check("a callee with a proved spec appears as that spec instead of its body",
              "proved specs of C.m.callee" in text and "m.callee p ⦃ r => r = p.second ⦄" in text
              and "def m.callee" not in text, text)
        text = checker.unit_context("/crate", "m.even")
        check("a recursive unit gets the rest of its recursion group", "def m.odd " in text and "def m.even " in text, text)

    # the library types a unit's code names, as Lean prints them; a loop written as a recursive function said so
    import lean_server

    class _LoopCtx(_CtxGraph):
        def def_text(self, n):
            if n == "C.m.loop":
                return ("def m.loop (iter : core.ops.range.Range Std.Usize) (c : core.marker.CopyU8) : Result Unit := do\n"
                        "  m.loop iter c\npartial_fixpoint")
            return super().def_text(n)

        def recursive(self, n):
            return n == "C.m.loop" or super().recursive(n)

    class _Prints:
        asked = []

        def check(self, code, timeout=None, env=None, prelude=""):
            self.asked.append(code)
            text = ("structure Aeneas.Std.core.ops.range.Range (Idx : Type u) : Type u\nfields:\n  start : Idx\n  «end» : Idx"
                    if "Range" in code else "@[reducible] def Aeneas.Std.core.marker.CopyU8 : core.marker.Copy U8 := ...")
            return lean_server.CheckResult(stdout="", stderr="", rc=0, via="repl", new_env=3,
                                           messages=[{"severity": "info", "text": text}])
    prints = _Prints()
    checker = lean.LeanChecker()
    checker._aeneas_env["/crate"] = {"ok": True, "env": 3, "admitted": [], "helpers": {}}
    with Patch((callgraph, "for_project", lambda p: _LoopCtx()), (lean_server, "get_server", lambda *a, **k: prints)):
        text = checker.unit_context("/crate", "m.loop")
        checker.unit_context("/crate", "m.loop")
    check("a library type the code names comes along as Lean prints it, a library instance does not",
          "-- library type core.ops.range.Range:\nstructure Aeneas.Std.core.ops.range.Range" in text and "«end» : Idx" in text
          and "library type core.marker.CopyU8" not in text, text[:600])
    check("each library type is asked of Lean once per crate", len(prints.asked) == 2, str(prints.asked))
    check("a loop Aeneas wrote as a recursive function is said to want its invariant as its spec",
          "is a loop (or recursion) Aeneas wrote as a recursive function" in text
          and "`iter.start.val ≤ N`" in text, text[-500:])

    llm = object.__new__(synth.LLMClient)
    sent = []
    setattr(llm, "_ask", lambda prompt: sent.append(prompt) or "```lean\ntheorem t : ∀ x, f x ⦃ r => r = x ⦄ := sorry\n```")
    setattr(llm, "_retrieve_mathlib_examples", lambda *a: [])
    setattr(llm, "_retrieve_similar_proved_specs", lambda *a: [])
    llm.generate_specs("import Aeneas\nimport C.Code.Funs\n", [], func_name="f", func_source="def f (x : Std.U32) : Result Std.U32 := ok x")
    check("the spec prompt shows the unit's context, not just the import lines",
          bool(sent) and "def f (x : Std.U32)" in sent[0], (sent or [""])[0][:200])
    check("the prompt says, as Aeneas defines it, that ⦃ ⦄ claims the call succeeds and asks for its precondition",
          bool(sent) and "succeeds (it neither fails nor runs forever)" in sent[0]
          and "state as\nhypotheses what the inputs need for it to succeed" in sent[0]
          and "if `f args` succeeds" not in sent[0], (sent or [""])[0][-1500:])
    sent.clear()
    llm.generate_specs("import Aeneas\nimport C.Code.Funs\n", [], func_name="f",
                       func_source="def f (x : Std.U32) : Result Std.U32 := ok x", focus="THIS ROUND: simple ones")
    check("a round's focus is added to the spec prompt, which keeps its rules",
          bool(sent) and "THIS ROUND: simple ones" in sent[0] and "SPEC FORM" in sent[0], (sent or [""])[0][-300:])
    llm.generate_specs("import Aeneas\nimport C.Code.Funs\n", [], func_name="f", func_source="def f (x : Std.U32) : Result Std.U32 := ok x")
    check("the Rust prompt asks for a theorem about every input, and says which constants are numbers and Range's fields",
          bool(sent) and "at least one theorem that gives the result for every input" in sent[0]
          and "defined as a Result (def SIZE" in sent[0] and "iter.end, not iter.end_" in sent[0], (sent or [""])[0][-2000:])
    check("the Rust prompt shows a helper definition and says it calls no crate function",
          bool(sent) and "def toList {T : Type}" in sent[0] and "never a crate\n  function" in sent[0]
          and "(toList l)[i.val]?" in sent[0], (sent or [""])[0][-1500:])
    sent.clear()
    llm.generate_specs("import Aeneas\nimport C.Code.Funs\n", [], func_name="f",
                       func_source="def f (x : Std.U32) : Result Std.U32 := ok x", rust=True)
    llm.generate_specs("import Aeneas\nimport C.Code.Funs\n", [], func_name="f",
                       func_source="def f (x : Std.U32) : Result Std.U32 := ok x", rust=True, may_diverge=True)
    plain, loops = (sent + ["", ""])[:2]
    check("a Rust unit's prompt asks first for what the function computes, in Aeneas's array, slice and scalar "
          "vocabulary, without the pure-Lean categories or Mathlib's Array.size",
          "1. what the function computes on every input it accepts" in plain and "`a[i]!` its element i" in plain
          and "`s.len` (a Usize)" in plain and "Lean has no `x.0`" in plain
          and "CATEGORY 1" not in plain and "Array.size" not in plain, plain[-2500:])
    check("⦃ ⦄div is offered only to a unit that loops or recurses",
          "⦄div" not in plain and "so you may instead write\n  f args ⦃ r => P r ⦄div" in loops, loops[-2500:])
    import synth
    check("a proof error naming an unknown identifier the statement uses marks the statement malformed, "
          "in this Lean's wording and the older one, and only the whole name counts (not the `a` in `r.val`)",
          synth._classify_proof_error("error: Unknown identifier `lss_hp_x`", "∀ l, f l ⦃ r => lss_hp_x l ⦄")
          == "spec_malformed" == synth._classify_proof_error("error: unknown identifier 'lss_hp_x'", "lss_hp_x")
          and synth._classify_proof_error("error: Unknown identifier `h2`", "∀ l, f l ⦃ _ => True ⦄") != "spec_malformed"
          and synth._classify_proof_error("error: Unknown identifier `a`", "∀ x, f x ⦃ r => r.val = x.val ⦄")
          != "spec_malformed")
    check("the Rust prompt says the theorem is read inside the crate's namespace, Lean's list being _root_.List",
          bool(sent) and "read inside the crate's namespace" in sent[0] and "write Lean's own list as _root_.List" in sent[0],
          (sent or [""])[0][-1500:])


def run_static_report():
    print("=== static: the cost report ===")
    import contextlib
    import io
    import tempfile
    import events
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
    import cost_report

    # an enclosing layer wins: a sub-lemma's attempts count toward the split
    fh = io.StringIO()
    saved, saved_stats = dict(events._state), dict(events._stats)
    events._state.clear()
    events._state.update({"run_id": "t", "config_hash": "h", "fh": fh})
    events._stats.update({"lean_calls": 0, "lean_s": 0.0})

    @events.layer("tactics")
    def inner():
        events.emit("lean", elapsed=1.0)

    @events.layer("decompose")
    def outer():
        inner()
    outer()
    inner()
    rows = [json.loads(x) for x in fh.getvalue().splitlines()]
    events._state.clear()
    events._state.update(saved)
    events._stats.clear()
    events._stats.update(saved_stats)
    check("Lean time inside a layer counts toward the outermost one",
          [r.get("layer") for r in rows] == ["decompose", "tactics"], str(rows))

    rows = ([{"kind": "llm", "func": "f1", "input_tokens": n, "output_tokens": 10, "usd": 0.01} for n in (1000, 3000)] +
            [{"kind": "prompt_context", "func": "f1", "chars": 900, "chars_whole": 40000}] +
            [{"kind": "lean", "layer": lay, "elapsed": sec, "func": "f1"} for lay, sec in
             [("aeneas", 3.0), ("decompose", 10.0), ("typecheck", 5.0), ("tactics", 1.0), ("hammer", 2.0),
              ("bounded", 1.5), ("gate", 0.5)]] +
            [{"kind": "verdict", "func": "f1", "status": "proved", "method": m, "source": src} for m, src in
             [("aeneas:h", "rust-aeneas"), ("l2:hammer (12.0s)", "rust-aeneas"), ("l2:hammer (3.0s)", "lean-native"),
              ("l3:decompose", "rust-aeneas"), ("aeneas:a", "rust-aeneas")]])
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False, encoding="utf-8") as f:
        f.write("\n".join(json.dumps(r) for r in rows) + "\n")
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        cost_report.report(f.name)
    os.unlink(f.name)
    text = out.getvalue()
    lines = {ln.split()[0]: ln for ln in text.splitlines() if ln.startswith("  ") and ln.split()}
    check("every layer gets its Lean seconds, the split and the bounded check included",
          all(k in lines for k in ("aeneas", "decompose", "typecheck", "tactics", "hammer", "bounded", "gate"))
          and "s=10.0" in lines.get("decompose", ""), text)
    check("proofs are credited to the aeneas layer and the split",
          "proofs=2" in lines.get("aeneas", "") and "proofs=1" in lines.get("decompose", ""), text)
    check("hammer closes are counted per track, on the whole goal and after step*",
          "whole goal=1 after step*=1" in lines.get("rust-aeneas", "") and
          "whole goal=1 after step*=0" in lines.get("lean-native", ""), text)
    check("each function shows its prompt tokens and its context size against the whole crate",
          "in_tokens=4000 (2000/call)" in lines.get("f1", "") and "context=900 chars (whole crate 40000)" in lines.get("f1", ""),
          text)


def _feature_suite():
    rust_dir = os.path.expanduser("~/rust_benchmarks")
    if not os.path.isdir(os.path.join(rust_dir, "FeatureSuite", "Code")):
        check("~/rust_benchmarks/FeatureSuite/Code exists", False, "not a directory")
        return None, None
    import loader
    benches = {b["func_name"]: b for b in loader.load_rust_project(rust_dir)}
    return rust_dir, benches


def run_full_routing(rust_dir, benches, checker):
    print("=== full: routing on FeatureSuite ===")
    import lean_server
    import lss_config

    bm = benches["identity"]
    ctx = bm["lean_code"] + bm["lean_preamble"]
    state = checker._aeneas_env_for(rust_dir)
    check("crate env built", state["ok"], state.get("error", "")[:300])
    if not state["ok"]:
        return
    ok, errs = checker.typecheck(ctx + "\ndef identity_copy (value : Std.U32) : Result Std.U32 := ok value",
                                 project_dir=rust_dir)
    check("a definition next to a crate function typechecks in the crate env", ok, str(errs)[:300])
    ok, _ = checker.typecheck(ctx + "\ndef identity_bad (value : Std.U32) : Result Std.U32 := ok true",
                              project_dir=rust_dir)
    check("an ill-typed one is still rejected", not ok)
    pr = checker.try_proof(ctx, "∀ (value : Std.U32), identity value = ok value", func_name="identity",
                           project_dir=rust_dir)
    check("layer 1 proves a statement about a crate function, in the crate env", pr.proved, pr.error[:300])
    pr = checker.try_hammer(ctx, "∀ (a b : Nat), a + b = b + a", project_dir=rust_dir)
    check("hammer is off on rust units by default and runs nothing", not pr.proved and "skipped" in pr.method, str(pr))
    started = [os.path.abspath(p) for p in lean_server.all_stats()]
    check("no Lean server was started in the rust project itself",
          os.path.abspath(rust_dir) not in started and os.path.abspath(lss_config.project_dir("aeneas")) in started,
          str(started))


SWAP_HOARE = "forall (p : records.Pair), records.swap p ⦃ r => r.first = p.second ∧ r.second = p.first ⦄"


def run_full_hammer_closer(rust_dir, checker):
    print("=== full: the hammer closer on FeatureSuite ===")
    state = checker._aeneas_env_for(rust_dir)
    before = len(state["admitted"])
    pr = checker.try_aeneas("∀ (value : Std.U32), identity value ⦃ r => r.val = value.val + 1 ⦄", "identity", rust_dir)
    check("a false spec goes through a and b (and the hammer closer when it is on) and is not proved",
          not pr.proved, str(pr)[:300])
    check("nothing is admitted for it", len(checker._aeneas_env_for(rust_dir)["admitted"]) == before)
    pr = checker.try_aeneas(SWAP_HOARE, "records.swap", rust_dir)
    check("the crate env still proves afterwards", pr.proved and pr.method == "aeneas:a", str(pr)[:300])


def run_full_context(rust_dir, benches, checker):
    print("=== full: the prompt context on FeatureSuite ===")
    bm = benches["records.order_pair"]
    text = checker.unit_context(rust_dir, bm["lean_name"])
    whole = len(bm["func_source"])
    check("order_pair's context holds its definition and the Pair type",
          "def records.order_pair" in text and "structure records.Pair" in text, text[:400])
    check("swap, proved earlier in this run, appears as its spec and not its body",
          "records.swap p ⦃" in text and "def records.swap" not in text, text[:600])
    check("the context leaves out functions order_pair never calls", "count_occurrences" not in text, text[:400])
    check("the context is under a fifth of Types.lean + Funs.lean", len(text) * 5 < whole, f"{len(text)} vs {whole}")


def run_full_journal(rust_dir):
    """a resumed run, on FeatureSuite: a spec proved in one process is in the crate env
    a later process builds, checked by the kernel again."""
    print("=== full: the crate env's journal on FeatureSuite ===")
    import contextlib
    import io
    import tempfile
    import lean
    import lean_server
    import lss_config

    journal = os.path.join(tempfile.mkdtemp(), "journal-FeatureSuite.jsonl")
    aeneas = lss_config.project_dir("aeneas")
    with Patch((os, "environ", {**os.environ, "LSS_JOURNAL": journal})):
        first = lean.LeanChecker(project_dir=aeneas)
        pr = first.try_aeneas(SWAP_HOARE, "records.swap", rust_dir)
        with open(journal, encoding="utf-8") as f:
            written = [json.loads(x) for x in f if x.strip()]
        check("a proved spec is admitted and journalled",
              pr.proved and [e.get("admit") for e in written if "admit" in e] == ["lss_admitted_0"], f"{pr} {written}")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            second = lean.LeanChecker(project_dir=aeneas)  # the resumed run's process
            state = second._aeneas_env_for(rust_dir)
        r = lean_server.get_server(aeneas).check("#check @lss_admitted_0", timeout=120, env=state["env"])
        errs = lean._errors((r.stdout or "") + (r.stderr or ""))
        check("a later process's crate env has the spec again, kernel-checked, under its name",
              state["ok"] and [a[0] for a in state["admitted"]] == ["lss_admitted_0"] and r.rc == 0 and not errs
              and "1 of 1 entries" in out.getvalue(), f"{out.getvalue()} {errs}")
        text = second.unit_context(rust_dir, "records.order_pair")
        check("a caller's context in the later process shows the replayed spec of its callee",
              "records.swap p ⦃" in text, text[:600])


SYMCRYPT = os.path.expanduser("~/lss_symcrypt")
# a loop that stores a cast of a spec'd callee's result (pilot7's candidate, as the LLM wrote it)
ADD_LOOP = ("∀ (iter : core.ops.range.Range Std.Usize) (pe_src2 : Array Std.U16 256#usize) "
            "(pe_dst : Array Std.U16 256#usize), iter.end.val ≤ 256 → (∀ j : Nat, iter.start.val ≤ j → j < iter.end.val → "
            "pe_dst[j]!.val < 3329 ∧ pe_src2[j]!.val < 3329) → mlkem.ntt.poly_element_add_in_place_loop iter pe_src2 "
            "pe_dst ⦃ r => ∀ j : Nat, j < 256 → r[j]!.val = (if iter.start.val ≤ j ∧ j < iter.end.val then "
            "(pe_dst[j]!.val + pe_src2[j]!.val) % 3329 else pe_dst[j]!.val) ⦄")
ADD_LOOP_EMPTY = ("∀ (iter : core.ops.range.Range Std.Usize) (pe_src2 : Array Std.U16 256#usize) "
                  "(pe_dst : Array Std.U16 256#usize), iter.end.val ≤ iter.start.val → "
                  "mlkem.ntt.poly_element_add_in_place_loop iter pe_src2 pe_dst ⦃ r => r = pe_dst ⦄")
ADD_LOOP_PROCESSED = ("∀ (iter : core.ops.range.Range Std.Usize) (pe_src2 : Array Std.U16 256#usize) "
                      "(pe_dst : Array Std.U16 256#usize), iter.end.val ≤ 256 → (∀ j : Nat, iter.start.val ≤ j → "
                      "j < iter.end.val → pe_dst[j]!.val < 3329 ∧ pe_src2[j]!.val < 3329) → "
                      "mlkem.ntt.poly_element_add_in_place_loop iter pe_src2 pe_dst ⦃ r => ∀ j : Nat, "
                      "iter.start.val ≤ j → j < iter.end.val → r[j]!.val = (pe_dst[j]!.val + pe_src2[j]!.val) % 3329 ⦄")
LANE4_LOOP = ("∀ (iter : core.ops.range.Range Std.Usize) (self : sha3.keccak4x.Lane4) (other : sha3.keccak4x.Lane4) "
              "(r : Array Std.U64 4#usize), iter.end.val = 4 → iter.start.val ≤ 4 → sha3.keccak4x.Lane4.{f}_loop iter self "
              "other r ⦃ r' => ∀ (j : Nat), j < 4 → r'[j]! = (if j < iter.start.val then r[j]! else {op}) ⦄")


def run_full_symcrypt(checker):
    """SymCrypt's committed Aeneas code (~/lss_symcrypt), callees first as a crate's run
    goes: the statements a pilot run left unproved, each by the attempt that closes it."""
    print("=== full: SymCrypt's code, callees first ===")
    if not os.path.isdir(SYMCRYPT):
        check(f"{SYMCRYPT} exists", False, "not a directory")
        return
    steps = [  # (title, function, statement, attempt label it must close by, or None for any)
        ("a general spec closes with the constants unfolded, branches split and values compared",
         "mlkem.ntt.mod_reduce",
         "∀ (a : Std.U32), a.val < 2 * 3329 → mlkem.ntt.mod_reduce a ⦃ r => r.val = a.val % 3329 ⦄", None),
        ("a caller's general spec steps through its callee's", "mlkem.ntt.mod_add",
         "∀ (a : Std.U32) (b : Std.U32), a.val < 3329 → b.val < 3329 → "
         "mlkem.ntt.mod_add a b ⦃ r => r.val = (a.val + b.val) % 3329 ⦄", None),
        ("a point spec Lean's recursion limit stops unfolding closes from the function's own general spec",
         "mlkem.ntt.mod_reduce", "∀ (a : Std.U32), a = 0#u32 → mlkem.ntt.mod_reduce a ⦃ r => r = 0#u32 ⦄", "aeneas:o"),
        ("a caller's point spec closes through its callee's proved spec", "mlkem.ntt.mod_add",
         "∀ (a : Std.U32) (b : Std.U32), a = 0#u32 → b < 3329#u32 → mlkem.ntt.mod_add a b ⦃ r => r = b ⦄", None),
        ("a spec about a crate constant that is a structure closes with it unfolded",
         "mlkem.key.get_internal_params_from_params",
         "∀ (params : mlkem.key.Params), params = mlkem.key.Params.MlKem512 → "
         "mlkem.key.get_internal_params_from_params params ⦃ r => r.params = mlkem.key.Params.MlKem512 ⦄", None),
        ("a spec past a match on an enum argument closes with its callees opened, one whose only spec does not "
         "apply too, and the enums split",
         "mlkem.sizeof_key_format_from_params",
         "∀ (params : mlkem.key.Params) (format : mlkem.key.Format), format = mlkem.key.Format.PrivateSeed → "
         "mlkem.sizeof_key_format_from_params params format ⦃ r => r = 64#usize ⦄", "aeneas:v"),
        ("a function that unwraps a Result is proved, on the axiom Rust's formatter type is",
         "mlkem.ntt.load_u16_le",
         "∀ (pb_src : Slice Std.U8) (h : 2 ≤ pb_src.length), ∀ (lss_a0 : _), lss_a0 = (0#usize) → "
         "mlkem.ntt.load_u16_le pb_src lss_a0 ⦃ r => True ⦄", None),
    ]
    for title, fn, stmt, label in steps:
        pr = checker.try_aeneas(stmt, fn, SYMCRYPT)
        check(title, pr.proved and (label is None or pr.method == label), f"{pr.method} {pr.error[:400]}")
        if label == "aeneas:o":
            check("a point spec proved from the function's own spec is admitted for its callers",
                  any(s == stmt for _, s, _, _ in checker._aeneas_env_for(SYMCRYPT)["admitted"]))
    check("the formatter axiom is listed with the proof", any(a.endswith("core.fmt.Formatter") for a in pr.axioms or []),
          str(pr.axioms))
    pr = checker.try_rec_loop(ADD_LOOP, "mlkem.ntt.poly_element_add_in_place_loop", SYMCRYPT)
    check("a loop that stores a cast of its callee's result proves its value spec (the cast-in-range lemma on, "
          "1000000 heartbeats, reads bridged)", pr.proved and pr.method == "aeneas:r", pr.error[:400])
    unit = "mlkem.ntt.poly_element_add_in_place_loop"
    pr = checker.try_aeneas(ADD_LOOP_EMPTY, unit, SYMCRYPT)
    active = checker._aeneas_env_for(SYMCRYPT)["active"]
    act = next((v for k, v in active.items() if k.endswith(unit)), "")
    check("the loop's empty-range spec, with fewer hypotheses, is merged with its value spec, not put in its place",
          pr.proved and act.endswith(".comb"), f"{pr.method} {pr.error[:200]} active={act}")
    pr = checker.try_aeneas_own(ADD_LOOP_PROCESSED, unit, SYMCRYPT)
    check("a narrower spec of the loop then follows from its proved ones, through the merged step lemma",
          pr.proved and pr.method == "aeneas:o", pr.error[:400])
    for f, op in (("andnot", "(~~~ self[j]!) &&& other[j]!"), ("xor", "self[j]! ^^^ other[j]!")):
        pr = checker.try_rec_loop(LANE4_LOOP.format(f=f, op=op), f"sha3.keccak4x.Lane4.{f}_loop", SYMCRYPT)
        check(f"a loop Aeneas wrote as a recursive function ({f}_loop) is proved as a recursive theorem, "
              "its measure read off its Range", pr.proved and pr.method == "aeneas:r", pr.error[:400])
    pr = checker.try_aeneas("∀ (self : sha3.keccak4x.Lane4), ∀ (lss_a0 : _), lss_a0 = self → "
                            "sha3.keccak4x.Lane4.xor self lss_a0 ⦃ r => ∀ (i : Fin 4), r[i.val]! = 0#u64 ⦄",
                            "sha3.keccak4x.Lane4.xor", SYMCRYPT)
    check("the loop's caller steps through the loop's proved spec", pr.proved, pr.error[:400])


def run_static_journal():
    """a crate env's changes are journalled, and a later process of the same run
    replays them: a resumed run keeps the specs its callees proved before a crash."""
    print("=== static: the crate env's journal ===")
    import contextlib
    import io
    import re
    import tempfile
    import lean
    import lean_server
    import callgraph

    journal = os.path.join(tempfile.mkdtemp(), "journal-Crate.jsonl")
    ok_admit = [True]

    def reply(code):
        return "".join(_verdict_line(n, ok_admit[0]) for n in re.findall(r"name:(lss_admitted_\d+)", code))

    def lines():
        with open(journal, encoding="utf-8") as f:
            return [json.loads(x) for x in f if x.strip()]

    helper = "@[simp] def lss_hp_a (x : Nat) : Nat := x"
    stmt = "∀ x, Crate.f x ⦃ r => r = x ⦄"
    fake = FakeServer(reply)
    with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _Graph())), \
            Patch((os, "environ", {**os.environ, "LSS_JOURNAL": journal})):
        with contextlib.redirect_stdout(io.StringIO()):
            first = lean.LeanChecker(project_dir="/aeneas")
            state = first._aeneas_env_for("/crate")
            first.ensure_helpers("/crate", helper)
            first._aeneas_admit("/crate", state, "lss_admitted_4", stmt, "unfold Crate.f; step*", "Crate.f")
        written = lines()
        check("a helper defined and a spec admitted are journalled, in order, with their crate",
              [("helper" in e, e["project"]) for e in written] == [(True, "/crate"), (False, "/crate")]
              and written[1]["admit"] == "lss_admitted_4" and written[1]["stmt"] == stmt, str(written))
        state["restarts"] = -1  # the Lean server restarted: the env is rebuilt from memory
        with contextlib.redirect_stdout(io.StringIO()):
            first._aeneas_env_for("/crate")
        check("a rebuilt env's replay is not journalled again", len(lines()) == 2, str(lines()))

        fake.sent.clear()
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            second = lean.LeanChecker(project_dir="/aeneas")  # the resumed run's process
            st2 = second._aeneas_env_for("/crate")
        texts = [x["code"] for x in fake.sent]
        h_at = next((i for i, t in enumerate(texts) if "lss_hp_a" in t), -1)
        a_at = next((i for i, t in enumerate(texts) if "lss_register_step lss_admitted_4" in t), -1)
        check("a later process replays the journal when it first builds the crate env: helper, then spec",
              "lss_hp_a" in st2["helpers"] and [a[0] for a in st2["admitted"]] == ["lss_admitted_4"]
              and 0 <= h_at < a_at and len(lines()) == 2 and "2 of 2 entries" in out.getvalue(),
              f"{texts} {out.getvalue()}")
        check("new specs are named past the replayed ones, so no name is used twice",
              second._aeneas_admit_counter.get("/crate") == 5, str(second._aeneas_admit_counter))

        # a process of a run with --workers: an earlier depth's journal is replayed, read
        # only, and its specs are named from its own range
        own = os.path.join(os.path.dirname(journal), "journal-Crate-d002-w1.jsonl")
        fake.sent.clear()
        with Patch((os, "environ", {**os.environ, "LSS_JOURNAL": own, "LSS_JOURNAL_REPLAY": journal,
                                    "LSS_ADMIT_BASE": str(3 * lean.ADMIT_RANGE)})):
            with contextlib.redirect_stdout(io.StringIO()):
                par = lean.LeanChecker(project_dir="/aeneas")
                st_p = par._aeneas_env_for("/crate")
                par._aeneas_admit("/crate", st_p, f"lss_admitted_{par._aeneas_admit_counter.get('/crate', -1)}", stmt, "unfold Crate.f; step*",
                                  "Crate.f")
        own_rows = []
        if os.path.exists(own):
            with open(own, encoding="utf-8") as f:
                own_rows = [json.loads(x) for x in f if x.strip()]
        check("a process of a parallel run replays the earlier depths' journals, writes only its own, and names "
              "its specs from its own range, so two processes never pick one name",
              [a[0] for a in st_p["admitted"]][:1] == ["lss_admitted_4"] and len(lines()) == 2
              and [r.get("admit") for r in own_rows] == [f"lss_admitted_{3 * lean.ADMIT_RANGE}"],
              f"{st_p['admitted']} {own_rows}")

        with open(journal, "a", encoding="utf-8") as f:
            f.write('{"project": "/crate", "admit": "lss_adm')  # the process was killed mid-write
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            st_cut = lean.LeanChecker(project_dir="/aeneas")._aeneas_env_for("/crate")
        with open(journal, encoding="utf-8") as f:
            cut_ends = f.read().endswith("\n")
        check("a journal line cut short by a kill is skipped, the entries before it are replayed, "
              "and the next entry starts a line of its own",
              [a[0] for a in st_cut["admitted"]] == ["lss_admitted_4"] and "a broken line is skipped" in out.getvalue()
              and cut_ends, out.getvalue())

        ok_admit[0] = False  # the kernel no longer accepts the proof
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            third = lean.LeanChecker(project_dir="/aeneas")
            st3 = third._aeneas_env_for("/crate")
        check("a replayed spec the kernel now rejects is reported and left out, never admitted unchecked",
              not st3["admitted"] and "1 of 2 entries; failed: lss_admitted_4" in out.getvalue(), out.getvalue())


def run_static_replay_restart():
    """a replay that a restart cuts short is started again from a new build; a second one
    stops the run, never leaving the specs after the restart out as kernel rejections."""
    print("=== static: a replay cut short by a restart ===")
    import contextlib
    import io
    import re
    import tempfile
    import lean
    import lean_server
    import callgraph

    journal = os.path.join(tempfile.mkdtemp(), "journal-Crate.jsonl")
    with open(journal, "w", encoding="utf-8") as f:
        for n in (4, 5, 6):
            f.write(json.dumps({"project": "/crate", "admit": f"lss_admitted_{n}", "stmt": f"∀ x, Crate.f x ⦃ r => r = x + {n} ⦄",
                                "tactic": "unfold Crate.f; step*", "unit": "Crate.f"}) + "\n")

    class _Restarting(FakeServer):
        """restarts while it admits lss_admitted_5, `times` times: the admits after it then
        fail on the lost env, as any call does whose env the restart took"""
        def __init__(self, times):
            super().__init__(self.answer)
            self.n, self.times = 0, times

        def answer(self, code):
            names = re.findall(r"name:(lss_admitted_\d+)", code)
            if "lss_admitted_5" in names and self.times:
                self.times -= 1
                self.n += 1
                return ":0:0: error: lean repl timeout"
            return "".join(_verdict_line(n, True) for n in names)

        def restarts(self):
            return self.n

        def stats(self):
            return {"restarts": self.n}

    def replay(times):
        fake = _Restarting(times)
        out = io.StringIO()
        with Patch((lean_server, "get_server", lambda *a, **k: fake), (callgraph, "for_project", lambda p: _Graph())), \
                Patch((os, "environ", {**os.environ, "LSS_JOURNAL": journal})), contextlib.redirect_stdout(out):
            try:
                st = lean.LeanChecker(project_dir="/aeneas")._aeneas_env_for("/crate")
            except lean.CrateEnvUnavailable as e:
                st = e
        return st, out.getvalue()

    st, out = replay(1)
    check("a replay a restart cut short is started again from a new build, and keeps every spec",
          isinstance(st, dict) and [a[0] for a in st["admitted"]] == ["lss_admitted_4", "lss_admitted_5", "lss_admitted_6"]
          and "the server restarted during the replay; building it again" in out, f"{st} {out}"[:600])
    st, out = replay(2)
    check("a second replay cut short stops the run, as a build that fails twice does",
          isinstance(st, lean.CrateEnvUnavailable) and "two replays" in str(st), f"{st} {out}"[:600])


def run_static_constants():
    """a crate's scalar constants reach the solvers as value lemmas; only a struct constant
    the unit's code names is unfolded; a value lemma Lean rejects costs only itself."""
    print("=== static: the crate's constants ===")
    import contextlib
    import io
    import lean
    import lean_server

    class _ConstGraph:
        crate = "symcrust"
        texts = {"symcrust.mlkem.ntt.Q": "@[global_simps, irreducible]\ndef mlkem.ntt.Q : Std.U32 :=\n  3329#u32",
                 "symcrust.mlkem.ntt.NEG": "def mlkem.ntt.NEG : Std.I16 := -3327#i16",
                 "symcrust.mlkem.key.PARAMS": "def mlkem.key.PARAMS : mlkem.key.InternalParams :=\n  { n_rows := 2#u8 }",
                 "symcrust.mlkem.ntt.ZETA": "def mlkem.ntt.ZETA : Array Std.U16 128#usize :=\n  Array.make 128#usize [1#u16]",
                 "symcrust.mlkem.SIZE": "def mlkem.SIZE : Result Std.Usize := 2#usize * 32#usize",
                 "symcrust.mlkem.f": "def mlkem.f (x : Std.U32) : Result Std.U32 := do\n"
                                     "  let p := mlkem.key.PARAMS\n  let z := mlkem.ntt.ZETA\n  x + mlkem.ntt.Q"}
        names = set(texts)
        crate_text = ("@[discriminant isize [1,2,3]]\ninductive mlkem.key.Params where\n| MlKem512 : mlkem.key.Params\n"
                      "/-- [c::Mode] -/\n@[discriminant isize]\ninductive c.Mode where\n| A : c.Mode\n"
                      "inductive c.Tree where\n| leaf : c.Tree\n")

        def def_text(self, n):
            return self.texts.get(n)

        def is_constant(self, n):
            return n != "symcrust.mlkem.f" and n != "symcrust.mlkem.SIZE"
    g = _ConstGraph()
    lemmas = lean.constant_val_lemmas(g).splitlines()
    check("each scalar constant's value becomes a lemma the solvers use, proved by unfolding it, and each enum's "
          "discriminant a simp fact; a struct, a table, a computed constant and an enum with no discriminant do not",
          lemmas == ["@[simp, scalar_tac_simps, agrind =, grind =] theorem lss_val_0 : symcrust.mlkem.ntt.NEG.val = -3327 "
                     ":= by unfold symcrust.mlkem.ntt.NEG; rfl",
                     "@[simp, scalar_tac_simps, agrind =, grind =] theorem lss_val_1 : symcrust.mlkem.ntt.Q.val = 3329 "
                     ":= by unfold symcrust.mlkem.ntt.Q; rfl",
                     "attribute [simp, scalar_tac_simps] symcrust.c.Mode.read_discriminant",
                     "attribute [simp, scalar_tac_simps] symcrust.mlkem.key.Params.read_discriminant"], str(lemmas))
    check("only a struct constant the unit's code names is unfolded, never a scalar or a table",
          lean.unfold_constants(g, ["symcrust.mlkem.f"]) == "\n  try simp only [symcrust.mlkem.key.PARAMS] at *"
          and lean.unfold_constants(g, ["symcrust.mlkem.ntt.Q"]) == "", lean.unfold_constants(g, ["symcrust.mlkem.f"]))

    class _Server:
        def __init__(self):
            self.sent, self.env = [], 10

        def check(self, code, timeout=None, env=None):
            self.sent.append((code, env))
            bad = "lss_val_0" in code  # Lean rejects this lemma, alone or with the others
            if bad:
                return lean_server.CheckResult(stdout="error: unsolved goals", stderr="", rc=0, via="repl", new_env=None)
            self.env += 1
            return lean_server.CheckResult(stdout="", stderr="", rc=0, via="repl", new_env=self.env)
    server, out = _Server(), io.StringIO()
    with contextlib.redirect_stdout(out):
        env = lean.LeanChecker()._add_val_lemmas(server, g, 10)
    check("a value lemma Lean rejects is left out and named; the others are kept, in one env after another",
          env == 13 and [e for _, e in server.sent] == [10, 10, 10, 11, 12]
          and "lss_val_0 : symcrust.mlkem.ntt.NEG" in out.getvalue(),
          f"{env} {server.sent} {out.getvalue()}")


def run_static_timeout_scale():
    """a Lean call's seconds limit is a backstop scaled by [server] timeout_scale; a proof
    is bounded by its heartbeats, so a loaded machine does not change what is proved."""
    print("=== static: seconds limits scaled by timeout_scale ===")
    import lean_server
    import lss_config
    import tomllib

    made, runs = [], []

    class _Worker:
        def __init__(self, project_dir, cmd_timeout=30, import_timeout=180, env_cache_cap=8, mem_cap_bytes=None):
            made.append((cmd_timeout, import_timeout))

        def start(self):
            return True

        def run(self, code, cmd_timeout=None, env=None, prelude=""):
            runs.append(cmd_timeout)
            return lean_server.CheckResult(stdout="", stderr="", rc=0, via="repl", new_env=1)

    with Patch((lean_server, "ReplWorker", _Worker)):
        s = lean_server.LeanServer("/p", {"cmd_timeout": 30, "import_timeout": 180, "lake_timeout": 120,
                                          "timeout_scale": 3, "memory_cap": False})
        s.check("theorem t : True := trivial", timeout=210, env=5)
        s.check("theorem t : True := trivial", env=5)
        plain = lean_server.LeanServer("/p", {"memory_cap": False})
        plain.check("x", timeout=90, env=5)
    with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lss.toml"), "rb") as f:
        toml_scale = tomllib.load(f)["server"].get("timeout_scale")
    check("every seconds limit a Lean call gets is multiplied by timeout_scale: a call's own, the "
          "command default, the import's and lake's",
          runs[:2] == [630, None] and made[0] == (90, 540) and s._lake_timeout == 360, f"{runs} {made}")
    check("without timeout_scale a limit is as given", runs[2:] == [90], str(runs))
    check("the shipped config scales by 3, the default too",
          toml_scale == 3 and lss_config.server_cfg()["timeout_scale"] == 3, str(toml_scale))


if static:
    run_static_timeout_scale()
    run_static_constants()
    run_static_journal()
    run_static_replay_restart()
    run_static_routing()
    run_static_hammer_closer()
    run_static_attempts()
    run_static_goal_proof()
    run_static_loop()
    run_static_rec_loop()
    run_static_budgets()
    run_static_context()
    run_static_report()
else:
    import lean
    import lean_server
    rust_dir, benches = _feature_suite()
    if rust_dir and benches is not None:
        import lss_config
        checker = lean.LeanChecker(project_dir=lss_config.project_dir("aeneas"))
        run_full_routing(rust_dir, benches, checker)
        run_full_hammer_closer(rust_dir, checker)
        run_full_context(rust_dir, benches, checker)
        run_full_journal(rust_dir)
        run_full_symcrypt(checker)
    lean_server.shutdown_all()

print()
if fails:
    print(f"FAILED: {fails}")
    sys.exit(1)
print("all pass")
