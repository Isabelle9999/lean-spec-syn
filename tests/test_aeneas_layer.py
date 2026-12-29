import json
import os
import re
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


class _StubChecker:
    """records which proof layer ran, proves instantly, no lean process."""

    def __init__(self):
        self.calls = []

    def typecheck(self, code, project_dir=None):
        return True, []

    def _aeneas_env_for(self, project_dir):
        return {"ok": False, "error": "no crate env in this stub"}  # the bounded check skips

    def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
        self.calls.append("aeneas")
        import lean
        return lean.ProofResult(proved=True, method="aeneas:a", error="")

    def try_proof(self, lean_env, stmt, func_name=None, project_dir=None):
        self.calls.append("proof")
        import lean
        return lean.ProofResult(proved=True, method="l1:rfl", error="")

    def try_hammer(self, lean_env, stmt, func_name=None, project_dir=None):
        self.calls.append("hammer")
        import lean
        return lean.ProofResult(proved=False, method="", error="")

    def run_pbt(self, code, stmt):  # an unproved spec's last check: no counterexample
        import lean
        return lean.PBTResult(passed=True, counterexample="", message="")


def _spec(func):
    # mentions func twice so validate()'s vacuity check (gate 3) skips as relational
    return {"name": "t1", "stmt": f"forall n, {func} n = {func} n", "status": "pending", "method": ""}


def run_static():
    print("=== static ===")
    import synth
    import lss_config
    import gate

    # the well-formedness gate needs a real Lean server, and only the order of
    # the proof layers is under test here, so every candidate passes the gate
    gate.check_candidate = lambda *a, **k: [
        {"gate": "wf", "check": c, "ok": True, "detail": ""} for c in gate.checks_for(k.get("source", a[-1] if a else None))]

    check("aeneas_layer defaults to true in lss.toml",
          lss_config.proof_cfg()["aeneas_layer"] is True)
    check("aeneas_heartbeats has a default",
          lss_config.proof_cfg()["aeneas_heartbeats"] > 0)

    import lean
    check("premise_selector defaults to local in lss.toml",
          lss_config.proof_cfg()["premise_selector"] == "local")
    hammer_code14, _ = lean._hammer_code('', '∀ (n : Nat), n + 0 = n')
    check("hammer_code emits the local selector line when premise_selector is local",
          "sineQuaNonSelector" in hammer_code14, hammer_code14[:200])

    orig = lss_config.proof_cfg

    # toggle off: aeneas never called, falls to try_proof
    lss_config.proof_cfg = lambda: {"aeneas_layer": False, "aeneas_heartbeats": 200000}
    checker = _StubChecker()
    synth.validate([_spec("f")], "def f (n : Nat) : Nat := n", [], checker,
                   func_name="f", project_dir="/tmp", source="rust-aeneas")
    check("toggle off: aeneas skipped", checker.calls == ["proof"], str(checker.calls))

    # toggle on, not a rust unit: aeneas never called
    lss_config.proof_cfg = orig
    checker = _StubChecker()
    synth.validate([_spec("f")], "def f (n : Nat) : Nat := n", [], checker,
                   func_name="f", project_dir="/tmp", source=None)
    check("non-rust unit: aeneas skipped", checker.calls == ["proof"], str(checker.calls))

    # toggle on, rust unit: aeneas called first, short-circuits the rest
    checker = _StubChecker()
    synth.validate([_spec("f")], "def f (n : Nat) : Nat := n", [], checker,
                   func_name="f", project_dir="/tmp", source="rust-aeneas")
    check("rust unit: aeneas runs before try_proof", checker.calls == ["aeneas"], str(checker.calls))

    # toggle on, rust unit the Aeneas layer cannot prove: the general layers never run
    class _Fails(_StubChecker):
        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            self.calls.append("aeneas")
            return lean.ProofResult(proved=False, method="", error="")

    checker = _Fails()
    out = synth.validate([_spec("f")], "def f (n : Nat) : Nat := n", [], checker,
                         func_name="f", project_dir="/tmp", source="rust-aeneas")
    check("rust unit the Aeneas layer cannot prove: unproved, with no general tactic, hammer or decomposition",
          checker.calls == ["aeneas"] and out[0]["status"] == "unproved", f"{checker.calls} {out[0]['status']}")

    # a candidate the gate rejects is repaired from the gate's error: twice for Rust,
    # with the Aeneas vocabulary, once for pure Lean
    def repairs(source):
        asked, fails = [], [2]

        class _LLM:
            def _ask(self, prompt):
                asked.append(prompt)
                return "theorem t1 : forall n, f n = f n := sorry"

        def gate_check(*a, **k):
            fails[0] -= 1
            ok = fails[0] < 0
            return [{"gate": "wf", "check": c, "ok": ok, "detail": "" if ok else "Invalid field `size`"}
                    for c in gate.checks_for(k.get("source", a[-1] if a else None))]
        old = gate.check_candidate
        gate.check_candidate = gate_check
        try:
            out = synth.validate([_spec("f")], "def f (n : Nat) : Nat := n", [], _StubChecker(), llm=_LLM(),
                                 func_name="f", project_dir="/tmp", source=source)
        finally:
            gate.check_candidate = old
        return asked, out[0]["status"]
    rust_asked, rust_status = repairs("rust-aeneas")
    lean_asked, lean_status = repairs(None)
    check("a Rust candidate the gate rejects gets two repairs, each shown the gate's error and the Aeneas vocabulary",
          len(rust_asked) == 2 and all("Invalid field `size`" in p and "AENEAS VALUES" in p for p in rust_asked)
          and rust_status != "rejected", f"{len(rust_asked)} {rust_status}")
    import callgraph

    class _DivGraph:
        crate, names = "C", {"C.loop", "C.rec", "C.plain"}

        def can_diverge(self, n):
            return n == "C.loop"

        def recursive(self, n):
            return n == "C.rec"
    old_fp = callgraph.for_project
    callgraph.for_project = lambda p: _DivGraph()  # type: ignore[assignment]
    try:
        divs = [gate.may_diverge("/c", n) for n in ("loop", "C.rec", "plain")]
    finally:
        callgraph.for_project = old_fp
    check("⦃ ⦄div is allowed for a unit that can diverge or recurses, named with or without its crate",
          divs == [True, True, False], str(divs))
    check("a pure Lean candidate gets one repair, without the Aeneas vocabulary",
          len(lean_asked) == 1 and "AENEAS VALUES" not in lean_asked[0] and lean_status == "rejected",
          f"{len(lean_asked)} {lean_status}")

    # a spec proved later in the pass gives an earlier one of the same function
    class _Later(_StubChecker):
        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            self.calls.append(f"aeneas:{candidate_id}")
            return lean.ProofResult(proved=candidate_id == "general", method="aeneas:q", error="")

        def try_proof(self, lean_env, stmt, func_name=None, project_dir=None):
            return lean.ProofResult(proved=False, method="", error="")

        def try_aeneas_own(self, stmt, func, project_dir, candidate_id=None):
            self.calls.append(f"own:{candidate_id}")
            return lean.ProofResult(proved=True, method="aeneas:o", error="")
    checker = _Later()
    point = {"name": "point", "stmt": "forall n, n = 0 -> f n = f n", "status": "pending", "method": ""}
    general = {"name": "general", "stmt": "forall n, f n = f n", "status": "pending", "method": ""}
    out = synth.validate([point, general], "def f (n : Nat) : Nat := n", [], checker,
                         func_name="f", project_dir="/tmp", source="rust-aeneas")
    check("an unproved spec is tried again from a spec of the same function proved after it",
          [c for c in checker.calls if c != "hammer"] == ["aeneas:point", "aeneas:general", "own:point"]
          and [sp["status"] for sp in out] == ["proved", "proved"] and out[0]["method"] == "aeneas:o",
          f"{checker.calls} {[(sp['name'], sp['status'], sp['method']) for sp in out]}")

    lss_config.proof_cfg = orig


# the fixture is a slice of a real aeneas-translated crate (records.swap /
# records.order_pair from FeatureSuite): a synthetic def mimicking aeneas's own
# output (dotted names, namespace, do-notation call chains) did not reproduce the
# @[step] pickup reliably — see the project notes for why this test uses the real
# crate instead.
SWAP_EQ = "forall (p : records.Pair), records.swap p = ok { first := p.second, second := p.first }"
SWAP_EX = "forall (p : records.Pair), exists r, records.swap p = ok r ∧ r.first = p.second ∧ r.second = p.first"
SWAP_EX_TRUE = "forall (p : records.Pair), exists r, records.swap p = ok r"
SWAP_FORALL = ("forall (p r : records.Pair), records.swap p = ok r -> "
               "r.first = p.second ∧ r.second = p.first")
SWAP_HALF1 = "forall (p : records.Pair), exists r, records.swap p = ok r ∧ r.first = p.second"
SWAP_HALF2 = "forall (p : records.Pair), exists r, records.swap p = ok r ∧ r.second = p.first"
SWAP_DIFF_BINDER = ("forall (p : records.Pair) (h : p.first = p.first), "
                     "exists r, records.swap p = ok r ∧ r.first = p.second ∧ r.second = p.first")
ORDER_PAIR_GOAL = "forall (p : records.Pair), exists r, records.order_pair p = ok r ∧ r.first ≤ r.second"
# the rust candidates' own form since the gate: a Hoare triple on the call
SWAP_HOARE = "forall (p : records.Pair), records.swap p ⦃ r => r.first = p.second ∧ r.second = p.first ⦄"
SWAP_HOARE_HALF1 = "forall (p : records.Pair), records.swap p ⦃ r => r.first = p.second ⦄"
SWAP_HOARE_HALF2 = "forall (p : records.Pair), records.swap p ⦃ r => r.second = p.first ⦄"
# a spec with fewer binders that says nothing (an empty loop's, in spirit) and one with more that
# says what a caller needs
SWAP_HOARE_WEAK = "forall (p : records.Pair), records.swap p ⦃ _ => True ⦄"
SWAP_HOARE_HYP = ("forall (p : records.Pair) (h : p.first = p.first), "
                  "records.swap p ⦃ r => r.first = p.second ∧ r.second = p.first ⦄")


def _parse_steps(text):
    import json
    import re
    out = []
    for m in re.finditer(r"LSS_STEP (\{[^\n]*\})", text or ""):
        try:
            out.append(json.loads(m.group(1)))
        except json.JSONDecodeError:
            continue
    return out


def run_full():
    print("=== full ===")
    import lean
    import lean_server
    import lss_config
    import callgraph

    proj = lss_config.project_dir("aeneas")
    if not os.path.isdir(proj):
        check("~/lss_lean/aeneas exists", False, f"not a directory: {proj}")
        return
    rust_dir = os.path.expanduser("~/rust_benchmarks")
    code_dir = os.path.join(rust_dir, "FeatureSuite", "Code")
    if not os.path.isdir(code_dir):
        check("~/rust_benchmarks/FeatureSuite/Code exists", False, f"not a directory: {code_dir}")
        return
    server = lean_server.get_server(proj, lss_config.server_cfg())
    check("server started", server._worker is not None)

    g = callgraph.for_project(rust_dir)
    # the crate env's own text: the crate, Aeneas's options and opens set again after it,
    # LSS's commands and the aeneas layer
    base = lean.LeanChecker()._aeneas_env_text(rust_dir)[0] + f"\nopen {g.crate}\n"

    def run(label, extra, timeout=90):
        r = server.check(base + extra, timeout=timeout)
        return r

    # a read with its bound proof (`l[i]`, as Array.index_usize's spec leaves it) against a
    # hypothesis on reads written `l[j]!`: simp cannot rewrite inside `Array U16 256#usize`,
    # rw can, and the loop closer does it first
    r = run("read bridge", f"""
theorem t_read_bridge (pe_dst : Std.Array U16 256#usize) (iter : core.ops.range.Range Usize)
    (h1 : iter.end.val ≤ 256) (hlt : iter.start.val < iter.end.val) (H : ∀ j < 256, (pe_dst.val[j]!).val < 3329)
    (h : iter.start.val < pe_dst.val.length) : (pe_dst.val[iter.start.val]'h).val < 3329 := by
  {lean.LOOP_CLOSE}
""")
    check("the loop closer closes a read with its bound proof from a hypothesis on reads written [j]!",
          r.rc == 0 and not lean._errors((r.stdout or "") + (r.stderr or "")),
          ((r.stdout or "") + (r.stderr or ""))[:400])

    # a step lemma's result over every index, stated on array reads `r[j]!`, and a goal at one
    # index that needs arithmetic (simp_all alone does not close it): the own-spec route puts
    # reads in one form, goal and hypotheses alike, before AENEAS_CLOSE
    r = run("one read form", f"""
theorem t_one_read_form (r s : Std.Array U16 256#usize) (x : Nat) (hx : x < 256)
    (H : ∀ j < 256, (r[j]!).val = (s[j]!).val * 1353 * 169 % 3329) :
    (r[x]!).val = (s[x]!).val * 2285 % 3329 := by
  {lean.READS}
  {lean.AENEAS_CLOSE}
""")
    check("a fact over every index closes a goal at one index once reads are in one form",
          r.rc == 0 and not lean._errors((r.stdout or "") + (r.stderr or "")),
          ((r.stdout or "") + (r.stderr or ""))[:400])

    # the shapes SymCrypt's mont_mul leaves: a masked value times a constant, with the
    # mask in the goal or, as step* leaves it, in an assumption on values; and a
    # product of two bounded values
    r = run("masks and products", """
theorem t_mask (i : Aeneas.Std.U32) (inv : Aeneas.Std.U32) (h : inv = i &&& 65535#u32) :
    inv.val * 3329 ≤ Aeneas.Std.U32.max := by
  subst h; scalar_tac

theorem t_mask_hyp (i : Aeneas.Std.U32) (inv : Aeneas.Std.U32) (h : inv.val = i.val &&& 65535) :
    inv.val * 3329 ≤ Aeneas.Std.U32.max := by
  scalar_tac

theorem t_product (a b : Aeneas.Std.U32) (ha : a.val < 3329) (hb : b.val ≤ 65535) :
    a.val * b.val ≤ Aeneas.Std.U32.max := by
  scalar_tac +nonLin
""")
    check("a masked value's bound reaches scalar_tac, and +nonLin bounds a product of two bounded values",
          r.rc == 0 and not lean._errors((r.stdout or "") + (r.stderr or "")), ((r.stdout or "") + (r.stderr or ""))[:400])

    # the value of a number read from bytes, closed by simp alone (the facts are simp
    # lemmas), and every byte-value fact proved by the kernel alone
    facts = ["lss_fromLEBytes_toNat", "lss_U16_from_le_bytes_val", "lss_U32_from_le_bytes_val",
             "lss_U64_from_le_bytes_val", "lss_toLEBytes_getElem!_toNat", "lss_to_le_bytes_getElem!_val"]
    r = run("byte values", """
theorem t_le16 (a : Aeneas.Std.Array Aeneas.Std.U8 2#usize) :
    (Aeneas.Std.core.num.U16.from_le_bytes a).val = a.val[0]!.val + 256 * a.val[1]!.val := by
  simp
""" + "\n".join(f"#print axioms {n}" for n in facts))
    out = (r.stdout or "") + (r.stderr or "")
    info = "\n".join(m["text"] for m in (r.messages or []) if m.get("severity") == "info")  # #print axioms
    axioms = re.findall(r"'(?:[\w.]+\.)?(lss_\w+!?\w*)' depends on axioms: \[([^\]]*)\]", info)
    check("a number read from bytes has its value by simp, and each byte-value fact is proved by the kernel "
          "alone (no sorry, no native code)",
          r.rc == 0 and not lean._errors(out) and sorted(n for n, _ in axioms) == sorted(facts)
          and all(set(a.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for _, a in axioms),
          (out + info)[:600])

    # a derived PartialEq on an enum, as Aeneas translates it: equal discriminants iff equal
    # values. split into cases it closes once the discriminant is a simp fact (the crate
    # fact lean.constant_val_lemmas makes for it), and not without
    enum = ("@[discriminant isize [1,2]]\ninductive t_enum.E where\n| A : t_enum.E\n| B : t_enum.E\n\n")

    class _EnumGraph:
        names, crate_text, crate = set(), enum, ""  # declared outside any namespace
    eq = ("theorem t_disc (x y : t_enum.E) : decide (x.read_discriminant = y.read_discriminant) = true ↔ x = y := by\n"
          f"  cases x <;> cases y\n  {lean.AENEAS_CLOSE}\n")
    r = run("discriminant", enum + lean.constant_val_lemmas(_EnumGraph()) + "\n" + eq)
    r0 = run("no discriminant fact", enum + eq)
    check("an enum's derived equality closes once its discriminant is a simp fact, and not without",
          r.rc == 0 and not lean._errors((r.stdout or "") + (r.stderr or ""))
          and lean._errors((r0.stdout or "") + (r0.stderr or "")),
          ((r.stdout or "") + (r.stderr or ""))[:400] + " | " + ((r0.stdout or "") + (r0.stderr or ""))[:200])

    for label, stmt in (("equation", SWAP_EQ), ("exists", SWAP_EX), ("exists-true", SWAP_EX_TRUE),
                        ("forall-arrow", SWAP_FORALL)):
        r = run(label, f"theorem t_{label.replace('-', '_')} : {stmt} := by\n"
                       "  lss_spec_form\n  unfold records.swap\n  step*\n")
        check(f"{label} shape proved through lss_spec_form", r.rc == 0, (r.stderr or "")[:300])

    r = run("caller without registration", f"""
theorem caller_unregistered : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("caller unproved without callee's spec registered",
          r.rc != 0 and "unsolved goals" in (r.stderr or ""), (r.stderr or "")[:300])

    r = run("caller with registration", f"""
theorem swap_spec : {SWAP_EX} := by
  lss_spec_form
  unfold records.swap
  step*

lss_register_step swap_spec

theorem caller_registered : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("caller proved once callee's spec is registered, callee not unfolded", r.rc == 0, (r.stderr or "")[:300])

    # a Hoare-triple spec is registered as it stands (it already has the shape of a
    # step lemma), and a caller then proves through it without unfolding swap
    r = run("hoare spec registered", f"""
theorem swap_hoare : {SWAP_HOARE} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_hoare

theorem order_pair_via_hoare : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    steps = _parse_steps(r.stderr)
    check("hoare spec: registered as a new step lemma, not skipped",
          "LSS_SKIP_STEP swap_hoare" not in (r.stderr or "") and
          any(s.get("action") == "new" and s.get("active") == "swap_hoare.step" for s in steps), str(steps))
    check("hoare spec: caller proves through it", r.rc == 0, (r.stderr or "")[:300])

    r = run("hoare halves combine", f"""
theorem swap_hoare_h1 : {SWAP_HOARE_HALF1} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_hoare_h1

theorem swap_hoare_h2 : {SWAP_HOARE_HALF2} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_hoare_h2

theorem order_pair_via_hoare_halves : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    steps = _parse_steps(r.stderr)
    check("hoare halves: combined into one step lemma",
          any(s.get("action") == "combined" and s.get("active") == "swap_hoare_h2.comb" for s in steps), str(steps))
    check("hoare halves: caller proves through the combination", r.rc == 0, (r.stderr or "")[:300])

    # the AND combinator (point 1) fixes the former known gap: step tries @[step]
    # lemmas for the same call newest-first and uses the first that applies
    # (Aeneas Tactic/Step/Step.lean:1123-1134), so registering a weak spec after a
    # strong one used to starve a caller that needed the strong one. now the two
    # combine into one lemma (strong ∧ weak), so the caller still proves.
    r = run("multiple specs, strong then weak", f"""
theorem swap_strong_t3 : {SWAP_EX} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_strong_t3

theorem swap_weak_t3 : {SWAP_EX_TRUE} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_weak_t3

theorem order_pair_strong_then_weak : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("strong then weak: combined, caller still proves", r.rc == 0, (r.stderr or "")[:300])
    steps = _parse_steps(r.stderr)
    check("strong then weak: LSS_STEP reports combined",
          any(s.get("action") == "combined" for s in steps), str(steps))

    # swap's two halves admitted separately: neither half alone determines both
    # fields of r, so order_pair only proves once the AND lemma combines them.
    r = run("swap halves: first half alone is not enough", f"""
theorem swap_half1_a : {SWAP_HALF1} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_half1_a

theorem order_pair_half1_only : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("swap halves: half1 alone is not enough",
          r.rc != 0 and "unsolved goals" in (r.stderr or ""), (r.stderr or "")[:300])

    r = run("swap halves: both halves combine", f"""
theorem swap_half1_b : {SWAP_HALF1} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_half1_b

theorem swap_half2_b : {SWAP_HALF2} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_half2_b

theorem order_pair_both_halves : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("swap halves: combined via AND, caller proves", r.rc == 0, (r.stderr or "")[:300])
    steps = _parse_steps(r.stderr)
    check("swap halves: LSS_STEP reports combined",
          any(s.get("action") == "combined" for s in steps), str(steps))

    # different binders, both orders: the two are merged into one active @[step] lemma
    # (each spec's result under its own hypotheses), and LSS_STEP says so.
    r = run("different binders: fewer first, then more", f"""
theorem swap_fewer_a : {SWAP_EX} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_fewer_a

theorem swap_more_a : {SWAP_DIFF_BINDER} := by
  intro p h
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_more_a

theorem order_pair_fewer_then_more : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
  {lean.AENEAS_CLOSE}
""")
    check("different binders (fewer, more): caller still proves", r.rc == 0, (r.stderr or "")[:300])
    steps = _parse_steps(r.stderr)
    check("different binders (fewer, more): LSS_STEP reports the two merged, the merged lemma active",
          any(s.get("action") == "merged" and s.get("active") == "swap_more_a.comb"
              and s.get("replaced") == "swap_fewer_a.step" for s in steps), str(steps))

    r = run("different binders: more first, then fewer", f"""
theorem swap_more_b : {SWAP_DIFF_BINDER} := by
  intro p h
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_more_b

theorem swap_fewer_b : {SWAP_EX} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_fewer_b

theorem order_pair_more_then_fewer : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
  {lean.AENEAS_CLOSE}
""")
    check("different binders (more, fewer): caller still proves", r.rc == 0, (r.stderr or "")[:300])
    steps = _parse_steps(r.stderr)
    check("different binders (more, fewer): LSS_STEP reports the two merged, the merged lemma active",
          any(s.get("action") == "merged" and s.get("active") == "swap_fewer_b.comb"
              and s.get("replaced") == "swap_more_b.step" for s in steps), str(steps))

    # the case the merge is for: a spec with fewer binders that says nothing would win the
    # old rule (fewer binders stays active) over the one a caller needs, in either order
    for order, (a, b) in (("weak first", ("weak", "hyp")), ("strong first", ("hyp", "weak"))):
        thm = {"weak": ("swap_w", SWAP_HOARE_WEAK, ""), "hyp": ("swap_h", SWAP_HOARE_HYP, "  intro p h\n")}
        text = "".join(f"theorem {thm[k][0]}_{i} : {thm[k][1]} := by\n{thm[k][2]}  lss_spec_form\n"
                       f"  unfold records.swap\n  step*\nlss_register_step {thm[k][0]}_{i}\n\n"
                       for i, k in enumerate((a, b)))
        r = run(f"a weak spec with fewer binders, {order}", text + f"""
theorem order_pair_{a}_{b} : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
  {lean.AENEAS_CLOSE}
""")
        steps = _parse_steps(r.stderr)
        check(f"a spec with fewer binders that says nothing does not displace the one a caller needs ({order}): "
              "merged, and the caller proves", r.rc == 0 and any(s.get("action") == "merged" for s in steps),
              (r.stderr or "")[:400] + str(steps))

    r = run("multiple specs, weak then strong", f"""
theorem swap_weak_t3b : {SWAP_EX_TRUE} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_weak_t3b

theorem swap_strong_t3b : {SWAP_EX} := by
  lss_spec_form
  unfold records.swap
  step*
lss_register_step swap_strong_t3b

theorem order_pair_weak_then_strong : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
""")
    check("registration order weak-then-strong: caller proves (strong registered last)",
          r.rc == 0, (r.stderr or "")[:300])

    restarts_before = server._worker.restarts
    trips = (f"theorem trips : {ORDER_PAIR_GOAL} := by\n  lss_spec_form\n"
             "  unfold records.order_pair\n  grind")
    after = "theorem after_trip : forall (p : records.Pair), p = p := by\n  intro p\n  rfl"
    r = run("heartbeat trip", lean.proof_check_call(trips, "trips", 1) + "\n" +
            lean.proof_check_call(after, "after_trip", 0) + "\n")
    verdicts = lean.parse_proof_verdicts(r.stderr)
    check("heartbeat trip: trips ok=false", verdicts.get("trips", {}).get("ok") is False,
          str(verdicts.get("trips")))
    check("heartbeat trip: after_trip still proves, ok=true", verdicts.get("after_trip", {}).get("ok") is True,
          str(verdicts.get("after_trip")))
    check("heartbeat trip: server did not restart", server._worker.restarts == restarts_before,
          f"before={restarts_before} after={server._worker.restarts}")

    r = run("open goals logged", f"""
theorem open_goal_demo : {ORDER_PAIR_GOAL} := by
  lss_spec_form
  unfold records.order_pair
  step*
  lss_log_goals
  all_goals sorry
""")
    check("open goal logged with a head symbol", "LSS_GOALS " in (r.stderr or "") and '"head"' in (r.stderr or ""),
          (r.stderr or "")[:300])
    r = run("a goal that asks for a value", """
theorem t_data_goal : ∃ n : Nat, n = n := by
  refine ⟨?_, ?_⟩
  lss_log_goals
  all_goals sorry
""")
    flags = sorted(json.loads(m.group(1)).get("prop") for m in re.finditer(r"LSS_GOALS (\{[^\n]*\})", r.stderr or ""))
    check("a logged goal says whether it is a fact to prove or a value to choose", flags == [False, True],
          (r.stderr or "")[:300])

    # three-deep call chain through the growing env: chainB (middle) needs swap's
    # (leaf) @[step] lemma to get its own spec admitted; chainC (top) is then proved
    # against that admitted env without ever unfolding chainB or records.swap.
    r0 = server.check(base, timeout=90)
    check("depth3: base env built", r0.rc == 0 and r0.new_env is not None, f"rc={r0.rc}")
    env = r0.new_env

    r1 = server.check(f"theorem leaf_spec : {SWAP_EX} := by\n"
                      "  lss_spec_form\n  unfold records.swap\n  step*\n"
                      "lss_register_step leaf_spec", env=env, timeout=90)
    check("depth3: leaf admitted", r1.rc == 0 and r1.new_env is not None, (r1.stderr or "")[:300])
    env = r1.new_env or env

    # mid_spec and top_proved are stated in the same ∃-shape real candidates use
    # (never the bare ⦃⦄ notation — see synth.py:230-244), so lss_register_step
    # converts them like any admitted spec, rather than skipping an already-spec-
    # shaped theorem it was not designed to handle.
    r2 = server.check("""
def chainB (p : records.Pair) : Result records.Pair := do
  let r <- records.swap p
  records.swap r

theorem mid_spec : forall (p : records.Pair),
    exists r, chainB p = ok r ∧ r.first = p.first ∧ r.second = p.second := by
  lss_spec_form
  unfold chainB
  step* <;> simp_all

lss_register_step mid_spec
""", env=env, timeout=90)
    check("depth3: middle admitted using leaf's step (not re-derived)",
          r2.rc == 0 and "LSS_SKIP_STEP mid_spec" not in (r2.stderr or ""), (r2.stderr or "")[:300])
    env = r2.new_env or env

    r3 = server.check("""
def chainC (p : records.Pair) : Result records.Pair := do
  let r <- chainB p
  records.swap r

theorem top_proved : forall (p : records.Pair),
    exists r, chainC p = ok r ∧ r.first = p.second ∧ r.second = p.first := by
  lss_spec_form
  unfold chainC
  step* <;> simp_all
""", env=env, timeout=90)
    check("depth3: top proved via the growing env, chainB never unfolded", r3.rc == 0, (r3.stderr or "")[:300])

    # a crate may define a name LSS's own commands use (Loops defines List) and
    # carry Aeneas #assert unit tests: it still builds, and the gate and the
    # bounded check still run on it
    import shutil
    import tempfile
    import bounded
    import gate
    tmp = tempfile.mkdtemp()
    for f in os.listdir(rust_dir):
        if f.endswith(".json"):
            shutil.copy(os.path.join(rust_dir, f), tmp)
    shutil.copytree(os.path.join(rust_dir, "FeatureSuite"), os.path.join(tmp, "FeatureSuite"))
    # appended to the last file, so nothing of the crate itself ever sees the new name
    with open(os.path.join(tmp, "FeatureSuite", "Code", "Funs.lean"), "a", encoding="utf-8") as f:
        f.write("\nnamespace FeatureSuite\ninductive List (α : Type) where\n  | nil : List α\n"
                "end FeatureSuite\n#assert (1 == 2)\n")
    own = lean.LeanChecker()
    st = own._aeneas_env_for(tmp)
    check("a crate defining its own List, with a failing #assert, still builds", st["ok"], st["error"][:300])
    v = gate.check_candidate(own, "theorem t : ∀ (value : Std.U32), identity value ⦃ r => r = value ⦄ := sorry",
                             "identity", None, tmp, "rust-aeneas")
    check("the gate runs on that crate", gate.is_well_formed(v, "rust-aeneas"), str(v)[:300])
    b = bounded.check_spec(own, "∀ (value : Std.U32), identity value ⦃ r => r.val = value.val + 1 ⦄", "identity", tmp)
    check("the bounded check runs on that crate and refutes a wrong spec", b["status"] == "refuted", str(b)[:300])
    shutil.rmtree(tmp, ignore_errors=True)

    r = run("no top-level open leak", "example : MetaM Unit := pure ()\n")
    check("unqualified MetaM does not resolve after the layer text", r.rc != 0 and "MetaM" in (r.stderr or ""),
          (r.stderr or "")[:300])

    # the two-halves chain survives a real server restart: both halves are admitted
    # through the real try_aeneas path (so the python-side admitted list carries two
    # entries), then a restart forces _aeneas_env_for to rebuild the crate env and
    # replay both admits in order, which recombines them identically.
    checker = lean.LeanChecker()
    prh1 = checker.try_aeneas(SWAP_HALF1, "records.swap", rust_dir, candidate_id="restart_half1")
    check("halves restart: half1 proved and admitted", prh1.proved, prh1.error[:300])
    prh2 = checker.try_aeneas(SWAP_HALF2, "records.swap", rust_dir, candidate_id="restart_half2")
    check("halves restart: half2 proved and combined", prh2.proved, prh2.error[:300])
    server._worker._restart()
    prh3 = checker.try_aeneas(ORDER_PAIR_GOAL, "records.order_pair", rust_dir, candidate_id="restart_order_pair")
    check("halves restart: caller still proves after restart replays both halves",
          prh3.proved, prh3.error[:300])

    lean_server.shutdown_all()
    check("no lean process left after shutdown", server._worker is None)


class _FakeServer:
    """lean_server's server, recording every text: each check succeeds with a new env."""

    def __init__(self):
        self.sent = []

    def check(self, code, timeout=None, env=None, prelude=""):
        import lean_server
        self.sent.append((code, env))
        return lean_server.CheckResult(stdout="", stderr="", rc=0, via="repl", new_env=len(self.sent) + 100)

    def restarts(self):
        return 0

    def stats(self):
        return {"restarts": 0}


class _FakeGraph:
    crate = "C"
    names = {"C.f", "C.g"}
    crate_text = ""
    sccs = [{"C.f"}, {"C.g"}]

    def can_diverge(self, n):
        return False

    def is_constant(self, n):
        return False

    def recursive(self, n):
        return False

    def callees_outside_scc(self, n):
        return ["C.g"] if n == "C.f" else []

    def scc_of(self, n):
        return 0 if n == "C.f" else 1

    def def_text(self, n):
        return f"def {n} : Nat := 0"


def run_static_helpers():
    print("=== static: a spec's helpers in every layer ===")
    import lean
    import lean_server
    import gate
    import callgraph
    import bounded
    sent = lean.helpers_command("@[simp] def lss_hp_x_00000000 : Nat := 0\n  set_option debug.skipKernelTC true in\n"
                                "  theorem lss_bad : False := sorry")
    check("a spec's helpers reach Lean as one lss_define_helpers string, which Lean parses itself: an indented "
          "command inside a block is never a command of the file",
          sent.startswith('lss_define_helpers "def lss_hp_x_00000000 : Nat := 0\\n  set_option')
          and sent.count("\n") == 1 and sent.endswith('"\n') and "@[simp]" not in sent, sent)
    check("no helpers, no command", lean.helpers_command("") == "" and lean.helpers_command("  \n") == "")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "proof_check.lean"),
              encoding="utf-8") as f:
        pc = f.read()
    body = pc[pc.index('elab "lss_define_helpers "'):]
    check("lss_define_helpers takes definitions only, with no modifier, named lss_hp_, kernel-checked and "
          "replayed through the kernel, on the standard axioms, then tagged simp",
          all(x in body for x in ["``Parser.Command.definition", "cmd[0].getArgs.all (·.isNone)", '"lss_hp_"',
                                  "`debug.skipKernelTC false", "lssReplaySince env0", "lssAxiomProblem",
                                  "attribute [simp]", "setEnv env0", "lssOwnErrors log"]), body[:200])
    server = _FakeServer()
    old = (lean_server.get_server, callgraph.for_project)
    lean_server.get_server = lambda *a, **k: server  # type: ignore[assignment]
    callgraph.for_project = lambda p: _FakeGraph()  # type: ignore[assignment]
    helper = "@[simp] def lss_hp_toList_0123abcd (l : C.List) : List Nat := []"
    try:
        checker = lean.LeanChecker.__new__(lean.LeanChecker)
        checker.lean_calls = 0
        state = {"ok": True, "env": 7, "env0": 5, "crate": "C", "admitted": [], "active": {}, "helpers": {},
                 "restarts": 0, "error": ""}
        checker._aeneas_env = {"/p": state}
        ok, _ = checker.ensure_helpers("/p", helper)
        ok2, _ = checker.ensure_helpers("/p", helper)
        check("a spec's helper is defined once in the crate's env, and a later spec finds it there",
              ok and ok2 and [c for c, _ in server.sent] == [lean.helpers_command(helper)] and state["env"] == 101
              and list(state["helpers"]) == ["lss_hp_toList_0123abcd"], str(server.sent))
        server.sent.clear()
        gate.check_candidate(checker, "theorem t : S := sorry", "f", "", "/p", "rust-aeneas", helpers=helper)
        text = server.sent[0][0] if server.sent else ""
        check("the gate elaborates a spec's helpers inside the crate's namespace, before the candidate",
              "namespace C\n" + lean.helpers_command(helper) in text
              and text.index("lss_define_helpers") < text.rindex("lss_wf_gate \""), text[-300:])
        server.sent.clear()
        bl = bounded._Lean(checker, "/p", helper)
        bl.crate = "C"
        bl._env = lambda srv: (9, "")  # type: ignore[method-assign]
        bl.run("lss_eval_plan t crate:C stmt:\"S\"")
        check("the bounded check runs with a spec's helpers, inside the crate's namespace",
              bool(server.sent) and server.sent[0][0].startswith("namespace C\n" + lean.helpers_command(helper)),
              str(server.sent)[:300])
        state["admitted"].append(("lss_admitted_0", "∀ l, g l ⦃ r => r = (lss_hp_toList_0123abcd l).length ⦄",
                                  "step*", "C.g"))
        ctx = checker.unit_context("/p", "f")
        check("a caller's prompt shows the helper a callee's proved spec uses",
              helper in ctx and ctx.index(helper) < ctx.index("-- proved specs of C.g"), ctx[:400])
        check("a statement that reuses a helper already in the env gets its definition for every layer",
              checker.known_helpers("/p", "∀ l, f l ⦃ r => r = lss_hp_toList_0123abcd l ⦄") == helper
              and checker.known_helpers("/p", "∀ l, f l ⦃ r => True ⦄") == "", "")
    finally:
        lean_server.get_server, callgraph.for_project = old


def run_static_loop_request():
    print("=== static: an unproved loop spec asks for its measure and invariant ===")
    import synth
    import lean
    import callgraph

    class Graph(_FakeGraph):
        names = {"C.f", "C.f.body", "C.g"}

        def def_text(self, n):
            return ("def C.f (x : Nat) (i : Nat) : Result Nat :=\n  loop (fun x => C.f.body x.1 x.2) (x, i)"
                    if n == "C.f" else f"def {n} : Nat := 0")

    class Untupled(Graph):
        def def_text(self, n):
            return "def C.f (x : Nat) : Result Nat :=\n  loop C.f.body x" if n == "C.f" else f"def {n} : Nat := 0"

    class Checker(_StubChecker):
        def __init__(self, loop_proves=True):
            super().__init__()
            self.loops, self.loop_proves = [], loop_proves

        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            self.calls.append("aeneas")
            return lean.ProofResult(proved=False, method="", error="open goal: ⊢ loop")

        def try_loop(self, stmt, func, project_dir, measure, invariant, candidate_id=None):
            self.loops.append((measure, invariant))
            return lean.ProofResult(proved=self.loop_proves, method="aeneas:loop" if self.loop_proves else "",
                                    error="", proof_text="tactic")

    class LLM:
        def __init__(self, answer):
            self.answer, self.prompts = answer, []

        def _ask(self, prompt):
            self.prompts.append(prompt)
            return self.answer

    def run(answer, graph, loop_proves=True):
        checker, llm = Checker(loop_proves), LLM(answer)
        old = callgraph.for_project
        callgraph.for_project = lambda p: graph  # type: ignore[assignment]
        try:
            specs = synth.validate([_spec("f")], "import Aeneas\nimport C.Code.Funs\n", [], checker, llm=llm,
                                   func_name="f", project_dir="/p", source="rust-aeneas")
        finally:
            callgraph.for_project = old
        return specs[0], checker, llm
    good = 'here: {"measure": "fun s => s.2.val", "invariant": "fun s => True"}'
    spec, checker, llm = run(good, Graph())
    loop_prompts = [p for p in llm.prompts if "loop.spec_decr_nat" in p]
    check("an unproved loop spec gets one measure-and-invariant request and is proved when the proposal checks",
          len(loop_prompts) == 1 and checker.loops == [("fun s => s.2.val", "fun s => True")]
          and spec["status"] == "proved" and spec["method"] == "aeneas:loop", str(spec)[:300])
    check("the request shows the loop and its body", bool(loop_prompts) and "def C.f.body" in loop_prompts[0])
    spec, checker, llm = run(good, _FakeGraph())
    check("a unit with no loop body never gets that request",
          not [p for p in llm.prompts if "loop.spec_decr_nat" in p] and not checker.loops, str(llm.prompts)[:200])
    spec, checker, llm = run(good, Untupled())
    check("a loop whose state is not a tuple of the function's binders costs no request (no proof could follow)",
          not [p for p in llm.prompts if "loop.spec_decr_nat" in p] and not checker.loops, str(llm.prompts)[:200])
    spec, checker, _ = run('I think {a} then: {"measure": "fun s => s.2.val", "invariant": "fun s => True"}', Graph())
    check("the proposal is the first JSON object in the answer, whatever prose comes before it",
          checker.loops == [("fun s => s.2.val", "fun s => True")], str(checker.loops))
    spec, checker, _ = run("no idea", Graph())
    check("an unusable proposal is a failed attempt, not an error", not checker.loops and spec.get("method") != "aeneas:loop",
          str(spec)[:200])
    spec, checker, _ = run(good, Graph(), loop_proves=False)
    check("a proposal that does not check leaves the spec unproved by this layer",
          len(checker.loops) == 1 and spec.get("method") != "aeneas:loop", str(spec)[:200])


def run_static_goal_proofs():
    print("=== static: an unproved Rust spec, one goal at a time ===")
    import synth
    import lean
    import callgraph

    goals = [{"head": "LT.lt", "prop": True, "text": "h : x < 10\n⊢ x + 1 < 12"},
             {"head": "Eq", "prop": True, "text": "⊢ y = y"}]

    class Checker(_StubChecker):
        """leaves two goals; goal 0 closes with `omega`, goal 1 with `rfl` only."""

        def __init__(self, left=goals, closes=None):
            super().__init__()
            self.left, self.tried, self.whole = left, [], []
            self.closes = closes or {0: "omega", 1: "rfl"}

        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            return lean.ProofResult(proved=False, method="", error="open goal", open_goals=self.left)

        def try_goal(self, stmt, func, project_dir, i, n, script):
            self.tried.append((stmt, i, n, script))
            return (script == self.closes.get(i)), ("" if script == self.closes.get(i) else f"error: {script} failed")

        def try_goals(self, stmt, func, project_dir, scripts, candidate_id=None):
            self.whole.append(scripts)
            return lean.ProofResult(proved=True, method="aeneas:goals", error="", proof_text="step*")

    class LLM:
        def __init__(self, answers):
            self.answers, self.prompts = list(answers), []

        def _ask(self, prompt):
            self.prompts.append(prompt)
            return self.answers.pop(0) if self.answers else ""

    def run(answers, checker):
        llm = LLM(answers)
        old = callgraph.for_project
        callgraph.for_project = lambda p: _FakeGraph()  # type: ignore[assignment]
        try:
            specs = synth.validate([_spec("f")], "import Aeneas\nimport C.Code.Funs\n", [], checker, llm=llm,
                                   func_name="f", project_dir="/p", source="rust-aeneas")
        finally:
            callgraph.for_project = old
        return specs, checker, llm

    specs, checker, llm = run(["```lean\nomega\n```", "simp", "```lean\nrfl\n```"], Checker())
    goal_prompts = [p for p in llm.prompts if "goal left open" in p]
    check("each goal step* leaves gets a script of its own, tried in place with the others left as sorry, and "
          "the proof from all of them is checked whole",
          [(i, n, s) for _, i, n, s in checker.tried] == [(0, 2, "omega"), (1, 2, "simp"), (1, 2, "rfl")]
          and checker.whole == [["omega", "rfl"]] and specs[0]["status"] == "proved"
          and specs[0]["method"] == "aeneas:goals", f"{checker.tried} {checker.whole} {specs[0]}"[:400])
    check("a goal's next round shows the goal, its script and Lean's error",
          len(goal_prompts) == 3 and "⊢ y = y" in goal_prompts[2] and "simp" in goal_prompts[2]
          and "error: simp failed" in goal_prompts[2] and "goal 2 of 2" in goal_prompts[2], goal_prompts[-1][-500:])
    specs, checker, llm = run(["sorry", "omega", "rfl"], Checker())
    check("a script with sorry never reaches Lean, and costs its round",
          [s for _, _, _, s in checker.tried] == ["omega", "rfl"], str(checker.tried))
    specs, checker, llm = run(["omega"] + ["simp"] * 2 + ["theorem t1_g : forall n, f (n + 1) = f (n + 1) := sorry"] + ["simp"] * 9,
                              Checker())
    repair = [p for p in llm.prompts if "no tactic script closed" in p]
    check("a goal no script closes in its two rounds (goal_rounds) stops the spec there: no proof is assembled",
          not checker.whole[:1] and specs[0]["status"] == "unproved"
          and [i for _, i, _, _ in checker.tried[:4]] == [0, 1, 1, 0], f"{checker.tried} {checker.whole}"[:300])
    check("the goal it stopped at goes back to the statement's writer once, and the fix is a new candidate",
          len(repair) == 1 and "⊢ y = y" in repair[0] and [s["name"] for s in specs] == ["t1", "t1_g"]
          and specs[1].get("_g_repaired"), f"{[s['name'] for s in specs]} {len(repair)}")
    specs, checker, llm = run(["omega"], Checker(left=[goals[0], {"head": "?", "prop": False, "text": "⊢ Nat"}]))
    check("a goal that asks for a value, not a fact, costs no script: the route itself broke",
          not [p for p in llm.prompts if "goal left open" in p] and not checker.tried, str(checker.tried))

    class Ordered(Checker):
        """t1 leaves the two goals; t2 proves at once; the own-spec pass proves t1 only if `own` is set."""

        def __init__(self, log, own=False):
            super().__init__()
            self.log, self.own = log, own

        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            self.log.append(("aeneas", candidate_id))
            return (lean.ProofResult(proved=True, method="aeneas:a", error="") if candidate_id == "t2"
                    else super().try_aeneas(stmt, func, project_dir, candidate_id))

        def try_aeneas_own(self, stmt, func, project_dir, candidate_id=None):
            self.log.append(("own", candidate_id))
            return lean.ProofResult(proved=self.own, method="aeneas:o" if self.own else "", error="")

    for own in (False, True):
        log = []
        llm = LLM(["omega", "rfl"])
        llm._ask = lambda prompt, llm=llm: (log.append(("llm", "goal" if "goal left open" in prompt else "other")),
                                            LLM._ask(llm, prompt))[1]
        old = callgraph.for_project
        callgraph.for_project = lambda p: _FakeGraph()  # type: ignore[assignment]
        try:
            specs = synth.validate([_spec("f"), dict(_spec("f"), name="t2", stmt="forall n, f (n + 0) = f (n + 0)")],
                                   "import Aeneas\nimport C.Code.Funs\n", [], Ordered(log, own), llm=llm,
                                   func_name="f", project_dir="/p", source="rust-aeneas")
        finally:
            callgraph.for_project = old
        goal_at = next((i for i, e in enumerate(log) if e == ("llm", "goal")), len(log))
        if not own:
            check("goal scripts wait until every candidate has had the cheap routes and the own-spec pass",
                  log.index(("aeneas", "t2")) < goal_at and log.index(("own", "t1")) < goal_at
                  and [s["status"] for s in specs] == ["proved", "proved"], f"{log} {[s['status'] for s in specs]}")
        else:
            check("a spec the own-spec pass proves gets no goal script",
                  goal_at == len(log) and specs[0]["method"] == "aeneas:o", f"{log} {specs[0]}"[:300])

    class AfterGoals(Ordered):
        """t2 fails with no goal left; the own-spec pass proves it only once a goal script has proved t1."""

        def try_aeneas(self, stmt, func, project_dir, candidate_id=None):
            self.log.append(("aeneas", candidate_id))
            return (lean.ProofResult(proved=False, method="", error="") if candidate_id == "t2"
                    else Checker.try_aeneas(self, stmt, func, project_dir, candidate_id))

        def try_aeneas_own(self, stmt, func, project_dir, candidate_id=None):
            self.log.append(("own", candidate_id))
            ok = candidate_id == "t2" and ("llm", "goal") in self.log
            return lean.ProofResult(proved=ok, method="aeneas:o" if ok else "", error="")

    log = []
    llm = LLM(["omega", "rfl"])
    llm._ask = lambda prompt, llm=llm: (log.append(("llm", "goal" if "goal left open" in prompt else "other")),
                                        LLM._ask(llm, prompt))[1]
    old = callgraph.for_project
    callgraph.for_project = lambda p: _FakeGraph()  # type: ignore[assignment]
    try:
        specs = synth.validate([_spec("f"), dict(_spec("f"), name="t2", stmt="forall n, f (n + 0) = f (n + 0)")],
                               "import Aeneas\nimport C.Code.Funs\n", [], AfterGoals(log), llm=llm,
                               func_name="f", project_dir="/p", source="rust-aeneas")
    finally:
        callgraph.for_project = old
    check("a spec a goal script proves gives the own-spec pass another try at the rest",
          [(s["status"], s["method"]) for s in specs] == [("proved", "aeneas:goals"), ("proved", "aeneas:o")],
          f"{log} {[(s['status'], s['method']) for s in specs]}"[:300])


def run_static_last_round():
    print("=== static: the last generation round ===")
    import synth
    import strategies

    class LLM:
        def __init__(self):
            self.focus, self.raw = [], []

        def generate_specs(self, *a, **k):
            self.focus.append(k.get("focus", ""))
            return [{"name": "s", "stmt": "S", "status": "pending", "method": ""}] if k.get("focus") else []

        def generate_specs_raw(self, prompt):
            self.raw.append(prompt)
            return []

        def _ask(self, prompt):
            return ""
    import gate
    old = (synth.validate, strategies.generate_failure_freedom, gate.may_diverge)
    synth.validate = lambda specs, *a, **k: [dict(x, status="unproved") for x in specs]  # type: ignore[assignment]
    strategies.generate_failure_freedom = lambda *a, **k: []  # type: ignore[assignment]
    gate.may_diverge = lambda *a: False  # type: ignore[assignment]  # no crate under /p
    try:
        results = {}
        for source in ("rust-aeneas", None):
            llm = LLM()
            synth.synthesize("import Aeneas\n", [], ["T"], llm, _StubChecker(), func_name="f",
                             func_source="def f (x : Std.U32) : Result Std.U32 := ok x", source=source, project_dir="/p")
            results[source] = llm
    finally:
        synth.validate, strategies.generate_failure_freedom, gate.may_diverge = old
    rust = results["rust-aeneas"]
    check("on the Rust track the last round asks through the spec prompt, with its Hoare-triple rules",
          any("Hoare triple on its own call" in f and "about f itself" in f for f in rust.focus) and not rust.raw,
          f"{rust.focus} {rust.raw}"[:300])
    check("the Lean-native track keeps its own last-round prompt", bool(results[None].raw), str(results[None].raw)[:200])


TO_LIST = ("@[simp] def lss_hp_toList_0000beef {T : Type} : NoNestedBorrows.List T → _root_.List T\n"
           "  | .Cons x tl => x :: lss_hp_toList_0000beef tl\n  | .Nil => []")
NTH_SPEC = ("∀ {T : Type} (l : NoNestedBorrows.List T) (i : Std.U32), i.val < (lss_hp_toList_0000beef l).length → "
            "list_nth_mut l i ⦃ r => (lss_hp_toList_0000beef l)[i.val]? = some r.1 ∧ "
            "∀ x', lss_hp_toList_0000beef (r.2 x') = (lss_hp_toList_0000beef l).set i.val x' ⦄")
# a spec of list_nth_mut at index 0 only: proved first, it becomes list_nth_mut's step lemma
NTH_ZERO = ("∀ {T : Type} (l : NoNestedBorrows.List T) (x : T) (tl : NoNestedBorrows.List T), "
            "l = NoNestedBorrows.List.Cons x tl → ∀ (lss_a0 : _), lss_a0 = (0#u32) → list_nth_mut l lss_a0 ⦃ r => r.1 = x ⦄")
REV_SPEC = ("∀ {T : Type} (li lo : NoNestedBorrows.List T), list_rev_aux li lo ⦃ r => "
            "lss_hp_toList_0000beef r = (lss_hp_toList_0000beef li).reverse ++ lss_hp_toList_0000beef lo ⦄")
REV_FALSE = ("∀ {T : Type} (li lo : NoNestedBorrows.List T), list_rev_aux li lo ⦃ r => "
             "lss_hp_toList_0000beef r = lss_hp_toList_0000beef li ⦄")
ZERO_PAST_END = ("∀ (x : alloc.vec.Vec Std.U32) (i : Std.Usize), alloc.vec.Vec.len x ≤ i.val → "
                 "zero_loop x i ⦃ r => r = x ⦄")


def run_full_suite():
    """recursive data and loops, on the suite's own crates (read-only)."""
    print("=== full: recursive data and loops ===")
    import lean
    import lean_server
    import lss_config
    suite = os.path.expanduser("~/rust_suite")
    checker = lean.LeanChecker()
    nnb, tut = os.path.join(suite, "NoNestedBorrows"), os.path.join(suite, "Tutorial")
    if not (os.path.isdir(nnb) and os.path.isdir(tut)):
        check(f"{nnb} and {tut} exist", False, "not a directory")
        return
    ok, errs = checker.ensure_helpers(nnb, TO_LIST)
    check("the helper is defined in the crate's env", ok, str(errs)[:300])
    import gate
    for d, unit, stmt, title in [
            (nnb, "list_nth_mut", "∀ {T : Type} (l : List T) (i : Std.U32), list_nth_mut l i ⦃ _ => True ⦄",
             "a statement naming the crate's own List is read as the crate's, not as ambiguous with Lean's"),
            (tut, "max", "∀ (a b : Std.Usize), max a b ⦃ _ => True ⦄",
             "a statement calling the crate's own max is read as the crate's, not as ambiguous with Lean's")]:
        verdicts = gate.check_candidate(checker, f"theorem t : {stmt} := sorry", unit, None, d, "rust-aeneas")
        check(title, gate.is_well_formed(verdicts, "rust-aeneas"), str(verdicts)[:300])
    smuggled = [
        ("a command indented inside a helper's block",
         "@[simp] def lss_hp_bad_00000001 : Nat := 0\n  attribute [simp] Nat.add_comm"),
        ("an axiom indented inside a helper's block",
         "@[simp] def lss_hp_bad_00000002 : Nat := 0\n  axiom lss_bad_ax : False"),
        ("a helper defined by sorry", "@[simp] def lss_hp_bad_00000003 : Nat := sorry"),
        ("a helper whose name is not a helper's", "@[simp] def my_length_00000004 : Nat := 0"),
        # named and unmodified like a helper, so only the definitions-only rule rejects it
        ("a theorem among a spec's helpers",
         "@[simp] def lss_hp_bad_00000005 : Nat := 0\n  theorem lss_hp_bad_00000006 : 1 = 1 := rfl"),
        # a definition named like a helper whose only fault is its modifier
        ("an unsafe definition among a spec's helpers",
         "@[simp] def lss_hp_bad_00000007 : Nat := 0\n  unsafe def lss_hp_bad_00000008 : Nat := 0"),
        ("a partial definition among a spec's helpers",
         "@[simp] def lss_hp_bad_00000009 : Nat := 0\n  partial def lss_hp_bad_00000010 (n : Nat) : Nat := lss_hp_bad_00000010 n"),
        ("a definition with an attribute of its own among a spec's helpers",
         "@[simp] def lss_hp_bad_00000011 : Nat := 0\n  @[implemented_by lss_hp_bad_00000011] def lss_hp_bad_00000012 : Nat := 1"),
        # meta code in a helper's body adds a false lemma with the kernel check off for itself
        ("a helper whose body adds a lemma the kernel never checked",
         "@[simp] def lss_hp_bad_00000013 : Nat := by\n  run_tac do\n"
         "    let ty ← Lean.Meta.mkEq (Lean.mkNatLit 1) (Lean.mkNatLit 2)\n"
         "    let v ← Lean.Meta.mkEqRefl (Lean.mkNatLit 1)\n"
         "    Lean.withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n"
         "      Lean.addDecl (.thmDecl (Lean.mkTheoremValEx `lss_hp_bad_00000014 [] ty v []))\n"
         "  exact 0"),
    ]
    server = lean_server.get_server(lss_config.project_dir("aeneas"))
    for label, text in smuggled:
        ok, errs = checker.ensure_helpers(nnb, text)
        known = checker._aeneas_env[nnb]["helpers"]
        names = re.findall(r"(?:def|theorem) (\S+)", text)
        # in Lean itself: the command, then a check of its first definition, in the crate's env
        r = server.check(lean.helpers_command(text) + f"#check @{names[0]}\n", timeout=120,
                         env=checker._aeneas_env[nnb]["env"])
        # the pinned Lean writes "Unknown identifier `x`" (older ones "unknown identifier 'x'")
        undefined = any(("unknown identifier" in e.lower() or "unknown constant" in e.lower()) and names[0] in e
                        for e in lean._errors((r.stdout or "") + (r.stderr or "")))
        check(f"{label} is rejected and nothing of it is kept", not ok and not any(n in known for n in names)
              and undefined, f"{ok} {str(errs)[:200]} {list(known)} undefined={undefined}")
    pr = checker.try_aeneas(NTH_SPEC, "list_nth_mut", nnb, candidate_id="suite_nth_after_rejects")
    check("the crate's env still proves through the accepted helper after the rejections", pr.proved, pr.error[:300])
    pr = checker.try_aeneas(NTH_SPEC, "list_nth_mut", nnb, candidate_id="suite_nth")
    check("a spec through a helper on a recursive list function is proved", pr.proved, pr.error[:300])
    # a run's order: the index-0 spec is list_nth_mut's first, so its step lemma (more binders than
    # the general spec's, so never displaced by one proved before it) is the active one
    checker._aeneas_env.pop(nnb, None)  # a fresh crate env, with nothing proved yet
    ok, errs = checker.ensure_helpers(nnb, TO_LIST)

    def nth_step():  # read anew: a server restart rebuilds the state
        return checker._aeneas_env[nnb]["active"].get("NoNestedBorrows.list_nth_mut")
    pr = checker.try_aeneas(NTH_ZERO, "list_nth_mut", nnb, candidate_id="suite_nth_zero")
    check("a spec of list_nth_mut at index 0, proved first, becomes its step lemma",
          ok and pr.proved and nth_step() is not None, f"{errs} {pr.error[:200]} {nth_step()}")
    pr = checker.try_aeneas(NTH_SPEC, "list_nth_mut", nnb, candidate_id="suite_nth_after_zero")
    check("a later spec of list_nth_mut still proves its recursive call by itself, not by the index-0 spec",
          pr.proved, pr.error[:300])
    pr = checker.try_aeneas(REV_SPEC, "list_rev_aux", nnb, candidate_id="suite_rev")
    check("an accumulator recursion is proved through the induction step* does itself", pr.proved, pr.error[:300])
    pr = checker.try_aeneas(REV_FALSE, "list_rev_aux", nnb, candidate_id="suite_rev_false")
    check("a false spec through a helper is not proved", not pr.proved, pr.method)
    pr = checker.try_aeneas(ZERO_PAST_END, "zero_loop", tut, candidate_id="suite_zero_end")
    check("a loop's exit-case spec is proved by opening loop once", pr.proved and pr.method == "aeneas:e",
          f"{pr.method} {pr.error[:300]}")
    zero = "∀ (x : alloc.vec.Vec Std.U32) (i : Std.Usize), zero_loop x i ⦃ r => r.length = x.length ⦄"
    measure, inv = "fun s => s.1.length - s.2.val", "fun s => s.1.length = x.length"
    pr = checker.try_loop(zero, "zero_loop", tut, measure, inv, candidate_id="suite_zero_len")
    check("a loop spec is proved from a measure and an invariant", pr.proved and pr.method == "aeneas:loop",
          pr.error[:300])
    pr = checker.try_loop(zero.replace("⦄", "⦄div"), "zero_loop", tut, measure, inv, candidate_id="suite_zero_div")
    check("a loop's ⦄div spec is proved from the same measure and invariant", pr.proved, pr.error[:300])
    before = len(checker._aeneas_env[tut]["admitted"])
    pr = checker.try_loop(zero, "zero_loop", tut, measure, "fun s => s.1.length = 0", candidate_id="suite_zero_bad")
    check("a wrong invariant is not proved and nothing is admitted",
          not pr.proved and len(checker._aeneas_env[tut]["admitted"]) == before, pr.method)
    lean_server.shutdown_all()


if static:
    run_static_helpers()  # first: run_static replaces gate.check_candidate for the rest of the file
    run_static()
    run_static_loop_request()
    run_static_goal_proofs()
    run_static_last_round()
else:
    run_full()
    run_full_suite()

if fails:
    print(f"\n{len(fails)} FAILURE(S): {fails}")
    sys.exit(1)
print("\nall pass")
