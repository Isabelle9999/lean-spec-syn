-- sent through the lean server as text, appended after the crate text (built the
-- way callgraph.py builds it: import Aeneas + the crate's Code/*.lean files,
-- callees-first) and proof_check.lean, before the per-candidate attempts. not a
-- lake target. proof verdicts come from proof_check.lean's lss_check_proof.
-- needs Aeneas's step infra (`step`, `@[step]`) and Aeneas.Std.WP (spec, dspec,
-- spec_imp_exists, dspec_imp_forall), both already in scope via import Aeneas.
-- no top-level open: this text stays in scope for every later candidate theorem,
-- so an open here would make a crate type named e.g. State or Config ambiguous
-- with Lean's own. each declaration opens only what it needs, scoped to itself.

-- a mask bounds what it masks: x &&& y is at most x and at most y (Nat.and_le_right).
-- stated on Nat, not on UScalar: scalar_tac's first simp turns (x &&& y).val into
-- x.val &&& y.val (UScalar.val_and is a scalar_tac_simps lemma) before it saturates,
-- so a rule whose pattern is a UScalar &&& never fires. Aeneas states its own
-- saturation rules on Nat for the same reason (mod_lt on x % y, lt_mul_lt_le on x * y,
-- Tactic/Solver/ScalarTac/Lemmas.lean). a masked value's bound then reaches an
-- overflow check: SymCrypt's mont_mul takes `inv = i2 &&& RMASK` (RMASK = 65535) into
-- `inv * Q`, and every attempt on the pilot stopped at `↑inv * ↑Q ≤ U32.max`
@[scalar_tac x &&& y]
theorem lss_and_le_right (x y : Nat) : x &&& y ≤ y := Nat.and_le_right

@[scalar_tac x &&& y]
theorem lss_and_le_left (x y : Nat) : x &&& y ≤ x := by
  rw [Nat.land_comm]; exact Nat.and_le_right

-- the value of Rust's byte conversions, from_le_bytes and to_le_bytes. Aeneas states
-- them on bits only (Data/BitVec.lean: fromLEBytes_getElem!, getElem!_toLEBytes,
-- fromLEBytes_toLEBytes), so a spec about a number read from or written to bytes
-- (SymCrypt's load_u16_le: `↑r = ↑pb_src[off]! + 256 * ↑pb_src[off + 1]!`) had no fact
-- to close with. these are those facts on values, proved by the kernel alone (no
-- bv_decide, no native_decide) from Aeneas's bit lemmas and Lean's own Nat lemmas, and
-- marked as Aeneas marks its value lemmas, @[simp, scalar_tac_simps]. U128's 16-byte
-- case split runs past Lean's time limit, so U128 is left out.

-- the little-endian value of a byte list
def lss_le_value : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * lss_le_value l

-- BitVec.fromLEBytes (b :: l) puts b in the low byte and the rest above it: the two do
-- not overlap, so their `|||` is their sum (Nat.shiftLeft_add_eq_or_of_lt)
theorem lss_fromLEBytes_toNat : ∀ (l : List (BitVec 8)), (BitVec.fromLEBytes l).toNat = lss_le_value l
  | [] => by simp [BitVec.fromLEBytes, lss_le_value]
  | b :: l => by
    have ih := lss_fromLEBytes_toNat l
    have hr : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hlen : 8 * (b :: l).length = 8 * l.length + 8 := by simp; omega
    have h1 : b.toNat < 2 ^ (8 * (b :: l).length) :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * (b :: l).length) :=
      Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : (BitVec.fromLEBytes l).toNat * 2 ^ 8 < 2 ^ (8 * (b :: l).length) := by
      rw [hlen, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hr (by decide)
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h3]
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, ih, lss_le_value]
    ring

-- from_le_bytes on an array of 2, 4 or 8 bytes, byte by byte. `unfold`, not `simp`, opens
-- UScalar.val: simp loops between UScalar.val and UScalar.bv_toNat
open Aeneas.Std in
@[simp, scalar_tac_simps]
theorem lss_U16_from_le_bytes_val (a : Array U8 2#usize) :
    (core.num.U16.from_le_bytes a).val = a.val[0]!.val + 256 * a.val[1]!.val := by
  obtain ⟨l, hl⟩ := a
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, l⟩⟩⟩ <;> simp at hl
  unfold core.num.U16.from_le_bytes UScalar.val
  simp only [BitVec.toNat_cast, lss_fromLEBytes_toNat]
  simp [lss_le_value]
  try ring

open Aeneas.Std in
@[simp, scalar_tac_simps]
theorem lss_U32_from_le_bytes_val (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = a.val[0]!.val + 256 * a.val[1]!.val + 65536 * a.val[2]!.val + 16777216 * a.val[3]!.val := by
  obtain ⟨l, hl⟩ := a
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l⟩⟩⟩⟩⟩ <;> simp at hl
  unfold core.num.U32.from_le_bytes UScalar.val
  simp only [BitVec.toNat_cast, lss_fromLEBytes_toNat]
  simp [lss_le_value]
  try ring

open Aeneas.Std in
@[simp, scalar_tac_simps]
theorem lss_U64_from_le_bytes_val (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = a.val[0]!.val + 256 * a.val[1]!.val + 65536 * a.val[2]!.val + 16777216 * a.val[3]!.val + 4294967296 * a.val[4]!.val + 1099511627776 * a.val[5]!.val + 281474976710656 * a.val[6]!.val + 72057594037927936 * a.val[7]!.val := by
  obtain ⟨l, hl⟩ := a
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  unfold core.num.U64.from_le_bytes UScalar.val
  simp only [BitVec.toNat_cast, lss_fromLEBytes_toNat]
  simp [lss_le_value]
  try ring

-- byte i of b.toLEBytes, as a number: bit j of it is bit 8 * i + j of b
-- (BitVec.getElem!_toLEBytes), and nothing from bit 8 up
theorem lss_toLEBytes_getElem!_toNat {w : Nat} (b : BitVec w) (i : Nat) :
    (b.toLEBytes[i]!).toNat = b.toNat / 2 ^ (8 * i) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · have h := BitVec.getElem!_toLEBytes b i j hj
    simp only [BitVec.getElem!_eq_testBit_toNat] at h
    rw [h, show j + 8 * i = 8 * i + j by omega]
    simp [hj]
  · have hlt : (b.toLEBytes[i]!).toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le (b.toLEBytes[i]!).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hj]

-- byte i of to_le_bytes x, in the form Aeneas's to_le_bytes spec gives it
-- (Std/Scalar/CoreConvertNum.lean: `y.val = x.bv.toLEBytes.map UScalar.mk`)
open Aeneas.Std in
@[simp, scalar_tac_simps]
theorem lss_to_le_bytes_getElem!_val {ty : UScalarTy} (x : UScalar ty) (i : Nat) (hi : i < x.bv.toLEBytes.length) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i]!).val = x.val / 2 ^ (8 * i) % 256 := by
  have h := lss_toLEBytes_getElem!_toNat x.bv i
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some] at h ⊢
  exact h

-- spec m (· = e) -> m = ok e : turns an equation goal into spec form for lss_spec_form.
theorem lss_spec_eq {a} {m : Aeneas.Std.Result a} {e : a}
    (h : Aeneas.Std.WP.spec m (· = e)) : m = Aeneas.Std.Result.ok e := by
  obtain ⟨y, hy, rfl⟩ := Aeneas.Std.WP.spec_imp_exists h
  exact hy

-- m = ok e -> spec m (· = e) : the reverse, for lss_register_step on equation specs.
theorem lss_eq_imp_spec {a} {m : Aeneas.Std.Result a} {e : a}
    (h : m = Aeneas.Std.Result.ok e) : Aeneas.Std.WP.spec m (· = e) :=
  Aeneas.Std.WP.exists_imp_spec ⟨e, h, rfl⟩

-- spec m (fun _ => True) -> ∃ y, m = ok y : the `∃ r, f x = ok r` shape (no `∧ P`),
-- the prompt template's own example.
theorem lss_spec_ex_true {a} {m : Aeneas.Std.Result a}
    (h : Aeneas.Std.WP.spec m (fun _ => True)) : ∃ y, m = Aeneas.Std.Result.ok y := by
  obtain ⟨y, hy, _⟩ := Aeneas.Std.WP.spec_imp_exists h
  exact ⟨y, hy⟩

-- the reverse, for lss_register_step on that shape.
theorem lss_ex_true_imp_spec {a} {m : Aeneas.Std.Result a}
    (h : ∃ y, m = Aeneas.Std.Result.ok y) : Aeneas.Std.WP.spec m (fun _ => True) :=
  Aeneas.Std.WP.exists_imp_spec (h.imp fun _ hy => ⟨hy, trivial⟩)

-- turn a candidate's own goal (∃/equation/∀-then-eq-arrow, under any number of
-- leading ∀ binders) into spec form, so `unfold f; step*` can run on it next.
-- `refine` (not `apply`): apply peels leading pi binders off a lemma's conclusion
-- until something unifies, and dspec_imp_forall's conclusion is itself a pi, so a
-- blind `apply` unifies against any goal by solving its predicate as a constant
-- function — refine does one direct match against the goal, so a mismatched shape
-- just fails and `first` moves on.
macro "lss_spec_form" : tactic =>
  `(tactic| repeat (first
      | refine Aeneas.Std.WP.spec_imp_exists ?_
      | refine lss_spec_eq ?_
      | refine lss_spec_ex_true ?_
      | refine Aeneas.Std.WP.dspec_imp_forall ?_
      | intro _))

-- which converter turns a proved theorem's core (after its leading ∀s) into spec
-- form; none for anything else, in particular the ∀ y, f x = ok y -> P shape, which
-- has no spec-form reverse lemma in WP.lean.
open Lean in
def lssConverterFor (core : Expr) : Option Name :=
  if core.isAppOfArity ``Exists 2 then
    match core.getArg! 1 with
    | .lam _ _ body _ => if body.isAppOfArity ``And 2
                          then some ``Aeneas.Std.WP.exists_imp_spec
                          else some ``lss_ex_true_imp_spec
    | _ => some ``Aeneas.Std.WP.exists_imp_spec
  else if core.isAppOfArity ``Eq 3 then some ``lss_eq_imp_spec
  else none

-- spec m p -> spec m q -> spec m (p ∧ q) : combines two specs proved for the same
-- call, used by lss_register_step to keep one AND-combined @[step] lemma per call
-- instead of letting a weaker later spec silently starve a stronger earlier one.
theorem lss_spec_and {a} {m : Aeneas.Std.Result a} {p q : a → Prop}
    (hp : Aeneas.Std.WP.spec m p) (hq : Aeneas.Std.WP.spec m q) :
    Aeneas.Std.WP.spec m (fun r => p r ∧ q r) := by
  obtain ⟨y, hy, hpy⟩ := Aeneas.Std.WP.spec_imp_exists hp
  obtain ⟨y', hy', hqy⟩ := Aeneas.Std.WP.spec_imp_exists hq
  rw [hy] at hy'
  simp only [Aeneas.Std.Result.ok.injEq] at hy'
  exact Aeneas.Std.WP.exists_imp_spec ⟨y, hy, hpy, hy' ▸ hqy⟩

-- H1 → spec m p and H2 → spec m q give H1 ∨ H2 → spec m (fun r => (H1 → p r) ∧ (H2 → q r)):
-- a call has one result, so under either hypothesis it is the result both specs describe
-- (Hoare logic's conjunction, disjunction and consequence rules). lss_register_step merges
-- two specs of a call whose hypotheses differ through it
theorem lss_spec_or {a} {m : Aeneas.Std.Result a} {H1 H2 : Prop} {p q : a → Prop}
    (h1 : H1 → Aeneas.Std.WP.spec m p) (h2 : H2 → Aeneas.Std.WP.spec m q) (h : H1 ∨ H2) :
    Aeneas.Std.WP.spec m (fun r => (H1 → p r) ∧ (H2 → q r)) := by
  have hy : ∃ y, m = Aeneas.Std.Result.ok y := by
    rcases h with k | k
    · obtain ⟨y, hy, _⟩ := Aeneas.Std.WP.spec_imp_exists (h1 k)
      exact ⟨y, hy⟩
    · obtain ⟨y, hy, _⟩ := Aeneas.Std.WP.spec_imp_exists (h2 k)
      exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hy
  refine Aeneas.Std.WP.exists_imp_spec ⟨y, hy, ?_⟩
  refine ⟨?_, ?_⟩
  · intro k
    obtain ⟨y', hy', hp⟩ := Aeneas.Std.WP.spec_imp_exists (h1 k)
    rw [hy] at hy'
    simp only [Aeneas.Std.Result.ok.injEq] at hy'
    exact hy' ▸ hp
  · intro k
    obtain ⟨y', hy', hq⟩ := Aeneas.Std.WP.spec_imp_exists (h2 k)
    rw [hy] at hy'
    simp only [Aeneas.Std.Result.ok.injEq] at hy'
    exact hy' ▸ hq

-- a spec's Prop binders as one hypothesis `h₁ ∧ (h₂ ∧ (… ∧ True))`
open Lean in
def lssConj (ts : Array Expr) : Expr :=
  ts.foldr (fun t acc => mkAnd t acc) (mkConst ``True)

-- a proof of each conjunct of lssConj's hypothesis, from a proof `h` of it
open Lean Meta in
def lssProjs (h : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut cur := h
  for _ in [0:n] do
    out := out.push (← mkAppM ``And.left #[cur])
    cur ← mkAppM ``And.right #[cur]
  return out

-- the active lemma `old` and a new spec of the same call (`proof : spec m q` under the new
-- theorem's binders `fvars`), merged by lss_spec_or into `∀ args, H_old ∨ H_new →
-- spec m (fun r => (H_old → p r) ∧ (H_new → q r))`: args the new spec's binders that are not
-- Prop, each H a spec's Prop binders as one hypothesis (lssConj). returns (proof, type),
-- closed over args. throws when old's call does not unify with new's, or a binder of old
-- is neither fixed by the call nor a Prop
open Lean Meta in
def lssMergeSpecs (oldName : Name) (fvars : Array Expr) (proof : Expr) : MetaM (Expr × Expr) := do
  let newTy ← inferType proof
  let args ← fvars.filterM fun v => return !(← isProp (← inferType v))
  let hyps ← fvars.filterM fun v => return (← isProp (← inferType v))
  let fNew ← withLocalDeclD `h (lssConj (← hyps.mapM inferType)) fun h => do
    mkLambdaFVars #[h] (proof.replaceFVars hyps (← lssProjs h hyps.size))
  let oldCi ← getConstInfo oldName
  let (ms, _, oldCore) ← forallMetaTelescope oldCi.type
  unless oldCore.isAppOfArity ``Aeneas.Std.WP.spec 3 && newTy.isAppOfArity ``Aeneas.Std.WP.spec 3 do
    throwError "not two specs"
  unless ← isDefEq (oldCore.getArg! 1) (newTy.getArg! 1) do
    throwError "not the same call"
  let oldHyps ← ms.filterM fun mv => return !(← mv.mvarId!.isAssigned) && (← isProp (← inferType mv))
  let hOld := lssConj (← oldHyps.mapM fun mv => do instantiateMVars (← inferType mv))
  let fOld ← withLocalDeclD `h hOld fun h => do
    for (mv, p) in oldHyps.zip (← lssProjs h oldHyps.size) do
      mv.mvarId!.assign p
    let e ← instantiateMVars (mkAppN (mkConst oldName (oldCi.levelParams.map mkLevelParam)) ms)
    if e.hasExprMVar then throwError "a binder of the old spec the call does not fix"
    mkLambdaFVars #[h] e
  let merged ← mkAppM ``lss_spec_or #[fOld, fNew]
  let ty ← instantiateMVars (← inferType merged)
  return (← mkLambdaFVars args merged, ← mkForallFVars args ty)

-- register a proved theorem as a @[step] lemma, so later step* calls (for this
-- theorem's callers, in the same growing env) can use it without unfolding it: a
-- Hoare triple as it stands, an ∃/equation shape through its spec-form
-- restatement. skips ∀-arrow-shaped theorems, logging
-- LSS_SKIP_STEP (a warning, since the server drops info messages); any failure in
-- the conversion is caught and logged the same way, since an uncaught error here
-- would otherwise poison the whole (shared, growing) environment.
--
-- keeps one active @[step] lemma per call that carries every spec proved for it, since
-- step* tries the newest-registered match first and uses the first one that applies
-- (Tactic/Step/Step.lean:1123-1134) -- so without this, registering a second, weaker spec
-- for a call already covered by a stronger one would starve callers that need the
-- stronger one. specs with the same binders are ANDed (lss_spec_and); specs whose
-- hypotheses differ are merged (lssMergeSpecs: H_old ∨ H_new, each spec's result under its
-- own hypothesis), so a spec with fewer hypotheses, an empty loop's say, no longer
-- displaces a value spec with more. only when the two cannot be merged does the one with
-- fewer binders stay active. `ours` restricts the active-lemma search to
-- lemmas this elaborator itself made (names ending in .step or .comb), so Aeneas's
-- own @[step] lemmas are never touched or replaced.
open Lean Elab Command Meta in
elab "lss_register_step " id:ident : command => do
  -- resolved, so the theorem is found inside the crate's namespace too
  let declName ← try resolveGlobalConstNoOverload id catch _ => pure id.getId
  try
    liftTermElabM do
      let ci <- getConstInfo declName
      forallTelescope ci.type fun fvars core0 => do
        let thApp := mkAppN (mkConst declName (ci.levelParams.map mkLevelParam)) fvars
        -- a Hoare triple `f args ⦃ r => P r ⦄` (the rust candidates' own form since the
        -- gate) already has the shape of a step lemma; read it before `whnf`, which
        -- unfolds `spec` itself. other shapes go through their converter.
        let proof? <- if core0.isAppOfArity ``Aeneas.Std.WP.spec 3 then pure (some thApp)
          else match lssConverterFor (<- whnf core0) with
            | none => pure none
            | some conv => some <$> mkAppM conv #[thApp]
        match proof? with
        | none => logWarning m!"LSS_SKIP_STEP {declName}"
        | some proof =>
          let proofTerm <- mkLambdaFVars fvars proof
          let newTy <- inferType proof
          let thmTy <- mkForallFVars fvars newTy
          let newName := declName ++ `step
          addDecl (.thmDecl (Lean.mkTheoremValEx newName ci.levelParams thmTy proofTerm [newName]))
          -- find the lemma currently active for this call (Init.lean:363), among ours
          let (fExpr, info) <- Aeneas.Step.getStepSpecFunArgsExpr thmTy
          let found <- Aeneas.Step.stepAttr.find? info.spec_name fExpr
          let ours := found.filter (fun n =>
            let s := toString n
            s.endsWith ".step" || s.endsWith ".comb")
          let logStep (action : String) (active : Name) (replaced : Option Name) : MetaM Unit := do
            let fields := #[("call", Lean.Json.str id.getId.toString),
                            ("action", Lean.Json.str action),
                            ("active", Lean.Json.str active.toString)]
            let fields := match replaced with
              | none => fields
              | some r => fields.push ("replaced", Lean.Json.str r.toString)
            logWarning m!"LSS_STEP {Lean.Json.compress (Lean.Json.mkObj fields.toList)}"
          match ours.back? with
          | none =>
            Lean.Attribute.add newName `step .missing .global
            logStep "new" newName none
          | some oldName =>
            -- same binders: old's constant reapplied to the new lemma's own fvars
            -- must itself typecheck as a fully-applied (non-partial) spec of the
            -- same call -- that fails to elaborate whenever the binder counts or
            -- types differ, or old is a strict prefix (new has fewer binders),
            -- which is exactly "different binders" below.
            let combined? ← try
              let oldCi <- getConstInfo oldName
              let oldApp := mkAppN (mkConst oldName (oldCi.levelParams.map mkLevelParam)) fvars
              let combProof <- mkAppM ``lss_spec_and #[oldApp, proof]
              let combTy <- inferType combProof
              let combProofTerm <- mkLambdaFVars fvars combProof
              let combThmTy <- mkForallFVars fvars combTy
              pure (some (combProofTerm, combThmTy))
            catch _ => pure none
            match combined? with
            | some (combProofTerm, combThmTy) =>
              let combName := declName ++ `comb
              addDecl (.thmDecl (Lean.mkTheoremValEx combName ci.levelParams combThmTy combProofTerm [combName]))
              Lean.Attribute.add combName `step .missing .global
              Lean.Attribute.erase oldName `step
              logStep "combined" combName (some oldName)
            | none =>
              -- different binders: merged when the call is the same
              let merged? ← try
                let (mProof, mTy) ← lssMergeSpecs oldName fvars proof
                let mName := declName ++ `comb
                addDecl (.thmDecl (Lean.mkTheoremValEx mName ci.levelParams mTy mProof [mName]))
                pure (some mName)
              catch _ => pure none
              match merged? with
              | some mName =>
                Lean.Attribute.add mName `step .missing .global
                Lean.Attribute.erase oldName `step
                logStep "merged" mName (some oldName)
              | none =>
                -- not mergeable: fewer binders stays active (ties keep the old one)
                let oldCi <- getConstInfo oldName
                let oldArity <- forallTelescope oldCi.type fun ys _ => pure ys.size
                if fvars.size < oldArity then
                  Lean.Attribute.add newName `step .missing .global
                  Lean.Attribute.erase oldName `step
                  logStep "kept_new" newName (some oldName)
                else
                  logStep "kept_old" oldName none
  catch _ =>
    logWarning m!"LSS_SKIP_STEP {declName}"

-- log every goal still open after step*, one LSS_GOALS warning per goal (a warning,
-- since the server drops info messages), in the order the goals are in. `prop` is
-- false for a goal that asks for a value (a binder step* never chose), not a fact:
-- no proof of a fact closes it. read-only, closes nothing.
open Lean Elab Tactic Meta in
elab "lss_log_goals" : tactic => do
  for g in (<- getGoals) do
    g.withContext do
      let ty <- g.getType
      let head := match ty.getAppFn with
        | .const n _ => toString n
        | _ => "?"
      -- the goal with its hypotheses, as Lean shows it, so a run's events say what was left
      let text := (<- Lean.Meta.ppGoal g).pretty
      let json := Lean.Json.mkObj [("head", Lean.Json.str head), ("text", Lean.Json.str text),
                                   ("prop", Lean.Json.bool (<- Lean.Meta.isProp ty))]
      logWarning m!"LSS_GOALS {Lean.Json.compress json}"

-- ∀-abstraction check: re-prove a
-- unit's spec with each external callee replaced by a bound function variable
-- that only satisfies the callee's spec. a proof that looks inside a callee (rfl or
-- unfold through it) fails here; a proof that uses only the callees' specs passes.
-- also used for blame: the same check with one callee left concrete or inlined.
--
-- `lss_modular <tag> unit:<f> stmt:"<candidate statement>" tactic:"<proof tactic>"
--     abstract:[g₁ L₁, g₂ _] inline:[h] heartbeats:<k>`
--   abstract: callees replaced by a variable; `L` is the callee's active spec
--             lemma, assumed as a hypothesis with the callee replaced by the
--             variable, or `_` for no hypothesis (the callee is unconstrained).
--   inline:   callees replaced by their own unfolded body (blame: does the proof
--             go through once this callee's spec is no longer in the way?).
--   every other callee stays the real constant.
-- built from `f`'s unfolding equation (getUnfoldEqnFor? (nonRec := true), the
-- same source as the unit graph). a recursive `f` keeps its recursive calls to
-- the real `f`, so an induction on it no longer lines up: lean.py runs this check
-- for non-recursive units only. adds `<tag>.mabs` (f's body over the variables), `<tag>.goal` (the
-- statement `∀ g, specs g → stmt[f := <tag>.mabs g]`) and checks
-- `theorem <tag>.proof : <tag>.goal := by intro ...; <tactic>` through
-- lssCheckCmds, with every identifier in the tactic that names `f` renamed to
-- `<tag>.mabs`. the verdict is the usual LSS_PROOF for `<tag>.proof`; a setup
-- failure is stage `setup`.

syntax lssAbsCallee := ident (ident <|> "_")

open Lean Elab Command Term Meta in
elab "lss_modular " tagId:ident " unit:" unitId:ident " stmt:" stmtStr:str " tactic:" tacStr:str
    " abstract:[" abs:lssAbsCallee,* "]" " inline:[" inl:ident,* "]" " heartbeats:" hb:num : command => do
  let ns ← getCurrNamespace
  let tag := if ns.isAnonymous then tagId.getId else ns ++ tagId.getId
  let proofName := tag ++ `proof
  let mabsName := tag ++ `mabs
  let goalName := tag ++ `goal
  let heartbeats := if hb.getNat == 0 then none else some hb.getNat
  -- the verdict carries the tag as the caller wrote it (lss_check_proof's names likewise)
  let shown := tagId.getId ++ `proof
  let fail (detail : String) : CommandElabM Unit :=
    logWarning (lssProofMsg shown false "setup" detail #[])
  try
    let f ← resolveGlobalConstNoOverload unitId
    let absPairs ← abs.getElems.mapM fun c => do
      let g ← resolveGlobalConstNoOverload (⟨c.raw[0]⟩ : Ident)
      let l? ← if c.raw[1].isIdent then some <$> (resolveGlobalConstNoOverload (⟨c.raw[1]⟩ : Ident))
               else pure none
      pure (g, l?)
    let inlined ← inl.getElems.mapM fun i => resolveGlobalConstNoOverload i
    let nHyps := (absPairs.filter (·.2.isSome)).size
    liftTermElabM do
      -- the candidate statement, read the way the gate reads it
      let stmtStx ← match Parser.runParserCategory (← getEnv) `term stmtStr.getString with
        | .ok s => pure s
        | .error e => throwError "statement does not parse: {e}"
      let stmt ← withoutAutoBoundImplicit <| withoutErrToSorry do
        let e ← elabType stmtStx
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      if stmt.hasMVar || stmt.hasSorry then throwError "statement does not elaborate"
      -- an inlined callee becomes `fun xs => <its unfolded body>`
      let inlineVals ← inlined.mapM fun h => do
        let some eqn ← getUnfoldEqnFor? h (nonRec := true) | throwError "no unfolding equation for `{h}`"
        let ty ← inferType (← mkConstWithLevelParams eqn)
        forallTelescope ty fun ys eq => do pure (h, ← mkLambdaFVars ys eq.appArg!)
      let some fEqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for `{f}`"
      let fEqnTy ← inferType (← mkConstWithLevelParams fEqn)
      for (g, _) in absPairs do
        unless (← getConstInfo g).levelParams.isEmpty do throwError "callee `{g}` is universe-polymorphic"
      let gDecls ← absPairs.mapIdxM fun i (g, _) => do
        pure ((Name.mkSimple s!"lss_g{i+1}"), fun _ => inferType (mkConst g))
      withLocalDeclsD gDecls fun gs => do
        let subst (e : Expr) : MetaM Expr := do
          let e' := e.replace fun s => match s with
            | .const n _ =>
              match absPairs.findIdx? (·.1 == n) with
              | some i => some gs[i]!
              | none => (inlineVals.find? (·.1 == n)).map (·.2)
            | _ => none
          Core.betaReduce e'
        let mabsVal ← forallTelescope fEqnTy fun xs eq => do
          mkLambdaFVars (gs ++ xs) (← subst eq.appArg!)
        -- positional, not `{ name := .. }`: Aeneas's syntax reserves `name` as a keyword
        addDecl (.defnDecl (mkDefinitionValEx mabsName [] (← inferType mabsVal) mabsVal .abbrev .safe [mabsName]))
        -- lets `unfold`/`simp` build equation lemmas for it, as for any elaborated def
        enableRealizationsForConst mabsName
        let hypTys ← absPairs.filterMapM fun (g, l?) => do
          match l? with
          | none => pure none
          | some l =>
            let lTy := (← getConstInfo l).type
            let i := (absPairs.findIdx? (·.1 == g)).get!
            pure (some (lTy.replace fun s => if s.isConstOf g then some gs[i]! else none))
        let hDecls := hypTys.mapIdx fun i t => ((Name.mkSimple s!"lss_h{i+1}"), fun (_ : Array Expr) => pure t)
        withLocalDeclsD hDecls fun hs => do
          let body := stmt.replace fun s =>
            if s.isConstOf f then some (mkAppN (mkConst mabsName) gs) else none
          let goal ← mkForallFVars (gs ++ hs) body
          addDecl (.defnDecl (mkDefinitionValEx goalName [] (mkSort .zero) goal .abbrev .safe [goalName]))
    -- the proof: intro the variables and hypotheses, then the unit's own tactic
    let names := (List.range absPairs.size).map (s!"lss_g{· + 1}") ++ (List.range nHyps).map (s!"lss_h{· + 1}")
    let intro := if names.isEmpty then "" else "intro " ++ " ".intercalate names ++ "\n"
    let tacLines := (intro ++ tacStr.getString).splitOn "\n" |>.map ("  " ++ ·)
    -- `_root_.`: the names are already qualified by the namespace, which a
    -- declaration inside it would otherwise add a second time
    let text := s!"theorem _root_.{proofName} : _root_.{goalName} := by\n" ++ "\n".intercalate tacLines
    let (cmds, parseLog) ← lssParseText text
    if let some err ← lssFirstError parseLog then
      fail s!"proof text does not parse: {err}"
      return
    -- every identifier that names the unit now names its abstracted body
    let cmds ← cmds.mapM fun c => c.replaceM fun s => do
      if s.isIdent then
        try
          if (← resolveGlobalConstNoOverload s) == f then
            return some (mkIdentFrom s mabsName)
        catch _ => pure ()
      return none
    lssCheckCmds cmds proofName heartbeats shown
  catch e =>
    fail (← e.toMessageData.toString)
