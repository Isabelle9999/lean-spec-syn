# Kernel-proved specification synthesis

Verifying a program means proving that it meets a specification, and writing
the specification is often the hardest part. This project synthesizes
specifications for Lean 4 and Rust functions and proves them in Lean. Only
specifications whose proofs the Lean kernel has checked are reported, so every
result is a proved statement about the code (for Rust, about its translation
by Aeneas).

> **Work in progress.** The project is under active development and its interfaces may change.

## Pipeline

```mermaid
flowchart TD
    R[Rust crate] -->|Charon, Aeneas| M[Lean model of the crate]
    L[Lean 4 source] --> G
    M --> G[An LLM proposes<br/>candidate specifications]
    G --> W{One well-formed theorem<br/>about the function?}
    W -- no --> F1[LLM repairs it once]
    F1 --> W
    W -- yes --> B{Rust: true on<br/>sampled inputs?}
    B -- false, or says nothing --> X[Rejected with the input,<br/>after one repair]
    B -- yes, or a Lean function --> P[Proof search]
    P --> K{Proof found and<br/>checked by the kernel?}
    K -- no --> U[Unproved: never reported]
    K -- yes --> S[Proved specification]
    S --> C[Rust: modularity check,<br/>callees replaced by their specs]
```

- **Generate: an LLM proposes properties of each function's behaviour.** It reads
  the function's definition, the types it uses and the proved specifications of
  the functions it calls; Rust is first translated into a pure Lean model by
  Charon and Aeneas, with no annotations on the Rust code.
- **Check: cheap tests discard false and empty candidates before any proof is
  tried.** A candidate must elaborate as one theorem about the function applied
  to its own variables, and a Rust candidate is also run on sampled inputs, so a
  false one is refuted with a shrunk counterexample and one that accepts every
  wrong output is rejected as saying nothing.
- **Prove: a candidate becomes a result only when the Lean kernel checks its
  proof.** Proof search runs Aeneas's `step*`, a tactic portfolio, LeanHammer
  and lemma decomposition, and the finished proof may use no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`.

## Quick start

Needs Linux or WSL, Python 3.11+, several GB of disk for the Lean projects, and
an Anthropic API key.

```
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # Lean's toolchain manager
git clone https://github.com/Isabelle9999/lean-spec-syn && cd lean-spec-syn
pip install -r requirements.txt
bash scripts/setup_lean.sh all        # builds Lean v4.31.0 with Aeneas, Mathlib and LeanHammer under ~/lss_lean (slow the first time)
export ANTHROPIC_API_KEY=<your key>
```

Then:

```
python run.py --rust-project <dir> --bench rust_<function>   # one Rust function
python run.py --rust-project <dir>                           # every function in the crate
python run.py --bench <name>                                 # a built-in Lean benchmark (benchmarks.py)
```

`<dir>` is a crate translated by Aeneas at the pinned version: its
`translation.json` next to `<Crate>/Code/*.lean`. Each run writes a report per
function to `.lss/reports/` and an event log to `.lss/runs/`.

A crate whose Aeneas output was committed with its own Lean project and no
manifest gets one read off its Lean code, in a folder of its own (the Lean
folder is the one holding `<module root>/Code`):

```
python callgraph.py --manifest <dir> <its Lean folder> <module root> <namespace>
```

## Repository layout

| Path | Purpose |
|---|---|
| `run.py`, `synth.py`, `strategies.py` | generation, the checks in order and proof search |
| `gate.py`, `bounded.py`, `lean.py`, `lean/` | the checks and every call into Lean |
| `tools/bench.py`, `bench/split.json` | the fixed dev/test split, runs and comparisons |
| `tests/`, `scripts/check.sh` | tests with known answers, and the merge check |

## Checks

```
bash scripts/check.sh          # the merge check: lint, types, static and Lean tests
```

It checks the commit, not the working tree: a clean clone of `HEAD`, with lint,
types and the static tests in fresh Python 3.12 environments (`python3.12` on
`PATH`, or `LSS_CI_PYTHON`) and the Lean tests with `LSS_PYTHON`. GitHub runs
`bash scripts/check.sh static` on every pull request and push to `main`; the Lean
tests need the Lean builds above and run locally.
