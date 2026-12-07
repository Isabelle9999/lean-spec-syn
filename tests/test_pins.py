import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[attr-defined]
import lss_config

repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
static = "--static" in sys.argv
fails = []

print(f"mode {'static' if static else 'full'}")


def check(name, ok, msg=""):
    if ok:
        print(f"  pass: {name}")
    else:
        print(f"  FAIL: {name}" + (f" ({msg})" if msg else ""))
        fails.append(name)


# import derive from scripts/
sys.path.insert(0, os.path.join(repo, "scripts"))
from derive_manifest import derive  # noqa: E402

projects = lss_config._cfg()["projects"]

print("=== static checks ===")

# (a) lean-toolchain version matches lean_version in lss.toml
for name, proj in projects.items():
    tc_file = os.path.join(repo, "lean", name, "lean-toolchain")
    if not os.path.exists(tc_file):
        continue
    tc_ver = Path(tc_file).read_text(encoding="utf-8").strip().split(":")[-1]
    lss_ver = proj.get("lean_version", "")
    check(f"{name} toolchain matches lean_version",
          tc_ver == lss_ver, f"toolchain={tc_ver!r} lss.toml={lss_ver!r}")

# (b) lean-native manifest equals derive(aeneas manifest)
aeneas_mf = os.path.join(repo, "lean", "aeneas", "lake-manifest.json")
native_mf = os.path.join(repo, "lean", "lean-native", "lake-manifest.json")
if os.path.exists(aeneas_mf) and os.path.exists(native_mf):
    with open(aeneas_mf) as f:
        aeneas_manifest = json.load(f)
    with open(native_mf) as f:
        actual_manifest = json.load(f)
    check("lean-native manifest matches derive(aeneas)",
          derive(aeneas_manifest) == actual_manifest,
          "run scripts/derive_manifest.py to regenerate")
else:
    check("lean-native/aeneas manifest files present",
          False, "manifest file missing from repo")

# (c) every [[require]] in each lakefile has a matching manifest entry


def _is_commit(rev):
    return bool(re.fullmatch(r"[0-9a-f]{40}", rev or ""))


for name in projects:
    lf_path = os.path.join(repo, "lean", name, "lakefile.toml")
    mf_path = os.path.join(repo, "lean", name, "lake-manifest.json")
    if not os.path.exists(lf_path) or not os.path.exists(mf_path):
        continue
    with open(lf_path, "rb") as f:
        lf = tomllib.load(f)
    with open(mf_path) as f:
        mf = json.load(f)
    mf_pkgs = {p["name"].strip("«»"): p for p in mf.get("packages", [])}
    for req in lf.get("require", []):
        rname = req["name"].strip("«»")
        rrev = req.get("rev") or ""
        entry = mf_pkgs.get(rname)
        if entry is None:
            check(f"{name} [{rname}] in manifest", False, "not found")
            continue
        if _is_commit(rrev):
            ok = entry.get("rev") == rrev
            got = entry.get("rev", "")
        else:
            ok = entry.get("inputRev") == rrev
            got = entry.get("inputRev", "")
        check(f"{name} [{rname}] rev pinned", ok,
              f"lakefile={rrev!r} manifest={got!r}")

# (d) no .py in the repo contains Windows elan paths
bad = []
skip_dirs = {"__pycache__", ".lake", ".lss", ".git", ".claude"}
_self = os.path.relpath(__file__, repo)
for root, dirs, files in os.walk(repo):
    dirs[:] = [d for d in dirs if d not in skip_dirs]
    for fname in files:
        if not fname.endswith(".py"):
            continue
        path = os.path.join(root, fname)
        rel = os.path.relpath(path, repo)
        if rel == _self:
            continue
        try:
            text = Path(path).read_text(encoding="utf-8")
        except Exception:
            continue
        if ".elan/toolchains" in text or "lean.exe" in text:
            bad.append(rel)
check("no .elan/toolchains or lean.exe in .py files",
      not bad, ", ".join(bad) if bad else "")

# (e) the API key comes from ANTHROPIC_API_KEY only, never from a file
import synth  # noqa: E402

saved = os.environ.pop("ANTHROPIC_API_KEY", None)
try:
    try:
        synth._key()
        no_env = "returned a key"
    except RuntimeError as e:
        no_env = str(e)
    os.environ["ANTHROPIC_API_KEY"] = " test-key \n"
    got = synth._key()
finally:
    os.environ.pop("ANTHROPIC_API_KEY", None)
    if saved is not None:
        os.environ["ANTHROPIC_API_KEY"] = saved
check("the API key comes from ANTHROPIC_API_KEY only: without it there is no key",
      "ANTHROPIC_API_KEY" in no_env and got == "test-key", f"{no_env!r} {got!r}")

# (f)-(h) what a public repository of a proof checker must not hold
tracked = subprocess.run(["git", "-C", repo, "ls-files", "-z"], capture_output=True, text=True)
files = [f for f in tracked.stdout.split("\0") if f]
check("the repository's tracked files are listed", tracked.returncode == 0 and bool(files), tracked.stderr[-200:])


def lean_code(text):
    """Lean source with comments (-- and nested /- -/) and string literals blanked."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif two == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


# (f) the trust layer (the Lean every proof is checked with) holds no escape hatch: a
# sorry, a native-code decision, the kernel check turned off, or a new axiom
HATCHES = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bdecide\s*\+native\b",
           r"\bskipKernelTC\b`?\s*(true|:=\s*true)", r"^\s*(@\[[^\]]*\]\s*)?axiom\b"]
hatches = []
for f in files:
    if f.startswith("lean/") and f.count("/") == 1 and f.endswith(".lean"):
        code = lean_code(Path(os.path.join(repo, f)).read_text(encoding="utf-8"))
        hatches += [f"{f}: {h}" for h in HATCHES if re.search(h, code, re.MULTILINE)]
check("the trust layer's Lean holds no sorry, admit, native decision, kernel check off or new axiom",
      not hatches, "; ".join(hatches))

# (g) no key in the repository, and no code that reads a key file
key_file = "anthropic" + "_api"  # split, so this file does not name it
key_text = re.compile("sk" + r"-ant-[A-Za-z0-9_-]{20,}")
keys = []
for f in files:
    try:
        text = Path(os.path.join(repo, f)).read_text(encoding="utf-8")
    except (UnicodeDecodeError, FileNotFoundError, IsADirectoryError):
        continue
    if key_file in text or key_text.search(text):
        keys.append(f)
check("no tracked file holds an API key or names a key file", not keys, ", ".join(keys))

# (h) nothing private is tracked: the agent file, private notes, logs, run output
PRIVATE = re.compile(r"(^|/)(CLAUDE\.md|\.env)$|^(private|\.lss|\.claude)/|\.log$")
private = [f for f in files if PRIVATE.search(f)]
check("no private file is tracked (CLAUDE.md, .env, private/, .lss/, .claude/, logs)",
      not private, ", ".join(private))

if not static:
    print("\n=== full checks ===")
    for name, build_dir in lss_config.all_projects().items():
        if not os.path.isdir(build_dir):
            print(f"  FAIL: {name} (build dir not found: {build_dir})")
            fails.append(f"{name} build dir missing")
            continue

        pin_dir = os.path.join(repo, "lean", name)

        # drift: pin files byte-identical to build dir
        for fname in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            pin_file = os.path.join(pin_dir, fname)
            build_file = os.path.join(build_dir, fname)
            if not os.path.exists(pin_file):
                continue
            if not os.path.exists(build_file):
                check(f"{name}/{fname} present in build", False, "missing in build dir")
                continue
            with open(pin_file, "rb") as f:
                pin_bytes = f.read()
            with open(build_file, "rb") as f:
                build_bytes = f.read()
            check(f"{name}/{fname} no drift", pin_bytes == build_bytes)

        # olean checks
        mathlib_olean = os.path.join(
            build_dir,
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
        )
        check(f"{name} Mathlib.olean exists",
              os.path.exists(mathlib_olean), "Mathlib not built")

        cfg_projects = lss_config._cfg().get("projects", {})
        if cfg_projects.get(name, {}).get("has_hammer"):
            hammer_olean = os.path.join(
                build_dir,
                ".lake/packages/Hammer/.lake/build/lib/lean/Hammer.olean",
            )
            check(f"{name} Hammer.olean exists",
                  os.path.exists(hammer_olean), "Hammer not built")

        if name == "aeneas":
            olean = os.path.join(
                build_dir,
                ".lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean",
            )
            check(f"{name} Aeneas.olean exists", os.path.exists(olean), "Aeneas not built")

        # toolchain: lake env lean --version reports expected version
        tc_file = os.path.join(pin_dir, "lean-toolchain")
        if os.path.exists(tc_file):
            expected = Path(tc_file).read_text(encoding="utf-8").strip().split(":")[-1].lstrip("v")
            try:
                r = subprocess.run(
                    ["lake", "env", "lean", "--version"],
                    capture_output=True, text=True, timeout=30, cwd=build_dir,
                )
                out = (r.stdout + r.stderr).strip()
                check(f"{name} toolchain {expected}", expected in out, out[:80])
            except Exception as e:
                check(f"{name} toolchain {expected}", False, str(e))

if not fails:
    print("\npins ok")
else:
    print(f"\nfailed: {fails}")
    sys.exit(1)
