"""precision: how many wrong versions of a function its proved specs rule out.

a mutant is the function's Lean code with one operator or one constant changed
(mutants). it is certified wrong when it differs from the function on an input the
function accepts: the two calls give different results, or the mutant fails where
the function returns. a mutant is killed when one of the function's kernel-proved
specs, stated about the mutant, fails at a sampled input: a postcondition that does
not hold, a failing call where the spec promises a result. the original meets every
proved spec at every input, so a kill is also a certificate that the mutant is wrong.
precision = killed / certified (Jeffrey's "sufficiently constraining", tested as his
proposal does: sample mutations of the program, check them against the spec).

the operators are mutation testing's standard ones, applied to the Aeneas
translation, the code the specs are about:
  - arithmetic (AOR) and bitwise operators, each replaced by every other of its kind
    (Offutt, Lee, Rothermel, Untch, Zapf, "An experimental determination of
    sufficient mutant operators", TOSEM 1996; muJava's AOR, LOR, SOR);
  - relational operators by the three replacements that subsume the others
    (Kaminski, Ammann, Offutt, "Better predicate testing", AST 2011): `<` by `<=`,
    `!=` and False, `=` by `<=`, `>=` and False, and so on;
  - `&&` and `||` by each other (muJava's COR);
  - an integer literal: 1 by 0, any other n by n + 1 (PIT's inline constant mutator);
  - a variable's use by another variable of the function: a parameter, a `let` or a
    pattern's (Mothra's scalar variable replacement, King and Offutt, SPE 1991), the
    one that reaches code made of calls alone (a loop's body). a replacement of another
    type does not elaborate: that mutant is stillborn.
mutants are tried in a seeded random order until MAX_MUTANTS of them elaborate (random
mutant sampling: Wong and Mathur, JSS 1995; Zhang, Hu, Zhang, Khurshid, ICSE 2013,
found a small random sample predicts the full mutation score).

evaluation is the bounded check's: compiled Lean, in the evaluation server, on the
rows bounded.sample_rows draws for each statement. a mutant whose code does not
elaborate is stillborn; one that differs from the function on no sampled input is
counted apart (it may be equivalent), as is one whose evaluation runs out of time (a
loop that no longer ends: no evaluation can certify that). no proof runs, and no LLM.
"""
import glob
import json
import os
import random
import re
import time
from collections import defaultdict

import bounded

MAX_MUTANTS = 40
# a mutant's command gets this many times what the function's own copy took, at least
# MIN_SECONDS (the server scales both by [server] timeout_scale)
SLOWER, MIN_SECONDS = 5, 30

# replacements per operator; a relational one also by False (or True), on simple operands
_REPL = {
    "+": ["-", "*", "/", "%"], "-": ["+", "*", "/", "%"], "*": ["+", "-", "/", "%"],
    "/": ["+", "-", "*", "%"], "%": ["+", "-", "*", "/"],
    "&&&": ["|||", "^^^"], "|||": ["&&&", "^^^"], "^^^": ["&&&", "|||"],
    "<<<": [">>>"], ">>>": ["<<<"],
    "<": ["<=", "≠"], ">": [">=", "≠"], "<=": ["<", "="], ">=": [">", "="],
    "≤": ["<", "="], "≥": [">", "="], "=": ["<=", ">="], "!=": ["<", ">"], "≠": ["<", ">"],
    "&&": ["||"], "||": ["&&"],
}
_CONST = {"<": "False", ">": "False", "=": "False", "<=": "True", ">=": "True", "≤": "True", "≥": "True",
          "!=": "True", "≠": "True"}
# an operator between spaces, longest first; `:=` and `=>` are never one (no space before `=`
# or after it)
_OP = re.compile(r"(?<=\s)(&&&|\|\|\||\^\^\^|<<<|>>>|<=|>=|!=|&&|\|\||[-+*/%<>=≤≥≠])(?=\s)")
_ATOM = r"[\w.'#«»]+"
_LIT = re.compile(r"(?<![\w.])(\d+)#([iu](?:8|16|32|64|128|size))\b")
# where a variable is bound: a binder of the header, `let x ←`, `let (x, y) ←`, a match arm's
# pattern, `fun x =>`
_BINDS = re.compile(r"\(([\w' ]+):|\blet\s+(\(?[\w', ]+\)?)\s*(?:←|:=)|\|\s*([^|\n]*?)\s*=>|\bfun\s+([\w' ]+)=>")
_KEYWORDS = {"some", "none", "ok", "fail", "div", "do", "let", "if", "then", "else", "match", "with", "fun", "_"}


def rename(text, name, new):
    """`text` with `name`, bare or under its crate's namespace, written `new` (inside the
    crate's namespace, where the bounded check runs every command)."""
    return re.sub(r"(?<![\w.'])(?:[\w']+\.)?" + re.escape(name) + r"(?![\w.'])", new, text)


def _line(text, i):
    """the line of `text` at index i, trimmed."""
    end = text.find("\n", i)
    return text[text.rfind("\n", 0, i) + 1:end if end >= 0 else len(text)].strip()


def definition(def_text):
    """the def alone: no doc comment, no attributes (the mutant needs neither)."""
    m = re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*def\s", def_text)
    return def_text[m.start():].strip() if m else None


def mutants(def_text):
    """[(what changed, the def with it changed)], in the order of the body's text: one
    operator or one literal of the body (after the header's `:=`) at a time."""
    text = definition(def_text)
    if text is None:
        return []
    body = text.index(":=") + 2
    out = []
    for m in _OP.finditer(text, body):
        if text.rfind("\n", 0, m.start()) < text.rfind("--", 0, m.start()):
            continue  # in a line comment
        op = m.group(1)
        line = _line(text, m.start())
        for r in _REPL.get(op, []):
            out.append((f"`{op}` -> `{r}` in `{line}`", text[:m.start()] + r + text[m.end():]))
        if op in _CONST:  # `x op y` on two simple operands, the whole comparison by a constant
            a = re.search(_ATOM + r"\s*$", text[body:m.start()])
            b = re.match(r"\s*" + _ATOM, text[m.end():])
            if a and b:
                s, e = body + a.start(), m.end() + b.end()
                out.append((f"`{text[s:e].strip()}` -> `{_CONST[op]}` in `{line}`", text[:s] + _CONST[op] + text[e:]))
    binds = [(m.start(), m.end(), m.group(0)) for m in _BINDS.finditer(text)]
    bound = {}  # each variable and the end of the line that first binds it: in scope after that
    for st, _, b in binds:
        for n in re.findall(r"[A-Za-z_][\w']*", b.split(":")[0]):
            if n not in _KEYWORDS and not n[0].isupper():
                bound.setdefault(n, text.find("\n", st) % (len(text) + 1))
    names = list(bound)
    for m in re.finditer(r"(?<![\w.'«])(" + "|".join(map(re.escape, names)) + r")(?![\w.'»])", text[body:]) if names else ():
        i = body + m.start()
        if any(s <= i < e for s, e, _ in binds) or text.rfind("\n", 0, i) < text.rfind("--", 0, i):
            continue  # a binding, not a use
        for w in names:
            if w != m.group(1) and bound[w] < i:
                out.append((f"`{m.group(1)}` -> `{w}` in `{_line(text, i)}`", text[:i] + w + text[i + len(m.group(1)):]))
    for m in _LIT.finditer(text, body):
        n, ty = int(m.group(1)), m.group(2)
        v = 0 if n == 1 else n + 1
        line = _line(text, m.start())
        out.append((f"`{m.group(0)}` -> `{v}#{ty}` in `{line}`", text[:m.start()] + f"{v}#{ty}" + text[m.end():]))
    return out


def call_only(def_text, name):
    """`∀ <the def's binders>, name <its explicit arguments> ⦃ _ => True ⦄` from an
    Aeneas def `def <name> <binders> : Result <T> :=`: the call's result at every input."""
    text = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", def_text, flags=re.DOTALL))
    m = re.search(r"\bdef\s+\S+\s*(.*?)\s*:\s*(?:Aeneas\.)?(?:Std\.)?Result\b", text, re.DOTALL)
    binders = " ".join(m.group(1).split()) if m else ""
    args = [n for g in re.findall(r"\(([^():]+):", binders) for n in g.split()]
    return (f"∀ {binders}, " if binders else "") + f"{' '.join([name] + args)} ⦃ _ => True ⦄"


def differs(a, b):
    """the mutant's row `b` differs from the function's `a` at an input the function
    accepts (returns at): the mutant fails or diverges there, or returns another value."""
    if a["outcome"] != "holds":
        return False
    return b["outcome"] in ("fail", "div") or (b["outcome"] == "holds" and a.get("value") != b.get("value"))


def _evaluate(lean, mdef, stmts, timeout):
    """each statement's evaluation (bounded.eval_command's `kind` and `rows`, or None) with
    the mutant defined, all in one command: (results, "") or (None, why there are none:
    "timeout", "memory", or the mutant's first error). a def with an error is still added
    (Lean puts `sorry` where it failed and goes on), so an error on one of the def's own
    lines, not a missing result, is what makes a mutant stillborn."""
    cmds = [mdef] + [bounded.eval_command(f"lss_pm_{i}", lean.crate, st, a, r, rows)
                     for i, (st, a, r, rows) in enumerate(stmts)]
    out, why = lean.run("\n".join(cmds), timeout)
    if out is None:
        return None, why
    first = 2 + lean.helpers.count("\n")  # the def's first line, after `namespace <crate>` and the helpers
    for ln in out.splitlines():
        m = re.match(r":(\d+):\d+: error: ", ln)
        if m and first <= int(m.group(1)) < first + mdef.count("\n") + 1:
            return None, ln[:300]
    got = bounded.parse_evals(out)
    res = [v if v.get("ok") else None for v in (got.get(f"lss_pm_{i}") or {} for i in range(len(stmts)))]
    if res[0] is None:
        return None, (got.get("lss_pm_0") or {}).get("detail", "no result")[:300]
    return res, ""


def measure(checker, project_dir, name, def_text, specs, seed=0, cap=MAX_MUTANTS):
    """one function's precision: `name` its Lean name as its specs write it, `specs` its
    proved statements."""
    lean = bounded._Lean(checker, project_dir)
    every = mutants(def_text)
    order = list(range(len(every)))
    random.Random(seed).shuffle(order)
    call = call_only(def_text, name)
    s, why = bounded.sampled(lean, call, seed)
    if s is None:
        return {"skipped": f"the call is not evaluated: {why.get('detail', why.get('status'))}"}
    _, args, ret, rows, _ = s
    ev, why = lean.eval(call, args, ret, rows)
    if ev is None:
        return {"skipped": f"the call is not evaluated: {why}"}
    orig = ev["rows"]
    # each statement on the rows the function finishes (a loop sampled a bound too large
    # to run is left out), the spec's rows checked on the function first: a proved spec
    # it violates there would make every kill suspect
    stmts, unchecked, violated = [(call, args, ret, rows[:len(orig)])], 0, 0
    for st in specs:
        sp, _ = bounded.sampled(lean, st, seed)
        ev, _ = lean.eval(st, sp[1], sp[2], sp[3]) if sp else (None, "")
        if ev is None:
            unchecked += 1
            continue
        violated += any(bounded._bad(ev["kind"], row) for row in ev["rows"])
        stmts.append((st, sp[1], sp[2], sp[3][:len(ev["rows"])]))
    r = {"mutants": len(every), "measured": 0, "specs": len(specs), "specs_not_evaluated": unchecked,
         "proved_specs_violated": violated, "stillborn": 0, "timed_out": 0, "not_shown_to_differ": 0,
         "certified": 0, "killed": 0, "survivors": [], "kills_by_spec": {}}

    def one(text, k):
        new = f"{name}_lssm{k}"
        return _evaluate(lean, rename(text, name, new), [(rename(st, name, new), a, rt, rw) for st, a, rt, rw in stmts],
                         timeout or bounded.EVAL_TIMEOUT)

    def killed_by(res):
        return [stmts[i][0] for i in range(1, len(stmts))
                if res[i] and any(bounded._bad(res[i]["kind"], row) for row in res[i]["rows"])]
    # the function's own copy, through the same commands: it must differ from nothing and be
    # killed by nothing, and its time sets the mutants' limit
    timeout, t0 = None, time.monotonic()
    res, why = one(definition(def_text) or "", "c")
    if res is None:
        return {"skipped": f"the function's own copy did not run: {why}"}
    r["copy_differs_or_killed"] = any(differs(a, b) for a, b in zip(orig, res[0]["rows"])) or bool(killed_by(res))
    timeout = max(MIN_SECONDS, SLOWER * (time.monotonic() - t0))
    for k in order:
        if r["measured"] == cap:
            break
        what, text = every[k]
        res, dead = one(text, k)
        if res is None and dead not in ("timeout", "memory"):
            r["stillborn"] += 1
            continue
        r["measured"] += 1
        if res is None:
            r["timed_out"] += 1
            continue
        diff = any(differs(a, b) for a, b in zip(orig, res[0]["rows"]))
        kills = killed_by(res)
        if not (diff or kills):
            r["not_shown_to_differ"] += 1
            continue
        r["certified"] += 1  # a kill certifies it too: the original meets the spec there
        if kills:
            r["killed"] += 1
            for st in kills:
                r["kills_by_spec"][st] = r["kills_by_spec"].get(st, 0) + 1
        else:
            r["survivors"].append(what)
    return r


def _units(out_dir):
    """{crate-qualified Lean name: (project dir, its proved statements)} of the tag's
    functions, from the tag's journals (helpers left out)."""
    with open(os.path.join(out_dir, "meta.json"), encoding="utf-8") as f:
        wanted = set(json.load(f)["units"])
    found = defaultdict(lambda: [None, []])
    for p in sorted(glob.glob(os.path.join(out_dir, "journal-*.jsonl"))):
        with open(p, encoding="utf-8") as f:
            for ln in f:
                if not ln.strip().endswith("}"):
                    continue  # a line a stopped process left half written
                e = json.loads(ln)
                unit = e.get("unit")
                if "helper" in e or not unit or "." not in unit:
                    continue
                crate, name = unit.split(".", 1)
                if f"rust_{name.replace('.', '_')}@{crate}" in wanted:
                    found[unit][0] = e["project"]
                    if e["stmt"] not in found[unit][1]:
                        found[unit][1].append(e["stmt"])
    return found


def run(tag, checker=None, seed=0, cap=MAX_MUTANTS, bench_dir=os.path.join(".lss", "bench")):
    """every function of the tag with a proved spec, measured; written to the tag's
    precision.json, which `bench report` reads."""
    import callgraph
    import lean as _lean
    import lss_config
    out_dir = os.path.join(bench_dir, tag)
    checker = checker or _lean.LeanChecker(project_dir=lss_config.project_dir("aeneas"))
    result, graphs = {}, {}
    for unit, (project, specs) in sorted(_units(out_dir).items()):
        if project not in graphs:
            graphs[project] = callgraph.for_project(project)
        g, name = graphs[project], unit.split(".", 1)[1]
        unit = unit if unit in g.names else name  # the unit graph names a crate's functions either way
        text = g.def_text(unit)
        if text is None:
            result[name] = {"skipped": "no Lean definition"}
        elif g.generic(unit):
            result[name] = {"skipped": "a generic function"}
        else:
            result[name] = measure(checker, project, name, text, specs, seed, cap)
        print(f"{name}: {json.dumps({k: v for k, v in result[name].items() if k != 'kills_by_spec'})}", flush=True)
    with open(os.path.join(out_dir, "precision.json"), "w", encoding="utf-8") as f:
        json.dump({"seed": seed, "cap": cap, "functions": result}, f, indent=1, ensure_ascii=False)
    return result


def summary(functions):
    """the report's lines: killed / certified over the measured mutants, the mean over
    functions, and the functions with no certified mutant, apart."""
    done = {u: r for u, r in functions.items() if "skipped" not in r}
    k = sum(r["killed"] for r in done.values())
    c = sum(r["certified"] for r in done.values())
    per = [r["killed"] / r["certified"] for r in done.values() if r["certified"]]
    none = sorted(u for u, r in done.items() if not r["certified"])
    lines = [f"precision: proved specs kill {k} of {c} certified mutants ({k / c if c else 0:.0%}); "
             f"mean over functions {sum(per) / len(per) if per else 0:.0%}",
             f"  mutants: {sum(r['measured'] for r in done.values())} measured of "
             f"{sum(r['mutants'] for r in done.values())}; stillborn {sum(r['stillborn'] for r in done.values())}; "
             f"ran out of time {sum(r['timed_out'] for r in done.values())}; not shown to differ {sum(r['not_shown_to_differ'] for r in done.values())}"]
    if none:
        lines.append(f"  no certified mutant: {', '.join(none)}")
    odd = sorted(u for u, r in done.items() if r.get("proved_specs_violated") or r.get("copy_differs_or_killed"))
    if odd:  # evaluation disagreeing with a proof: no kill of these functions can be trusted
        lines.append(f"  WARNING: evaluation contradicts a proved spec or the function's own copy: {', '.join(odd)}")
    skipped = sorted(u for u in functions if u not in done)
    if skipped:
        lines.append("  not measured: " + ", ".join(f"{u} ({functions[u]['skipped']})" for u in skipped))
    return lines
