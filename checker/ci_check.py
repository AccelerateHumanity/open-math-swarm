"""Check every candidate proof in a directory against the Formal Conjectures workspace.

Usage: python3 ci_check.py <fc dir> <candidates dir> <out dir>

A candidate is accepted only if
  1. it uses none of the banned constructs below,
  2. it compiles,
  3. Checker.lean confirms that the kernel accepts `Swarm.solution` at exactly the upstream
     statement, using only the three standard axioms,
  4. `leanchecker` re-checks every declaration of the candidate module with the kernel.

Each candidate is a pair <id>.lean + <id>.json, where the JSON gives
  target       fully qualified upstream theorem name, e.g. Erdos123.erdos_123
  problem      upstream file relative to FormalConjectures/, e.g. ErdosProblems/123.lean
  mode         proof | disproof | answer          (default proof)
               own | own-disproof: a conjecture that is not in Formal Conjectures. The candidate states
               it as `def Swarm.Statement : Prop`; target is Swarm.Statement and there is no problem file.
  source       for the own modes: where the conjecture is stated, e.g. arXiv:2603.16004, Conjecture 2.9
  answer_const upstream answer constant, for mode answer
"""
import concurrent.futures as cf
import json
import pathlib
import re
import subprocess
import sys

FC, CANDS, OUT = (pathlib.Path(a).resolve() for a in sys.argv[1:4])
OUT.mkdir(parents=True, exist_ok=True)

# Constructs that could bypass the kernel or touch the environment; candidates must not use them.
BANNED = {
    "sorry": r"\bsorry\b", "admit": r"\badmit\b", "axiom": r"^\s*(private\s+)?axiom\b",
    "skipKernelTC": r"skipKernelTC", "unsafe": r"\bunsafe\b", "implemented_by": r"implemented_by",
    "extern": r"@\[\s*extern", "run_cmd": r"\brun_cmd\b", "run_elab": r"\brun_elab\b",
    "run_meta": r"\brun_meta\b", "#eval": r"#eval", "elab": r"^\s*(local\s+|scoped\s+)?elab(_rules)?\b",
    "macro": r"^\s*(local\s+|scoped\s+)?macro(_rules)?\b", "syntax": r"^\s*(local\s+|scoped\s+)?syntax\b",
    "initialize": r"\b(builtin_)?initialize\b", "debug option": r"set_option\s+debug\.",
    "trust option": r"set_option\s+trust", "import Lean": r"^\s*import\s+Lean\b",
}


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return re.sub(r"--[^\n]*", " ", src)


def module_of(rel: str) -> str:
    parts = rel[:-5].split("/") if rel.endswith(".lean") else rel.split("/")
    q = [p if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", p) else f"«{p}»" for p in parts]
    return "FormalConjectures." + ".".join(q)


def run(cmd, timeout):
    try:
        r = subprocess.run(cmd, cwd=FC, capture_output=True, text=True, timeout=timeout)
        return r.returncode, (r.stdout + r.stderr)
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        return 124, out + f"\n[timeout after {timeout}s]"


def tail(s, n=12000):
    return s if len(s) <= n else "...\n" + s[-n:]


def write(rec):
    (OUT / f"{rec['id']}.json").write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding="utf-8")


cands = []
for meta_path in sorted(CANDS.glob("*.json")):
    cid = meta_path.stem
    rec = {"id": cid}
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        src = (CANDS / f"{cid}.lean").read_text(encoding="utf-8")
    except Exception as e:
        rec.update(ok=False, stage="input", error=repr(e)); write(rec); continue
    rec["meta"] = meta
    body = strip_comments(src)
    hits = [k for k, pat in BANNED.items() if re.search(pat, body, flags=re.M)]
    if hits:
        rec.update(ok=False, stage="ban", error="banned constructs: " + ", ".join(hits)); write(rec); continue
    (FC / "Swarm").mkdir(exist_ok=True)
    (FC / "Swarm" / f"C{cid}.lean").write_text(src, encoding="utf-8")
    cands.append((cid, meta, rec))

targets = sorted({module_of(m["problem"]) for _, m, _ in cands if m.get("problem")})
if targets:
    code, out = run(["lake", "build", *targets], 3600)
    (OUT / "_targets.log").write_text(tail(out, 60000), encoding="utf-8")


def check(item):
    cid, meta, rec = item
    code, out = run(["lake", "build", f"Swarm.C{cid}"], 2400)
    rec["build_log"] = tail(out)
    if code != 0:
        rec.update(ok=False, stage="build"); write(rec); return rec
    res_path = OUT / f"{cid}.checker.json"
    code, out = run(["lake", "env", "lean", "--run", "SwarmChecker/Checker.lean", f"Swarm.C{cid}",
                     meta["target"], meta.get("mode", "proof"), meta.get("answer_const", "-"), str(res_path)], 1200)
    rec["checker_log"] = tail(out, 4000)
    try:
        res = json.loads(res_path.read_text(encoding="utf-8"))
    except Exception:
        res = {"ok": False, "error": "checker produced no result"}
    rec.update(checker=res, ok=bool(res.get("ok")), stage="checked" if res.get("ok") else "checker")
    if rec["ok"]:
        code, out = run(["lake", "env", "leanchecker", f"Swarm.C{cid}"], 2400)
        rec["replay"] = "ok" if code == 0 else tail(out, 4000)
        if code != 0:
            rec.update(ok=False, stage="replay", error="independent kernel replay failed")
    write(rec)
    return rec


with cf.ThreadPoolExecutor(max_workers=3) as ex:
    done = list(ex.map(check, cands))

summary = [{"id": r["id"], "ok": r.get("ok"), "stage": r.get("stage"), "target": (r.get("meta") or {}).get("target")}
           for r in done] + [json.loads(p.read_text(encoding="utf-8")) for p in OUT.glob("*.json")
                             if p.stem not in {c[0] for c in cands} and not p.stem.endswith(".checker") and p.stem != "summary"]
(OUT / "summary.json").write_text(json.dumps(summary, indent=1, ensure_ascii=False), encoding="utf-8")
for s in summary:
    print(("PASS " if s.get("ok") else "FAIL ") + str(s.get("id")) + " " + str(s.get("stage")) + " " + str(s.get("target")))
