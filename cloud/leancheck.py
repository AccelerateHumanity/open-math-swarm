"""Compile and check one candidate proof on this machine.

Quick look at compiler output (no verdict):
  python3 cloud/leancheck.py --probe FILE.lean
Full check, the same steps as the public CI (checker/ci_check.py):
  python3 cloud/leancheck.py --slice NAME --lean FILE.lean --target Erdos123.erdos_123 \
      --problem ErdosProblems/123.lean [--mode proof|disproof|answer] [--answer-const NAME]
A conjecture that is not in Formal Conjectures, stated in the file itself as `def Statement : Prop`:
  python3 cloud/leancheck.py --slice NAME --lean FILE.lean --own "arXiv:2603.16004, Conjecture 2.9" [--mode disproof]
Prints PASS or FAIL. Accepted files are kept in work/NAME/accepted/<id>.lean and .json.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
from run import take_slot  # noqa: E402

LAB = pathlib.Path(os.environ.get("SWARM_LAB", pathlib.Path.home() / "lab"))
FC = LAB / "fc"
os.environ["PATH"] = f"{pathlib.Path.home()}/.elan/bin:" + os.environ["PATH"]
RAM = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
SLOTS = max(1, min((os.cpu_count() or 4) // 2, int(RAM // 5)))

ap = argparse.ArgumentParser()
ap.add_argument("--probe")
ap.add_argument("--slice", default="local")
ap.add_argument("--lean")
ap.add_argument("--target")
ap.add_argument("--problem")
ap.add_argument("--mode", default="proof", choices=["proof", "disproof", "answer"])
ap.add_argument("--answer-const")
ap.add_argument("--own", metavar="SOURCE", help="where the conjecture stated in the file comes from")
a = ap.parse_args()

if not (FC / ".lake/build/lib/lean/FormalConjecturesUtil.olean").exists():
    # Mathlib is still being compiled from source here; a second lake build would fight with it.
    sys.exit("LEAN NOT READY: Mathlib is still being compiled on this machine. Do not wait and do not run lake "
             "yourself. Save the Lean file as a draft (lean_status draft, with lean_path); it is checked later.")

# Two Lean processes share 16 GB here: one with a huge `decide` must fail by itself, not take the machine down.
CAP_GB = 6.5
CAPPED = []


def watch_memory():
    """Stop any Lean process below this one whose private memory passes the cap."""
    while True:
        time.sleep(1)
        info = {}
        for d in pathlib.Path("/proc").iterdir():
            if d.name.isdigit():
                try:
                    f = dict(l.split(":", 1) for l in (d / "status").read_text().splitlines())
                    info[int(d.name)] = (int(f["PPid"]), int(f.get("RssAnon", "0").split()[0]) / 2**20)
                except (OSError, KeyError, ValueError):
                    pass
        for pid, (_, gb) in info.items():
            q = pid
            while q in info and q != os.getpid():
                q = info[q][0]
            if q == os.getpid() and pid != q and gb > CAP_GB:
                CAPPED.append(pid)
                print(f"MEMORY: Lean passed {CAP_GB} GB and was stopped. Split a large decide into lemmas.", flush=True)
                try:
                    os.kill(pid, signal.SIGKILL)
                except OSError:
                    pass


threading.Thread(target=watch_memory, daemon=True).start()
slot = take_slot("lean", SLOTS, 3000)
if slot is None:
    sys.exit("BUSY: no free Lean slot after 50 minutes; try again")

if a.probe:
    src = pathlib.Path(a.probe).resolve()
    mods = re.findall(r"^\s*import\s+(FormalConjectures\S*)", src.read_text(encoding="utf-8"), flags=re.M)
    if mods:
        r = subprocess.run(["lake", "build", *mods], cwd=FC, capture_output=True, text=True, timeout=3000)
        if r.returncode:
            sys.exit("IMPORT FAILED\n" + (r.stdout + r.stderr)[-4000:])
    try:
        r = subprocess.run(["lake", "env", "lean", str(src)], cwd=FC, capture_output=True, text=True, timeout=1200)
    except subprocess.TimeoutExpired:
        sys.exit("PROBE: stopped after 20 minutes")
    out = r.stdout + r.stderr
    print(f"PROBE exit {r.returncode}\n" + (out if len(out) < 14000 else out[:9000] + "\n...\n" + out[-4500:]))
    sys.exit(r.returncode)

if not (a.lean and (a.own or (a.target and a.problem))):
    sys.exit("--lean and either --own or --target with --problem are required")
src = pathlib.Path(a.lean).read_text(encoding="utf-8")
if re.search(r"/root/|/home/|/tmp/", src + (a.own or "")):
    sys.exit("FAIL: submitted files become public; remove local paths from the file")
if a.own:
    if a.mode == "answer" or not re.search(r"\bdef\s+Statement\s*:\s*Prop\b", src):
        sys.exit("FAIL: with --own the file must contain `def Statement : Prop := ...` in namespace Swarm, and the "
                 "mode is proof or disproof")
    meta = {"target": "Swarm.Statement", "mode": "own" if a.mode == "proof" else "own-disproof", "source": a.own}
else:
    meta = {"target": a.target, "problem": a.problem, "mode": a.mode}
if a.answer_const:
    meta["answer_const"] = a.answer_const
stem = "own_" + a.own[:40] if a.own else re.sub(r"\.lean$", "", a.problem)
stem = re.sub(r"[^A-Za-z0-9]+", "_", stem).strip("_")
cid = stem + "_" + hashlib.sha256((src + json.dumps(meta, sort_keys=True)).encode()).hexdigest()[:8]
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t)
    (t / "c").mkdir()
    (t / "c" / f"{cid}.lean").write_text(src, encoding="utf-8")
    (t / "c" / f"{cid}.json").write_text(json.dumps(meta), encoding="utf-8")
    log = subprocess.run([sys.executable, str(REPO / "checker" / "ci_check.py"), str(FC), str(t / "c"), str(t / "o")],
                         capture_output=True, text=True)
    f = t / "o" / f"{cid}.json"
    if not f.exists():
        sys.exit("CHECKER ERROR\n" + (log.stdout + log.stderr)[-4000:])
    rec = json.loads(f.read_text(encoding="utf-8"))
(FC / "Swarm" / f"C{cid}.lean").unlink(missing_ok=True)
if rec.get("ok") and rec.get("replay") == "ok":
    d = REPO / "work" / a.slice / "accepted"
    d.mkdir(parents=True, exist_ok=True)
    shutil.copy(a.lean, d / f"{cid}.lean")
    (d / f"{cid}.json").write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding="utf-8")
    c = rec.get("checker") or {}
    print(f"PASS id={cid}\naxioms: {c.get('axioms')}\nchecked type: {c.get('checked_type')}")
    if c.get("answer"):
        print("answer:", c["answer"])
    sys.exit(0)
c = rec.get("checker") or {}
print(f"FAIL id={cid} stage={rec.get('stage')} {rec.get('error') or c.get('error') or ''}")
print((rec.get("build_log") or rec.get("checker_log") or "")[-9000:])
sys.exit(1)
