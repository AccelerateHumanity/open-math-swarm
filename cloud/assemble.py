"""Put a Lean proof together from pieces, so that many agents can work on one theorem at the same time.

A folder DIR holds
  00_defs.lean         `open` lines, definitions with docstrings, `def Statement : Prop := ...`
  10_name.lean ...     one stub per file: docstring and one lemma that ends in `:= by` and `sorry`; the number gives the order
  99_main.lean         `theorem solution : Statement := by ...` (or `¬ Statement`), proved from the lemmas
  proved/10_name.lean  the same lemma with its proof, after any helper lemmas it needs
No file has an `import`, `namespace Swarm` or `end Swarm` line: this script adds them.

  python3 cloud/assemble.py DIR                     state: which pieces are proved, which are open
  python3 cloud/assemble.py DIR --skeleton          definitions, all stubs, main theorem  -> DIR/build/skeleton.lean
  python3 cloud/assemble.py DIR --piece 10_name     stubs before it, then the proved piece -> DIR/build/10_name.lean
  python3 cloud/assemble.py DIR --full              everything proved                      -> DIR/build/full.lean
Add --probe to compile the file at once (cloud/leancheck.py --probe).
"""
import argparse
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument("dir")
ap.add_argument("--skeleton", action="store_true")
ap.add_argument("--piece")
ap.add_argument("--full", action="store_true")
ap.add_argument("--probe", action="store_true")
a = ap.parse_args()
D = pathlib.Path(a.dir).resolve()
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|elab|macro|syntax|implemented_by|csimp)\b")


def strip(t):
    """Without comments."""
    out, i, d = [], 0, 0
    while i < len(t):
        if t.startswith("/-", i):
            d += 1; i += 2
        elif d and t.startswith("-/", i):
            d -= 1; i += 2
        elif d:
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i); i = len(t) if j < 0 else j
        else:
            out.append(t[i]); i += 1
    return "".join(out)


def read(p):
    t = p.read_text(encoding="utf-8")
    if re.search(r"^\s*(import\s|namespace Swarm\s*$|end Swarm\s*$)", t, flags=re.M):
        sys.exit(f"{p.name}: remove the import, `namespace Swarm` and `end Swarm` lines, this script adds them")
    return t.strip() + "\n"


def head(t):
    """The declaration of a stub up to its `:=`, whitespace normalized."""
    m = re.search(r"((?:theorem|lemma)\s.*?):=\s*by\s+sorry\s*$", strip(t).strip(), flags=re.S)
    return re.sub(r"\s+", " ", m[1]).strip() if m else None


names = sorted(p.stem for p in D.glob("[0-9]*.lean"))
if not names or names[0] != "00_defs":
    sys.exit("00_defs.lean is missing")
pieces = [n for n in names if n not in ("00_defs", "99_main")]
stub = {n: read(D / f"{n}.lean") for n in names}
bad = [n for n in pieces if head(stub[n]) is None]
if bad:
    sys.exit("each piece file needs exactly one lemma that ends in `:= by` and `sorry`: " + ", ".join(bad))


def proof(n):
    """The proved version, or the reason why it cannot be used."""
    p = D / "proved" / f"{n}.lean"
    if not p.exists():
        return None, "open"
    t = read(p)
    s = strip(t)
    if BAD.search(s):
        return None, "the proved file contains " + BAD.search(s)[1]
    if head(stub[n]) not in re.sub(r"\s+", " ", s):
        return None, "the proved file does not state the lemma exactly as the stub does"
    return t, "proved"


def write(name, parts):
    b = D / "build"
    b.mkdir(exist_ok=True)
    f = b / f"{name}.lean"
    f.write_text("import Mathlib\n\nnamespace Swarm\n\n" + "\n".join(parts) + "\nend Swarm\n", encoding="utf-8")
    print("written", f, sum(x.count("\n") for x in parts), "lines")
    if a.probe:
        sys.exit(subprocess.run([sys.executable, str(HERE / "leancheck.py"), "--probe", str(f)]).returncode)


if a.skeleton:
    write("skeleton", [stub[n] for n in names])
elif a.piece:
    n = a.piece.replace(".lean", "")
    if n not in pieces:
        sys.exit("no such piece; there are " + ", ".join(pieces))
    t, why = proof(n)
    if t is None:
        sys.exit(f"{n}: {why}")
    write(n, [stub["00_defs"]] + [stub[m] for m in pieces if m < n] + [t])
elif a.full:
    got = {n: proof(n) for n in pieces}
    left = [f"{n} ({w})" for n, (t, w) in got.items() if t is None]
    if left:
        sys.exit("not yet proved: " + ", ".join(left))
    if "99_main" not in stub or BAD.search(strip(stub["99_main"])):
        sys.exit("99_main.lean is missing or not proved")
    write("full", [stub["00_defs"]] + [got[n][0] for n in pieces] + [stub["99_main"]])
else:
    for n in pieces:
        print(f"{n}: {proof(n)[1]}")
    print("99_main:", "missing" if "99_main" not in stub else "not proved" if BAD.search(strip(stub["99_main"])) else "proved from the pieces")
