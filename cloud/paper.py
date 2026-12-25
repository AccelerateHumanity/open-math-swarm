"""Get arXiv papers as PDF and plain text.

Usage: python3 cloud/paper.py 2611.27370 [more numbers] [--grep conjecture] [--statements]
Takes the newest version from arXiv's public bulk copy on Google Cloud Storage (gs://arxiv-dataset, see
https://info.arxiv.org/help/bulk_data.html) and prints the paths of the PDF and of its text, which are kept in
$SWARM_LAB/papers. Read the text for searching; read the PDF's pages where a formula matters. --grep prints the
passages around a word, --statements every numbered conjecture, question and open problem and the sentences
that leave something open.
"""
import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import urllib.parse
import urllib.request

BUCKET = "arxiv-dataset"
DIR = pathlib.Path(os.environ.get("SWARM_LAB", pathlib.Path.home() / "lab")) / "papers"


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "open-math-swarm/1.0"})
    with urllib.request.urlopen(req, timeout=90) as r:
        return r.read()


def newest(number):
    """Object name of the newest version, or None."""
    if "/" in number:  # old numbers such as math/0701001
        archive, n = number.split("/")
        prefix = f"arxiv/{archive.split('.')[0]}/pdf/{n[:4]}/{n}v"
    else:
        prefix = f"arxiv/arxiv/pdf/{number[:4]}/{number}v"
    q = urllib.parse.urlencode({"prefix": prefix, "fields": "items(name,size)"})
    items = json.loads(get(f"https://storage.googleapis.com/storage/v1/b/{BUCKET}/o?{q}")).get("items", [])
    return max((x["name"] for x in items), key=lambda s: int(re.search(r"v(\d+)\.pdf$", s)[1]), default=None)


HEAD = re.compile(r"^\s*(?:Open |OPEN )?(?:Conjectures?|CONJECTURES?|Questions?|QUESTIONS?|Problems?|PROBLEMS?)\s*(?:(?:[A-Z]?\d+(?:\.\d+)*|[A-Z])\s*(?:[.:(\[]|$|[A-Z])|[.:(\[]|$)")
LOOSE = re.compile(r"\b(we (?:also |further |therefore |thus )?(?:conjecture|ask|wonder|pose|believe that)|it would be (?:very |also )?interesting|remains? (?:widely |wide |an )?open|is (?:still )?(?:open|unknown|not known)|open (?:problem|question)s?|natural (?:question|problem)|we do not know|(?:is it|does|do|can) [^.?]{12,200}\?)", re.I)


def statements(body, limit=9000):
    """Numbered conjectures, questions and problems with their text, then sentences that leave something open."""
    cut = re.search(r"\n\s*(References|Bibliography|REFERENCES)\s*\n", body[len(body) // 3:])
    L = (body[:len(body) // 3 + cut.start()] if cut else body).splitlines()
    out, last = [], -1
    for i, line in enumerate(L):
        if i > last and HEAD.match(line) and len(line) < 400:
            last = min(len(L), i + 11)
            out.append(f"[line {i + 1}] " + " ".join(x.strip() for x in L[i:last] if x.strip())[:900])
    loose = []
    for i, line in enumerate(L):
        if LOOSE.search(line + " " + (L[i + 1] if i + 1 < len(L) else "")) and not any(abs(i - j) < 5 for j in loose):
            loose.append(i)
    out += [f"[line {i + 1}] ..." + " ".join(x.strip() for x in L[max(0, i - 1):i + 4] if x.strip())[:420] for i in loose]
    t = "\n".join(out)
    return t[:limit] + (f"\n(cut; {len(t)} characters in all, read the text file)" if len(t) > limit else "") or "(none found)"


def text(pdf, txt):
    if shutil.which("pdftotext"):
        subprocess.run(["pdftotext", "-enc", "UTF-8", str(pdf), str(txt)], check=True)
        return
    try:
        import pymupdf
    except ImportError:
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "pymupdf"], check=True)
        import pymupdf
    with pymupdf.open(pdf) as d:
        txt.write_text("\f".join(p.get_text() for p in d), encoding="utf-8")


ap = argparse.ArgumentParser()
ap.add_argument("numbers", nargs="+")
ap.add_argument("--grep")
ap.add_argument("--statements", action="store_true")
a = ap.parse_args()
DIR.mkdir(parents=True, exist_ok=True)
missing = 0
for raw in a.numbers:
    number = re.sub(r"v\d+$", "", raw.replace("arXiv:", "").strip())
    stem = number.replace("/", "_")
    old = sorted(DIR.glob(stem + "v*.txt"))
    if old:
        txt = old[-1]
        pdf = txt.with_suffix(".pdf")
    else:
        name = newest(number)
        if not name:
            missing += 1
            print(f"{number}: not in the bulk copy (it lags by one to two weeks). Use WebSearch for extracts, and "
                  "say that you did not read the paper.")
            continue
        version = re.search(r"v\d+\.pdf$", name)[0]
        pdf = DIR / (stem + version)
        txt = pdf.with_suffix(".txt")
        part = DIR / f"{stem}.{os.getpid()}.part"
        part.write_bytes(get(f"https://storage.googleapis.com/{BUCKET}/{urllib.parse.quote(name)}"))
        os.replace(part, pdf)
        text(pdf, txt)
    body = txt.read_text(encoding="utf-8", errors="replace")
    print(f"{number}: {pdf} ({body.count(chr(12)) or 1} pages)\n  text: {txt} ({len(body.splitlines())} lines)")
    if a.grep:
        L = body.splitlines()
        shown = -1
        for i, line in enumerate(L):
            if a.grep.lower() in line.lower() and i > shown:
                shown = min(len(L), i + 14)
                print(f"  --- line {i + 1}\n" + "\n".join("  " + s for s in L[max(0, i - 3):shown]))
    if a.statements:
        print(statements(body))
sys.exit(1 if missing == len(a.numbers) else 0)
