"""Has it been done before? One call that asks the places where solutions of open problems get posted.

Usage: python -I -X utf8 prior.py --arxiv 2603.16004 --words "permutation avoidance game" ["reverse strategy pattern avoidance" ...]
       python -I -X utf8 prior.py --words "weakly Whyburn function space Polish"
       python -I -X utf8 prior.py --name Erdos123.erdos_123 --words "Erdős problem 123" "sums of three coprime powers"
       python -I -X utf8 prior.py --arxiv 2506.23355 --authors Sagan Sundaram --words "ordered set partitions shellable"
--authors are the surnames of the source paper's authors (always give them: the archive of Zixuan He names its sources that way);
--arxiv is the number of the paper that states the problem; --name the Lean statement in Formal Conjectures; each --words entry is one search phrase (2 to 6 words, 1 to 4 phrases).
Asks: GitHub issues, pull requests and repositories (Open Math Agents, Goldbach, Formal Conjectures and all others), Zenodo,
the Palomar registry, papers citing the source (Semantic Scholar), and our local copy of recent arXiv abstracts that mention conjectures or open questions.
Requests are spaced for the whole swarm and answers are cached for 12 hours.
"""
import argparse, gzip, hashlib, json, lzma, math, os, pathlib, re, shutil, subprocess, sys, time, unicodedata, urllib.parse, urllib.request
try:
    import msvcrt
    lock = lambda f: msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1); unlock = lambda f: msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
except ImportError:
    import fcntl
    lock = lambda f: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); unlock = lambda f: fcntl.flock(f, fcntl.LOCK_UN)
ROOT = pathlib.Path(__file__).resolve().parent.parent; CACHE = pathlib.Path.home() / "lab" / "prior_cache"; CACHE.mkdir(parents=True, exist_ok=True)
GAP = {"github": 0.5 if shutil.which("gh") else 6.5, "zenodo": 1.5, "palomar": 1.0, "s2": 3.2}
STOP = set("the a an of for in on and or to with is are be that this all any every from by at as its it conjecture problem question open".split())


def slot(svc):
    """Wait for this service's turn (one queue for all agents on this machine)."""
    with open(CACHE / f"{svc}.lock", "a+b") as f:
        for _ in range(600):
            try: f.seek(0); lock(f); break
            except OSError: time.sleep(0.2)
        try:
            t = CACHE / f"{svc}.last"; last = float(t.read_text()) if t.exists() else 0
            time.sleep(max(0, min(30, last + GAP[svc] - time.time()))); t.write_text(str(time.time()))
        finally:
            f.seek(0)
            try: unlock(f)
            except OSError: pass


def ask(svc, key, fn):
    p = CACHE / (svc + "_" + hashlib.sha1(key.encode()).hexdigest()[:16] + ".json")
    if p.exists() and time.time() - p.stat().st_mtime < 43200: return json.loads(p.read_text(encoding="utf-8"))
    err = None
    for i in range(3):
        slot(svc)
        try:
            v = fn(); t = p.with_suffix(f".{os.getpid()}.tmp"); t.write_text(json.dumps(v, ensure_ascii=False), encoding="utf-8"); os.replace(t, p); return v
        except Exception as e:
            err = e
            if "Tunnel connection failed: 403" in str(e): return {"error": "host blocked on this machine: NOT SEARCHED"}
            time.sleep(4 * (i + 1))
    return {"error": repr(err)[:200]}


def web(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "open-math-swarm/1.0"}), timeout=40) as r: return json.loads(r.read())


FIELDS = {"issues": ("ISSUE", "__typename ... on Issue { number title url createdAt state repository { nameWithOwner } } ... on PullRequest { number title url createdAt state merged repository { nameWithOwner } }"),
          "repositories": ("REPOSITORY", "... on Repository { nameWithOwner description createdAt url }")}


def gql(kind, q, n):
    """GitHub search through GraphQL: 5,000 requests an hour instead of 30 a minute."""
    ty, fields = FIELDS[kind]
    r = subprocess.run(["gh", "api", "graphql", "-F", f"n={n}", "-f", f"q={q}", "-f", "query=query($q: String!, $n: Int!) { search(query: $q, type: %s, first: $n) { nodes { %s } } }" % (ty, fields)], capture_output=True, timeout=60)
    if r.returncode: raise RuntimeError(r.stderr.decode("utf-8", "replace")[:200])
    N = [x for x in json.loads(r.stdout)["data"]["search"]["nodes"] if x]
    if kind == "repositories": return [{"full_name": x["nameWithOwner"], "description": x["description"], "created_at": x["createdAt"], "html_url": x["url"]} for x in N]
    return [{"repository_url": "repos/" + x["repository"]["nameWithOwner"], "number": x["number"], "title": x["title"], "html_url": x["url"], "created_at": x["createdAt"], "state": x["state"].lower(), **({"pull_request": {"merged_at": x["createdAt"] if x.get("merged") else None}} if x["__typename"] == "PullRequest" else {})} for x in N]


def gh(kind, q, n=15):
    if shutil.which("gh"):
        try: return gql(kind, q, n)
        except Exception: pass  # not signed in on this machine: use the public search below
    if not shutil.which("gh"): return web(f"https://api.github.com/search/{kind}?" + urllib.parse.urlencode({"q": q, "per_page": n}))["items"]
    r = subprocess.run(["gh", "api", "-X", "GET", f"search/{kind}", "-f", f"q={q}", "-f", f"per_page={n}"], capture_output=True, timeout=60)
    if r.returncode: raise RuntimeError(r.stderr.decode("utf-8", "replace")[:200])
    return json.loads(r.stdout)["items"]


issues = lambda q: ask("github", "i" + q, lambda: [{"where": x["repository_url"].split("repos/")[1], "n": x["number"], "kind": "PR" if "pull_request" in x else "issue", "state": "merged" if (x.get("pull_request") or {}).get("merged_at") else x["state"], "date": x["created_at"][:10], "title": x["title"][:160], "url": x["html_url"]} for k in ("is:issue", "is:pull-request") for x in gh("issues", q + " " + k)])
repos = lambda q: ask("github", "r" + q, lambda: [{"where": x["full_name"], "date": x["created_at"][:10], "title": (x["description"] or "")[:200], "url": x["html_url"]} for x in gh("repositories", q, 8)])
zen = lambda q: ask("zenodo", q, lambda: [{"date": h["metadata"].get("publication_date"), "title": h["metadata"]["title"][:220], "url": h["links"].get("self_html")} for h in web("https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": q, "size": 8, "sort": "bestmatch"}))["hits"]["hits"]])


MATHY = re.compile(r"math|conject|proof|prove|lean|erdos|goldbach|topolog|oeis|formal|palomar|theorem|omega-institute|combinat|algebra|number-theor", re.I)
qw = lambda q: {w for w in re.findall(r"[a-z][a-z\-]{2,}", q.lower())} - STOP


def close(q, rows, need=.5):
    """Keyword hits only if the title shares enough words with the query (searches return much unrelated text)."""
    if isinstance(rows, dict): return rows
    w = qw(q); return [x for x in rows if sum(v[:5] in x["title"].lower() for v in w) >= max(1, need * len(w)) and (MATHY.search(x.get("where", "math")) or sum(v[:5] in x["title"].lower() for v in w) >= .8 * len(w))]


def palomar(q):
    def f():
        d = web("https://data.palomar-registry.org/api/v1/results?" + urllib.parse.urlencode({"q": q})); e = d if isinstance(d, list) else next((d[k] for k in ("results", "entries", "items", "data") if isinstance(d.get(k), list)), [])
        return [{"id": x.get("id") or x.get("registry_id") or x.get("palomar_id"), "title": str(x.get("title") or x.get("name"))[:200], "by": ", ".join(y.get("name", "") for y in x.get("authors") or [])[:80], "abstract": str(x.get("abstract") or "")[:300], "url": "https://palomar-registry.org/" + str(x.get("path") or "")} for x in e[:8]]
    return ask("palomar", q, f)


cites = lambda a: ask("s2", a, lambda: [{"date": (x["citingPaper"].get("publicationDate") or str(x["citingPaper"].get("year"))), "title": (x["citingPaper"].get("title") or "")[:200], "url": "arXiv:" + (x["citingPaper"].get("externalIds") or {}).get("ArXiv", "-")} for x in web(f"https://api.semanticscholar.org/graph/v1/paper/arXiv:{a}/citations?fields=title,year,publicationDate,externalIds&limit=100")["data"]])


def local(words, skip):
    """Best matches among the arXiv abstracts we hold (papers that mention conjectures or open questions)."""
    q = {w for x in words for w in re.findall(r"[a-z][a-z\-]{2,}", x.lower())} - STOP
    if not q: return []
    stem = lambda w: re.sub(r"(ies|es|s|ing|ed)$", "", w)
    q = {stem(w) for w in q}; docs = []
    for f in (ROOT / "data" / "arxiv").glob("*.json"):
        try: docs += json.loads(f.read_text(encoding="utf-8"))
        except Exception: pass
    df, hit = dict.fromkeys(q, 0), []
    for r in docs:
        t = {stem(w) for w in re.findall(r"[a-z][a-z\-]{2,}", (r["title"] + " " + r["abstract"]).lower())}; m = q & t
        for w in m: df[w] += 1
        if m and not r["id"].startswith(skip or "-"): hit.append((m, r))
    idf = {w: math.log((len(docs) + 1) / (df[w] + 1)) for w in q}; tot = sum(idf.values()) or 1
    hit.sort(key=lambda x: -sum(idf[w] for w in x[0]))
    return [{"date": r["date"], "title": r["title"][:180], "url": "arXiv:" + r["id"], "match": round(sum(idf[w] for w in m) / tot, 2), "abstract": r["abstract"][:330]} for m, r in hit[:7] if sum(idf[w] for w in m) / tot > .45]


def trackers(kind, key):
    """Our copy (25 December 2026) of public lists of solved problems: Left to Solve, ProofXiv, VibeMathed, qed.bot, MathDB and others."""
    for p, op in ((ROOT / "cloud" / "known.json.gz", gzip.open), (ROOT / "data" / "known.json", open)):
        if p.exists():
            with op(p, "rt", encoding="utf-8") as f: rows = json.load(f)[kind].get(key, [])
            rows = [x if isinstance(x, dict) else dict(zip(("source", "status", "note", "url"), x)) for x in rows]
            return [{"source": x["source"], "status": x.get("status"), "note": (x.get("note") or "")[:260], "url": x.get("url")} for x in rows]
    return []


def archive(names, words):
    """Zixuan He's archive: 10,291 short papers (Zenodo, 30 November to 18 December 2026), each answering a question of some paper. The abstracts name the source by author, section and number."""
    p = ROOT / "cloud" / "archive_he.json.xz"
    if not p.exists(): return []
    fold = lambda x: "".join(c for c in unicodedata.normalize("NFKD", x.replace("ł", "l").replace("ø", "o").replace("ß", "ss")) if not unicodedata.combining(c)).lower()
    with lzma.open(p, "rt", encoding="utf-8") as f: docs = json.load(f)
    stem = lambda w: re.sub(r"(ies|es|s|ing|ed|able|ability|ity)$", "", w); N = [re.compile(r"\b" + re.escape(fold(n)) + r"\b") for n in names]
    q = {stem(w) for x in words for w in re.findall(r"[a-z][a-z\-]{2,}", x.lower())} - STOP; df, hit = dict.fromkeys(q, 0), []
    for d, date, title, text in docs:
        t = fold(title + " . " + text); w = {stem(v) for v in re.findall(r"[a-z][a-z\-]{2,}", t)} & q; m = [r.search(t) for r in N]
        for v in w: df[v] += 1
        if w or any(m): hit.append((sum(1 for x in m if x), w, d, date, title, text, next((x.start() for x in m if x), 0)))
    idf = {w: math.log((len(docs) + 1) / (df[w] + 1)) for w in q}; tot = sum(idf.values()) or 1
    rank = lambda x: (min(x[0], 2) if len(N) > 1 else x[0] * .8) + sum(idf[w] for w in x[1]) / tot
    hit = sorted((x for x in hit if rank(x) > (.55 if N else .5)), key=rank, reverse=True)[:8]
    return [{"date": x[3], "title": x[4][:180], "url": "https://doi.org/10.5281/zenodo." + x[2], "names": f"{x[0]} of {len(N)} author names" if N else "", "text": (x[5][:260] + " ... " + x[5][max(0, x[6] - 260 - len(x[4])):x[6] + 200 - len(x[4])]) if x[0] else x[5][:420]} for x in hit]


def show(name, rows):
    if isinstance(rows, dict): print(f"## {name}: no answer ({rows['error']})"); return
    print(f"## {name}: {len(rows) or 'nothing'}")
    for x in rows: print("  -", " | ".join(str(v) for v in x.values() if v not in (None, "")))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--arxiv", default=""); ap.add_argument("--words", nargs="*", default=[]); ap.add_argument("--authors", nargs="*", default=[]); ap.add_argument("--name", default="", help="name of the Lean statement, e.g. Erdos123.erdos_123"); a = ap.parse_args()
    num = re.sub(r"v\d+$", "", a.arxiv.replace("arXiv:", "").strip()); words = [w for w in a.words if w.strip()][:4]
    if not (num or words or a.name): ap.error("give --arxiv, --name and/or --words")
    if a.name: n = a.name.replace("«", "").replace("»", ""); show(f"Trackers of solved problems: {n}", trackers("fc", n)); show(f"GitHub issues and pull requests that name {n}", issues(f'"{n}"'))
    if num:
        show(f"Trackers that mention arXiv:{num} (the paper, not always this statement)", trackers("arxiv", num))
        show(f"GitHub issues and pull requests that name {num}", issues(f'"{num}"')); show(f"GitHub repositories that name {num}", repos(num))
        show(f"Zenodo records that name {num}", zen(f'"{num}"')); show(f"Papers citing arXiv:{num}", cites(num))
    for w in words:
        show(f"GitHub issues and pull requests: {w}", close(w, issues(w))); show(f"Zenodo: {w}", close(w, zen(w))); show(f"Palomar registry: {w}", palomar(w))
    if words: show("Recent arXiv papers (local copy) closest to these words", local(words, num))
    if words or a.authors: show("Archive of Zixuan He (local copy; its short papers count as earlier solutions if the argument is complete)", archive([n.split()[-1] for n in a.authors if n.strip()], words))
    print("\nOpen every hit that could settle the statement and check what it really proves. An empty list is not proof of novelty.")
