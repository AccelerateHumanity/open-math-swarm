import json, os, re, shutil, subprocess, sys, time
i = int(sys.argv[1]); L = json.load(open('shards.json'))[i]; P = json.load(open('papers.json', encoding='utf-8')); t0 = time.time()
NUM = re.compile(rb'(?<!\d)(?=(\d{4})[._\- ]?(\d{4,5})(?!\d))\d{4}')
norm = lambda s: re.sub(rb'[^a-z0-9]+', b' ', s.lower())
key = {a.replace('.', '').encode(): a for a in P}; tit = {}
for a, t in P.items():
    w = norm(re.sub(r'\$[^$]*\$', ' ', t).encode()).split()
    if len(w) >= 4: tit.setdefault(b' '.join(w[:4]), []).append((a, b' '.join(w)[:48].strip()))
SKIP = ('.png', '.jpg', '.jpeg', '.pdf', '.gz', '.zip', '.zst', '.olean', '.gif', '.mp4')
out, bad = {}, []
for r in L:
    if time.time() - t0 > 19000: bad.append((r, 'no time')); continue
    d = 'c'; shutil.rmtree(d, ignore_errors=True)
    for k in range(4):
        shutil.rmtree(d, ignore_errors=True)
        try: q = subprocess.run(['git', 'clone', '-q', '--depth', '1', *(['--filter=blob:limit=600k'] if k % 2 else []), f'https://github.com/{r}.git', d], capture_output=True, text=True, timeout=3000, env={**os.environ, 'GIT_LFS_SKIP_SMUDGE': '1', 'GIT_TERMINAL_PROMPT': '0'})
        except subprocess.TimeoutExpired: q = None; continue
        if not q.returncode: break
        print(r, 'try', k, q.stderr[-200:], flush=True); time.sleep(120 * (k + 1))
    if q is None: bad.append((r, 'timeout')); continue
    if q.returncode: bad.append((r, q.stderr[-160:])); continue
    n = 0
    for dp, dn, fn in os.walk(d):
        if '.git' in dn: dn.remove('.git')
        for f in fn:
            p = os.path.join(dp, f); rel = p[len(d) + 1:]; path = rel.encode('utf-8', 'replace'); n += 1
            if os.path.islink(p) or not os.path.exists(p) or os.path.getsize(p) > 5_000_000 or f.lower().endswith(SKIP): b = b''
            else: b = open(p, 'rb').read()
            got = {}
            for m in NUM.finditer(path):
                a = key.get(m[1] + m[2])
                if a: got.setdefault(a, ('path', ''))
            for m in NUM.finditer(b):
                a = key.get(m[1] + m[2])
                if a and got.get(a, ('path', ''))[0] == 'path': got[a] = ('number', b[max(0, m.start() - 150):m.end() + 250].decode('utf-8', 'replace'))
            if len(b) > 40:
                flat = norm(b); w = flat.split()
                for k4 in {b' '.join(x) for x in zip(w, w[1:], w[2:], w[3:])} & tit.keys():
                    for a, t in tit[k4]:
                        k = flat.find(t)
                        if k >= 0 and a not in got: got[a] = ('title', flat[max(0, k - 150):k + 300].decode('utf-8', 'replace'))
            for a, (how, s) in got.items():
                h = out.setdefault(a, {}).setdefault(r, {'files': 0, 'hits': []}); h['files'] += 1
                if len(h['hits']) < 25: h['hits'].append([rel, how, re.sub(r'\s+', ' ', s)])
    print(r, n, 'files', flush=True)
json.dump({'hits': out, 'failed': bad, 'repos': len(L)}, open(f'hits-{i}.json', 'w', encoding='utf-8'), ensure_ascii=False); print('failed', bad)
