# Lemma C3/C4 test: G0 non-complete, d0=rig(G0); G=G0 v X (X = complement of C3 / C4).
# claim: G is d-rigid for d = min(d0+|X|, M'(G)) where M' = largest d with count satisfied
from rig import *
import random, sys
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); mmax = int(sys.argv[3])
bad = 0; cnt = {}
for it in range(N):
    m = rng.randint(2, mmax); p = rng.choice([rng.random(), 0.7+0.3*rng.random()])
    K = [(u,v) for u in range(m) for v in range(u+1,m) if rng.random() < p]
    if len(K) == m*(m-1)//2: continue
    d0 = rig(m, K, seed=it)
    for typ in ("C3","C4"):
        if typ == "C3":
            n = m+3; E = K + [(u,m+i) for u in range(m) for i in range(3)]; t=3
        else:
            n = m+4; E = K + [(u,m+i) for u in range(m) for i in range(4)] + [(m,m+2),(m+1,m+3)]; t=4
        d = min(d0+t, maxwell(n, len(E)))
        ok = is_rigid(n, E, d, seed=it) or is_rigid(n, E, d, seed=it+99)
        x0 = len(K) - (d0*m - d0*(d0+1)//2)
        key = (typ, d-d0, min(x0,5)); cnt[key] = cnt.get(key,0)+1
        if not ok:
            bad += 1; print("FAIL", typ, "m", m, "d0", d0, "x0", x0, "d", d, K, flush=True)
print("bad", bad); print(sorted(cnt.items()))
