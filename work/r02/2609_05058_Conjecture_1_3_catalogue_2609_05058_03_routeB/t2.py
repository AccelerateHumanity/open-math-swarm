# test twin lemmas on random K
from rig import *
import random, sys
def excess(n, E, d): return len(E) - (d*n - d*(d+1)//2)
rng = random.Random(int(sys.argv[1]))
bad = 0; tested = 0
for it in range(int(sys.argv[2])):
    m = rng.randint(2, 10); p = rng.random()
    K = [(u,v) for u in range(m) for v in range(u+1,m) if rng.random() < p]
    for typ in ("C3", "C4"):
        if typ == "C3":
            a, b, c = m, m+1, m+2
            H = K + [(u,a) for u in range(m)] + [(u,b) for u in range(m)]
            nH = m+2
            Hc = H + [(u,c) for u in range(m)]
        else:
            a, b, c, d = m, m+1, m+2, m+3
            H = K + [(u,x) for u in range(m) for x in (a,b,c)] + [(a,c)]
            nH = m+3
            Hc = H + [(u,d) for u in range(m)] + [(b,d)]
        D = rig(nH, H, seed=it)
        if nH <= D+1: continue
        x = excess(nH, H, D)
        if x < 2: continue
        tested += 1
        ok = is_rigid(nH+1, Hc, D+1, seed=it) or is_rigid(nH+1, Hc, D+1, seed=it+777)
        if not ok:
            bad += 1
            print("FAIL", typ, m, K, "D", D, "excess", x, flush=True)
print("tested", tested, "bad", bad)
