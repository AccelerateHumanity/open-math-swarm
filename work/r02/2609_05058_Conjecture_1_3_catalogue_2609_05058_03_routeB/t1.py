from rig import *
def parts(n, mn=3):
    def rec(n, mx):
        if n == 0: yield []; return
        for k in range(min(n, mx), mn - 1, -1):
            for r in rec(n - k, k): yield [k] + r
    yield from rec(n, n)
import sys
N = int(sys.argv[1])
for n in range(6, N+1):
    for L in parts(n):
        nn, F = cycles_graph(L)
        E = complement_edges(nn, F)
        M = maxwell(nn, len(E)); R = rig(nn, E, seed=1)
        if R != M: print(n, L, "M", M, "rig", R, "  ** not sharp", flush=True)
    print("done n", n, flush=True)
