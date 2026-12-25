"""Literal re-implementation of the Lean definitions; checks part 1 of Statement for all
loopless digraphs on n<=4 vertices, and looks for extremal digraphs that are not tournaments."""
from itertools import product, combinations
def kp(n, adj):
    # adj[v] = bitmask of out-neighbours
    N = 1 << n
    ind = [all(not (adj[u] & K) for u in range(n) if K >> u & 1) for K in range(N)]
    def kernel(S):
        K = S
        while True:
            if ind[K] and all(adj[v] & K for v in range(n) if (S & ~K) >> v & 1): return True
            if K == 0: return False
            K = (K - 1) & S
    has = [kernel(S) for S in range(N)]
    perf = [True] * N
    for S in range(N):
        perf[S] = has[S] and all(perf[S & ~(1 << v)] for v in range(n) if S >> v & 1)
    for k in range(n + 1):          # least k with a map f: V -> {0..k-1}, empty classes allowed
        for f in product(range(k), repeat=n):
            cl = [0] * k
            for v, c in enumerate(f): cl[c] |= 1 << v
            if all(perf[c] for c in cl): return k
for n in range(5):
    pairs = list(combinations(range(n), 2)); best = {True: 0, False: 0}; ex = 0; tot = 0; val = []
    for t in product(range(4), repeat=len(pairs)):
        adj = [0] * n
        for (a, b), x in zip(pairs, t):
            if x & 1: adj[a] |= 1 << b
            if x & 2: adj[b] |= 1 << a
        tour = all(x in (1, 2) for x in t); k = kp(n, adj); tot += 1
        val.append((k, tour)); best[tour] = max(best[tour], k)
    M = max(best.values())
    print(n, "digraphs", tot, "max over tournaments", best[True], "max over all", M,
          "extremal non-tournaments", sum(k == M and not t for k, t in val))
