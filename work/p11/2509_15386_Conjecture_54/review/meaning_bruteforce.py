"""Literal check of Definitions 1-2 of arXiv:2509.15386 on small K_{n1..nm}: adjacency lists of G
and its complement, all set partitions of V(G), no use of the transversal lemma.
Compares GC(G) with the right-hand side of Conjecture 54, for every n1>=...>=nm>=1, m>=2, |V|<=9."""
from functools import lru_cache
def comps(total, maxp):
    if total == 0: yield (); return
    for a in range(min(total, maxp), 0, -1):
        for r in comps(total-a, a): yield (a,)+r
def rhs(n):
    m = len(n)
    return max(t+sum(n[i]-t+1 for i in range(t)) for t in range(1, m+1) if t <= n[-1])
def gc(n):
    part = [i for i, k in enumerate(n) for _ in range(k)]; N = len(part); V = range(N)
    adj = [sum(1 << u for u in V if part[u] != part[v]) for v in V]
    coadj = [sum(1 << u for u in V if u != v and not adj[v] >> u & 1) for v in V]
    dom = lambda S, A: all(S >> v & 1 or A[v] & S for v in V)
    g = [dom(S, adj) and dom(S, coadj) for S in range(1 << N)]
    best = 0; cls = []
    def rec(v):
        nonlocal best
        if v == N:
            if len(cls) > best and all(any(i != j and g[a | b] for j, b in enumerate(cls)) for i, a in enumerate(cls)):
                best = len(cls)
            return
        if len(cls) + N - v <= best: return
        cls.append(1 << v); rec(v+1); cls.pop()
        for i in range(len(cls)):
            old = cls[i]
            if not g[old | 1 << v]:
                cls[i] = old | 1 << v; rec(v+1); cls[i] = old
    rec(0); return best
c = 0
for N in range(2, 10):
    for n in comps(N, N):
        if len(n) < 2: continue
        a, b = gc(n), rhs(n); assert a == b, (n, a, b); c += 1
    print("order", N, "ok", flush=True)
print(c, "graphs agree")
