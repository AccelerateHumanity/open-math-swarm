"""Reviewer check, not using the x(A)=mu classification. A two-cell subdivision of Delta(k,n) is a hyperplane
section whose halves have only 0/1 vertices, i.e. no edge of Delta(k,n) is strictly cut; the hyperplane is then
spanned by n-1 affinely independent vertices. Enumerate all spanned hyperplanes, test edges, then test
both halves for being positroids (family determined by rank bounds on cyclic intervals)."""
from itertools import combinations
import numpy as np
def positroid(B, subs, k, n):
    ints = [frozenset((a+t) % n for t in range(l)) for a in range(n) for l in range(1, n)]
    bd = [(J, max(len(J & I) for I in B)) for J in ints]
    return B == {I for I in subs if all(len(I & J) <= m for J, m in bd)}
for k, n in [(2,3),(2,4),(3,4),(2,5),(3,5),(4,5),(2,6),(3,6),(4,6),(5,6)]:
    subs = [frozenset(c) for c in combinations(range(n), k)]
    X = np.array([[1.0*(i in I) for i in range(n)] for I in subs])
    edges = [(a, b) for a, b in combinations(range(len(subs)), 2) if len(subs[a] & subs[b]) == k-1]
    splits = set()
    for c in combinations(range(len(subs)), n-1):
        # linear functional vanishing on the chosen vertices (c absorbed, since sum x = k)
        _, s, vt = np.linalg.svd(X[list(c)])
        if s[-1] < 1e-9: continue
        g = X @ vt[-1]; sg = np.where(abs(g) < 1e-9, 0, np.sign(g)).astype(int)
        if sg.min() == 0 or sg.max() == 0 or any(sg[a]*sg[b] < 0 for a, b in edges): continue
        P = frozenset(I for I, t in zip(subs, sg) if t <= 0); Q = frozenset(I for I, t in zip(subs, sg) if t >= 0)
        splits.add(frozenset((P, Q)))
    pos = sum(all(positroid(set(c), subs, k, n) for c in S) for S in splits)
    print(k, n, "splits", len(splits), "positroidal", pos, "formula", (k-1)*n*(n-k-1)/2, flush=True)
