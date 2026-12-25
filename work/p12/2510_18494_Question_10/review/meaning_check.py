"""Evaluate the Lean definitions IsFAT/chiFAT literally on all connected graphs with 2..6 vertices
and compare with facts stated in arXiv:2510.18494 (Ex 2.5, 2.6, 2.11, Prop 2.8, Thm 2.12, 2.14)."""
from fractions import Fraction as F
from math import gcd
from functools import reduce
import networkx as nx

def partitions(n):  # surjective colorings up to permutation
    def rec(a, m):
        if len(a) == n: yield a, m; return
        for x in range(m + 1): yield from rec(a + [x], max(m, x + 1))
    yield from rec([0], 1)

def alphas(G, c, k):
    """all real alpha with IsFAT G k alpha c (at most one, since degrees are positive)"""
    if k == 1: cand = {F(0)}          # clause k = 1 -> alpha = 0
    else:                             # any alpha must equal count/deg for vertex 0, a foreign class
        i = next(j for j in range(k) if j != c[0])
        cand = {F(sum(c[w] == i for w in G[0]), len(G[0]))}
    return {a for a in cand if 0 <= a <= 1 and all(
        sum(c[w] == i for w in G[v]) == ((1 - (k - 1) * a) if c[v] == i else a) * len(G[v])
        for v in G for i in range(k))}

num = 0; seen = set()
for G in nx.graph_atlas_g():
    n = len(G)
    if n < 2 or n > 6 or not nx.is_connected(G): continue
    num += 1
    res = [(k, a, c) for c, k in partitions(n) for a in alphas(G, c, k)]
    chi = max(k for k, _, _ in res); deg = [d for _, d in G.degree()]
    bip = nx.is_bipartite(G)
    assert any(k == 1 and a == 0 for k, a, _ in res)
    assert chi <= min(deg) + 1 and ((chi == n) == (G.size() == n * (n - 1) // 2))
    assert not bip or chi >= 2
    if reduce(gcd, deg) == 1: assert chi == (2 if bip else 1)
    for k, a, c in res:
        assert (k == 1 and a == 0) or (k >= 2 and 0 < a <= F(1, k - 1))
        if len(set(deg)) == 1: assert len({c.count(i) for i in range(k)}) == 1
        if k == chi: seen.add((k, a))
petal = nx.Graph([(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
assert max(k for c, k in partitions(5) if alphas(petal, c, k)) == 3
print(num, "connected graphs checked; pairs (chi_FAT, alpha) seen:", sorted((k, str(a)) for k, a in seen))
