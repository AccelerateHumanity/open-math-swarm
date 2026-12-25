"""Independent recheck for the PROOF review of arXiv:2608.14987, Conj. 4.1 (does not use verify.py).
Vertices 0..n-1.  For a multigraph E (list of pairs) and root set R, on the free variables outside R:
 PF = parking functions; Sl = span of slim products with x_R=0;
 Good = {f : deg_t f(x+t 1_S) < D_S for all nonempty S disjoint from R}, solved as a linear system
        in the space of all polynomials of degree <= |E| (condition S = everything bounds nothing by itself).
Checks  Part A (random multigraphs, random R): dim Good = #PF = dim Sl = rank(Sl -> coefficients at PF),
        and coefficients at PF are injective on Good.
Part B (all connected simple graphs on 2..5 vertices, labelled up to iso, all v): dim Slim (before x_v=0)
        = #trees (Kirchhoff) = #PF = rank phi; phi(g f) = g phi(f) for all generators, all g in aut_v.
Arithmetic modulo p = 2^31-1; a full rank mod p implies full rank over Q.
"""
import itertools, random, sys
from math import comb
from fractions import Fraction
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
P = 2**31 - 1
def rank(rows):
    piv = {}
    for r in rows:
        r = {k: c % P for k, c in r.items() if c % P}
        while r:
            k = min(r)
            if k not in piv:
                i = pow(r[k], -1, P); piv[k] = {a: b*i % P for a, b in r.items()}; break
            c = r[k]
            for a, b in piv[k].items():
                n = (r.get(a, 0) - c*b) % P
                if n: r[a] = n
                else: r.pop(a, None)
    return len(piv)
def prod(n, H, R):
    p = {(0,)*n: 1}
    for a, b in H:
        q = {}
        for m, c in p.items():
            for i, s in ((a, 1), (b, -1)):
                if i in R: continue
                k = m[:i] + (m[i]+1,) + m[i+1:]
                q[k] = q.get(k, 0) + s*c
        p = {k: c for k, c in q.items() if c}
    return p
def subsets(W):
    for k in range(1, len(W)+1): yield from itertools.combinations(W, k)
def outdeg(E, S, w): return sum((a == w and b not in S) or (b == w and a not in S) for a, b in E)
def cut(E, S): return sum((a in S) != (b in S) for a, b in E)
def exps(n, W, d):
    if not W: yield (0,)*n; return
    for t in itertools.product(range(d+1), repeat=len(W)):
        if sum(t) <= d:
            a = [0]*n
            for w, x in zip(W, t): a[w] = x
            yield tuple(a)
def data(n, E, R):
    W = [w for w in range(n) if w not in R]; Ss = list(subsets(W))
    pf = {a for a in exps(n, W, len(E)) if all(any(a[s] < outdeg(E, S, s) for s in S) for S in Ss)}
    sl = []
    for mask in range(1 << len(E)):
        K = [E[i] for i in range(len(E)) if not mask >> i & 1]
        if all(cut(K, S) for S in Ss):
            sl.append([E[i] for i in range(len(E)) if mask >> i & 1])
    return W, Ss, pf, sl
def good_system(n, E, W, Ss):
    """columns: monomials of degree <= |E|; rows: coefficients of t^k x^m, k >= D_S"""
    mons = list(exps(n, W, len(E))); eq = {}
    for a in mons:
        for S in Ss:
            D = cut(E, S)
            for t in itertools.product(*[range(a[s]+1) for s in S]):
                if sum(t) >= D:
                    m = list(a); c = 1
                    for s, j in zip(S, t): c *= comb(a[s], j); m[s] -= j
                    eq.setdefault((S, sum(t), tuple(m)), {})[a] = c
    return mons, list(eq.values())
def partA(N, seed):
    random.seed(seed); empt = 0
    for _ in range(N):
        n = random.randint(1, 4); m = random.randint(0, 5 if n == 4 else 6)
        E = [tuple(random.choices(range(n), k=2)) for _ in range(m)]   # loops and multi-edges allowed
        R = set(random.sample(range(n), random.randint(0 if n else 1, n)))
        W, Ss, pf, sl = data(n, E, R)
        gens = [prod(n, H, R) for H in sl]
        mons, eq = good_system(n, E, W, Ss)
        dimgood = len(mons) - rank(eq)
        inj = len(mons) == rank(eq + [{a: 1} for a in pf])
        r1 = rank(gens); r2 = rank([{k: c for k, c in g.items() if k in pf} for g in gens])
        assert dimgood == len(pf) == r1 == r2 and inj, (n, E, R, dimgood, len(pf), r1, r2, inj)
        empt += not pf
    print("Part A ok:", N, "random (multigraph, root set) pairs;", empt, "with no parking function")
def trees(G):
    n = len(G); L = [[Fraction(-int(G.has_edge(i, j))) if i != j else Fraction(G.degree(i)) for j in range(1, n)] for i in range(1, n)]
    d = Fraction(1); k = n-1
    for i in range(k):
        q = next((r for r in range(i, k) if L[r][i]), None)
        if q is None: return 0
        if q != i: L[i], L[q] = L[q], L[i]; d = -d
        d *= L[i][i]
        for r in range(i+1, k):
            f = L[r][i]/L[i][i]
            L[r] = [x-f*y for x, y in zip(L[r], L[i])]
    return int(d)
def partB(nmax):
    cnt = pairs = eqv = 0
    for G in graph_atlas_g():
        n = len(G)
        if not 2 <= n <= nmax or not nx.is_connected(G): continue
        E = [tuple(sorted(e)) for e in G.edges()]; T = trees(G); cnt += 1
        auts = [g for g in itertools.permutations(range(n)) if all(G.has_edge(g[a], g[b]) for a, b in E)]
        for v in range(n):
            W, Ss, pf, sl = data(n, E, {v})
            full = [prod(n, H, set()) for H in sl]
            phi = lambda f: {k: c for k, c in f.items() if k in pf}       # k in pf forces k[v] = 0
            act = lambda g, f: {tuple(k[g.index(i)] for i in range(n)): c for k, c in f.items()}
            assert rank(full) == T == len(pf) == rank([phi(f) for f in full])
            for g in auts:
                if g[v] == v:
                    for f in full[:200]: assert phi(act(g, f)) == act(g, phi(f)); eqv += 1
            pairs += 1
    print("Part B ok:", cnt, "connected graphs,", pairs, "pairs (G,v),", eqv, "equivariance checks")
partA(int(sys.argv[1]), 1); partB(5)
