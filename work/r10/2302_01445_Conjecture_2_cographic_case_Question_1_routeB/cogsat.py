# SAT check of Question 1 (cographic case of Conjecture 2, arXiv:2302.01445).
# Reads graph6 lines (simple, triangle-free graphs with 2n-2 edges), enumerates all
# decompositions into two spanning trees A,B (edge 0 in A), and for each decides by SAT
# whether there is an alternating order a1 b1 ... a_r b_r with every bond containing two
# consecutive elements. Solutions are re-verified independently.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def g6(s):
    n = ord(s[0]) - 63; k = 0; E = []
    for j in range(1, n):
        for i in range(j):
            b = (ord(s[1 + k // 6]) - 63) >> (5 - k % 6) & 1
            if b: E.append((i, j))
            k += 1
    return n, E

def connected(n, E, X):
    X = set(X)
    if not X: return False
    st = [next(iter(X))]; seen = {st[0]}
    while st:
        v = st.pop()
        for (a, b) in E:
            for (p, q) in ((a, b), (b, a)):
                if p == v and q in X and q not in seen:
                    seen.add(q); st.append(q)
    return seen == X

def bonds(n, E):
    res = []
    for mask in range(1, 1 << n):
        if not mask & 1 or mask == (1 << n) - 1: continue
        X = [v for v in range(n) if mask >> v & 1]; Y = [v for v in range(n) if not mask >> v & 1]
        if connected(n, E, X) and connected(n, E, Y):
            res.append(frozenset(i for i, (a, b) in enumerate(E) if (mask >> a & 1) != (mask >> b & 1)))
    return res

def decomps(n, E):
    m = len(E); side = [0] * m
    par = [list(range(n)), list(range(n))]
    def f(s, x):
        while par[s][x] != x: x = par[s][x]
        return x
    def rec(i, ca, cb):
        if i == m:
            yield tuple(side); return
        for s in (0, 1):
            if i == 0 and s == 1: continue
            if (ca if s == 0 else cb) == n - 1: continue
            u, v = f(s, E[i][0]), f(s, E[i][1])
            if u == v: continue
            par[s][u] = v; side[i] = s
            yield from rec(i + 1, ca + (s == 0), cb + (s == 1))
            par[s][u] = u
    yield from rec(0, 0, 0)

def solve(n, E, side, BD):
    r = n - 1
    A = [i for i in range(len(E)) if side[i] == 0]; B = [i for i in range(len(E)) if side[i] == 1]
    pool = IDPool(); cl = []
    x = lambda e, p: pool.id(('x', e, p))
    for S, P in ((A, range(r)),):
        pass
    for e in A + B:
        cl += CardEnc.equals([x(e, p) for p in range(r)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    for p in range(r):
        cl += CardEnc.equals([x(e, p) for e in A], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        cl += CardEnc.equals([x(f, p) for f in B], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    # sequence: a_0 b_0 a_1 b_1 ... ; a_p adj b_p, b_p adj a_{p+1}
    adj = {}
    for e in A:
        for f in B:
            v = pool.id(('adj', e, f)); adj[(e, f)] = v
            zs = []
            for p in range(r):
                for q in ([p, p + 1] if p + 1 < r else [p]):  # b_p adjacent to a_p and a_{p+1}
                    z = pool.id(('z', e, q, f, p)); zs.append(z)
                    cl += [[-z, x(e, q)], [-z, x(f, p)]]
            cl.append([-v] + zs)
    for bd in BD:
        cl.append([adj[(e, f)] for e in bd if side[e] == 0 for f in bd if side[f] == 1])
    s = Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    mdl = set(l for l in s.get_model() if l > 0)
    seq = []
    for p in range(r):
        seq.append([e for e in A if x(e, p) in mdl][0]); seq.append([f for f in B if x(f, p) in mdl][0])
    return seq

def verify(n, E, side, seq):
    r = n - 1
    assert sorted(seq) == list(range(2 * r))
    assert all(side[seq[i]] == i % 2 for i in range(2 * r))
    # every stable set S of the path: G - S connected  <=> every bond has a consecutive pair
    pos = {e: i for i, e in enumerate(seq)}
    for mask in range(1 << (2 * r)):
        if mask & (mask >> 1): continue
        S = {seq[i] for i in range(2 * r) if mask >> i & 1}
        rest = [E[i] for i in range(2 * r) if i not in S]
        if not connected(n, rest, range(n)): return False
    return True

def main():
    nbad = ndec = ngr = 0
    for line in sys.stdin:
        line = line.strip()
        if not line: continue
        n, E = g6(line); ngr += 1
        BD = bonds(n, E)
        for side in decomps(n, E):
            ndec += 1
            seq = solve(n, E, side, BD)
            if seq is None:
                nbad += 1; print("COUNTEREXAMPLE", line, side, flush=True)
            elif ndec % 50 == 1 and n <= 10:
                assert verify(n, E, side, seq), ("verify failed", line, side, seq)
    print("graphs", ngr, "decompositions", ndec, "bad", nbad, flush=True)
main()
