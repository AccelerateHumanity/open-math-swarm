# Exact (rational) verification of the counterexamples to the second concluding conjecture of arXiv:2405.13773.
# Nodes 0..n-1, root 0, terminals 0..t-1, value 1/2 on each listed arc.
import itertools, sys
from fractions import Fraction as F
import sympy
sys.path.insert(0, __import__('os').path.dirname(__file__)); import metric
def check(n, t, S, want_bcr=False, want_metric=False):
    h = F(1, 2); x = {a: h for a in S}; T = (1 << t) - 1
    assert len(set(S)) == len(S) and all(u != v and v != 0 for u, v in S)
    xin = lambda W: sum(x[a] for a in S if W >> a[1] & 1 and not W >> a[0] & 1)
    xout = lambda W: sum(x[a] for a in S if W >> a[0] & 1 and not W >> a[1] & 1)
    cuts = [W for W in range(2, 1 << n, 2) if W & T]
    assert all(xin(W) >= 1 for W in cuts)                       # (15b)
    assert all(xin(1 << v) <= 1 for v in range(1, n))            # (15d); (15c) holds as no arc enters 0
    assert all(2 * xin(1 << v) <= xout(1 << v) for v in range(t, n))  # (15e)
    assert all(xin(1 << v) + xout(1 << v) > 0 for v in range(n)) # spanning
    rows = [[1 if (W >> v & 1 and not W >> u & 1) else 0 for u, v in S] for W in cuts if xin(W) == 1]
    bcr_rank = sympy.Matrix(rows).rank()
    rows += [[1 if v == w else 0 for u, v in S] for w in range(1, n) if xin(1 << w) == 1]
    rows += [[2 if v == w else (-1 if u == w else 0) for u, v in S] for w in range(t, n) if 2 * xin(1 << w) == xout(1 << w)]
    rows += [[1 if (a == (u, v) or a == (v, u)) else 0 for a in S] for (u, v) in S if (v, u) in S]
    cm_rank = sympy.Matrix(rows).rank()
    assert cm_rank == len(S), "not a vertex of P_CM"
    indeg = {v: sum(1 for a in S if a[1] == v) for v in range(t, n)}
    two_cycle = any((v, u) in S for u, v in S)
    print(f"n={n} t={t}: vertex of P_CM (rank {cm_rank}/{len(S)}), Steiner in-degrees {indeg}, 2-cycle: {two_cycle}, "
          f"rank of tight cut constraints alone {bcr_rank} (vertex of P_BCR: {bcr_rank == len(S) and not two_cycle})")
    assert any(d != 1 for d in indeg.values())
    if want_metric:
        res, E, tight = metric.solve(n, t, S); assert res.status == 0
        c = {e: F(round(2 * res.x[i]), 2) for e, i in E.items()}
        z = {W: F(round(2 * res.x[len(E) + k]), 2) for k, W in enumerate(tight)}
        C = lambda i, j: c[min(i, j), max(i, j)]
        assert all(v >= 1 for v in c.values())
        assert all(C(i, j) <= C(i, k) + C(k, j) for i, j, k in itertools.permutations(range(n), 3))
        assert all(v >= 0 for v in z.values())
        for i, j in itertools.permutations(range(n), 2):
            if j == 0: continue
            red = C(i, j) - sum(z[W] for W in tight if W >> j & 1 and not W >> i & 1)
            assert red >= 0 and ((i, j) not in S or red == 0)
        val = sum(C(*a) * x[a] for a in S)
        assert val == sum(z.values())
        print("   exact certificate: metric cost c>=1 (all c in {1,3/2,2}), dual z>=0 on tight cuts, LP value", val,
              "; hence x is optimal over the cut relaxation, so over P_BCR and P_CM")
        print("   c =", {e: str(v) for e, v in c.items() if v != 2}, "(all other edges cost 2)")
        print("   z =", {tuple(i for i in range(n) if W >> i & 1): str(v) for W, v in z.items() if v})
P = lambda s: [tuple(map(int, a)) for a in s.split()]
check(6, 5, P("01 05 14 23 35 42 51 52 53 54"))
check(7, 5, P("01 51 02 52 03 53 04 54 05 65"))
check(9, 5, P("05 06 38 51 52 54 57 63 64 71 73 82 85"), want_metric=True)
check(10, 6, [tuple(map(int, a.split(','))) for a in "6,1 7,1 7,2 8,2 7,3 9,3 6,4 8,4 0,5 9,5 5,6 9,7 9,8 0,9 6,9".split()], want_metric=True)
