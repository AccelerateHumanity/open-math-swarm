"""Independent recheck of the d=6, n=15 counterexample (review part PROOF)."""
import itertools, math
import numpy as np, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
n = 15
def ac(G): return np.linalg.eigvalsh(nx.laplacian_matrix(G, nodelist=sorted(G)).toarray().astype(float))[1]
# the bit-mask table as printed in solution.lean
T = [32256,29120,19872,11104,5856,28700,19482,10774,5646,16793,8533,4301,2355,1195,615]
A = np.array([[T[i] >> j & 1 for j in range(n)] for i in range(n)])
I, J = np.eye(n, dtype=int), np.ones((n, n), dtype=int)
assert (A == A.T).all() and (np.diag(A) == 0).all() and (A.sum(0) == 6).all()
assert (A @ A == 3*I - 2*A + 3*J).all()
P = list(itertools.combinations(range(6), 2))
assert all(A[i][j] == (not set(P[i]) & set(P[j])) for i in range(n) for j in range(n))
W = nx.from_numpy_array(A)
B = nx.Graph([(i, j) for i in range(n) for j in range(n) if (i+1) % 5 == j % 5])
print("W: girth", nx.girth(W), "connected", nx.is_connected(W), "AC", ac(W))
print("B: girth", nx.girth(B), "connected", nx.is_connected(B), "AC", ac(B), "(15-3sqrt5)/2 =", (15-3*math.sqrt(5))/2)
assert set(dict(B.degree).values()) == {6}
w = [2,1,-2,-2,1]; x = np.array([w[i % 5] for i in range(n)])
L = nx.laplacian_matrix(B, nodelist=range(n)).toarray()
print("test vector: sum", x.sum(), "x.x", x@x, "x.Lx", x@L@x)
# exhaustive: all triangle-free 6-regular labelled graphs on 15 vertices with N(0) = {1..6}
var = {}
for i, j in itertools.combinations(range(n), 2): var[i, j] = var[j, i] = len(var)//2 + 1
top = n*(n-1)//2; m = top; cl = []
for a, b, c in itertools.combinations(range(n), 3): cl.append([-var[a,b], -var[b,c], -var[a,c]])
for v in range(n):
    e = CardEnc.equals([var[v,u] for u in range(n) if u != v], 6, top_id=m, encoding=EncType.seqcounter)
    m = max(m, e.nv); cl += e.clauses
cl += [[var[0,u] if u <= 6 else -var[0,u]] for u in range(1, n)]
cnt = 0; bad = 0
with Solver("cadical153", bootstrap_with=cl) as s:
    while s.solve():
        mod = set(l for l in s.get_model()[:top] if l > 0)
        G = nx.Graph([p for p in itertools.combinations(range(n), 2) if var[p] in mod])
        cnt += 1
        # C5 blow-up test: twin classes of size 3, quotient a 5-cycle
        cls = {}
        for v in G: cls.setdefault(frozenset(G[v]), []).append(v)
        ok = sorted(map(len, cls.values())) == [3]*5
        if ok:
            r = [c[0] for c in cls.values()]
            Q = G.subgraph(r); ok = nx.is_connected(Q) and all(d == 2 for _, d in Q.degree)
        bad += not ok
        s.add_clause([-var[p] if var[p] in mod else var[p] for p in itertools.combinations(range(n), 2)])
exp = math.factorial(15)//(6**5*10)//math.comb(14, 6)
print("triangle-free 6-regular, N(0) fixed:", cnt, "graphs; not a C5 blow-up:", bad, "; expected count for the blow-up alone:", exp)
# infinite family
for t in (1, 2, 3, 5):
    Wt = nx.from_numpy_array(np.kron(A, np.ones((t, t), dtype=int)))
    Bt = nx.from_numpy_array(np.kron(nx.to_numpy_array(B, nodelist=range(n)).astype(int), np.ones((t, t), dtype=int)))
    print("t", t, "AC(W_t)", round(ac(Wt), 6), "AC(B_t)", round(ac(Bt), 6), "girths", nx.girth(Wt), nx.girth(Bt))
