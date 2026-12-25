"""Independent check of the eulerian 2-edge-coloured graph without majority 3-partition.
1) builds the whole graph (one gadget and its colour swap per 4-subset of 10 base vertices),
   checks it is simple and that red degree = blue degree everywhere;
2) SAT: a gadget whose four attachment vertices have a common label has no valid labelling
   (and, as a sanity test, it has one for every other labelling of the attachment vertices)."""
from itertools import combinations, product
from collections import defaultdict
from pysat.solvers import Cadical153

def gadget(S, name, swap):
    """edge list (u, v, colour), colour 0 red, 1 blue"""
    E = []
    b = [(name, 'b', j) for j in range(3)]
    def add(u, vs, c):
        for v in vs: E.append((u, v, c ^ swap))
    for x in b: add(x, S, 0)
    for p in range(3):
        P, Q, W1, W2, C1, C2 = [(name, p, r) for r in ('P','Q','W1','W2','C1','C2')]
        t1, t2 = b[(p+1) % 3], b[(p+2) % 3]
        add(P, S[:3], 1); add(P, [Q, W1, W2], 0)
        add(Q, S[:3], 1); add(Q, [W1, W2], 1); add(Q, [t1, t2, C1, C2], 0)
        add(W1, S[:2], 0); add(W1, [t1, C1], 1)
        add(W2, S[:2], 0); add(W2, [t2, C2], 1)
        for C in (C1, C2): add(C, S[:2], 0); add(C, [t1, t2], 1)
    return E

E = []
for S in combinations(range(10), 4):
    for sw in (0, 1): E += gadget(S, (S, sw), sw)
assert len({frozenset(e[:2]) for e in E}) == len(E) and all(u != v for u, v, _ in E)
deg = defaultdict(lambda: [0, 0])
for u, v, c in E: deg[u][c] += 1; deg[v][c] += 1
assert all(r == b for r, b in deg.values())
print("vertices", len(deg), "edges", len(E), "simple and eulerian: ok; colour degrees of gadget vertices",
      sorted({deg[v][0] for v in deg if not isinstance(v, int)}), "of base vertices",
      sorted({deg[v][0] for v in range(10)}))

for sw in (0, 1):
    S = list(range(4)); G = gadget(S, 'g', sw)
    nb = defaultdict(list)
    for u, v, c in G: nb[u, c].append(v); nb[v, c].append(u)
    V = sorted({x for e in G for x in e[:2]}, key=str)
    var = {(v, k): 3*i+k+1 for i, v in enumerate(V) for k in range(3)}
    cl = []; top = 3*len(V)
    for v in V:
        cl.append([var[v, k] for k in range(3)])
        cl += [[-var[v, k], -var[v, l]] for k, l in combinations(range(3), 2)]
        if v in S: continue
        for c in (0, 1):
            N = nb[v, c]
            for k in range(3):
                for T in combinations(N, len(N)//2+1):
                    cl.append([-var[v, k]] + [-var[u, k] for u in T])
    res = {}
    with Cadical153(bootstrap_with=cl) as s:
        for lab in product(range(3), repeat=4):
            res[lab] = s.solve(assumptions=[var[a, k] for a, k in zip(S, lab)])
    assert all(res[l] == (len(set(l)) > 1) for l in res) or print({l: r for l, r in res.items()})
    print("swap", sw, "monochromatic attachment infeasible:", [res[(k,)*4] for k in range(3)],
          "; feasible others:", sum(res.values()), "of 78")
