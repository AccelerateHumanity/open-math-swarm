"""Checks the family G(m,c,t): complete digraphs A, B on m+1 vertices, t pairwise non-adjacent
middle vertices, all arcs A->middle->B, and c disjoint arcs from B back to A."""
import itertools, networkx as nx

def G(m, c, t):
    A = [('a', i) for i in range(m+1)]; B = [('b', i) for i in range(m+1)]; M = [('x', i) for i in range(t)]
    D = nx.DiGraph()
    D.add_nodes_from(A+B+M)
    D.add_edges_from(itertools.permutations(A, 2)); D.add_edges_from(itertools.permutations(B, 2))
    D.add_edges_from((a, x) for a in A for x in M); D.add_edges_from((x, b) for x in M for b in B)
    D.add_edges_from((B[i], A[i]) for i in range(c))
    return D, M

def semideg(D):
    return min(min(d for _, d in D.in_degree()), min(d for _, d in D.out_degree()))

for k in range(3, 9):
    for c in range(0, 4):
        t = c+1
        m = max(c, -(-(c+3)//(k-2)))
        while True:
            D, M = G(m, c, t)
            if k*semideg(D) >= len(D): break
            m += 1
        assert m == max(c, -(-(c+3)//(k-2)))
        conn = nx.node_connectivity(D) if nx.is_strongly_connected(D) else 0
        assert semideg(D) == m and conn == c
        print("k", k, "c", c, "m", m, "n", len(D), "semidegree", m, "connectivity", conn)

# All cycles, exhaustively: visits to the middle = number of back arcs used.
for m, c, t in [(3, 0, 1), (2, 1, 2), (2, 2, 3), (3, 1, 2)]:
    D, M = G(m, c, t); cnt = 0
    for cyc in nx.simple_cycles(D):
        cnt += 1
        arcs = list(zip(cyc, cyc[1:]+cyc[:1]))
        assert sum(v[0] == 'x' for v in cyc) == sum(u[0] == 'b' and v[0] == 'a' for u, v in arcs)
    print("m,c,t", (m, c, t), "cycles checked", cnt)

# Convention with one-vertex cycles allowed: t = c+k middle vertices, m(k-2) >= c+k+2.
for k in range(3, 9):
    for c in range(0, 4):
        m = max(c, -(-(c+k+2)//(k-2)))
        D, M = G(m, c, c+k)
        assert k*semideg(D) >= len(D) and len(M)-c > k-1
print("all assertions passed")
