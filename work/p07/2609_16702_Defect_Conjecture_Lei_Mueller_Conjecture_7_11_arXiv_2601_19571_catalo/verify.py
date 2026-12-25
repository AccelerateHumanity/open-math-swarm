# Independent exact check of the counterexample to Lei-Mueller Conjecture 7.11.
# Layer m of the constant Z_p-tower (voltage tau on every arc): vertices V x Z/p^m,
# one arc (v,g)->(w,g+tau) per arc v->w.  a = alg. mult. of eigenvalue 1, b = geom. mult.
import sympy as sp, networkx as nx, sys
x = sp.symbols('x')
def layer(A, p, m, tau):
    n = len(A); N = p**m
    B = sp.zeros(n*N)
    for v in range(n):
        for w in range(n):
            for g in range(N):
                B[v*N+g, w*N+(g+tau) % N] += A[v][w]
    return B
def ab(B):
    cp = sp.Poly(B.charpoly(x).as_expr(), x)
    a = 0
    while cp.eval(1) == 0:
        cp = sp.Poly(sp.quo(cp.as_expr(), x-1, x), x); a += 1
    b = B.shape[0] - (B - sp.eye(B.shape[0])).rank()
    return a, b
def sc(B):
    G = nx.DiGraph(); n = B.shape[0]; G.add_nodes_from(range(n))
    G.add_edges_from((i, j) for i in range(n) for j in range(n) if B[i, j])
    return nx.is_strongly_connected(G)
cases = [([[0,0,0,1],[0,0,0,1],[1,1,0,1],[1,1,1,0]], 2, [1,3], 4),
         ([[0,0,1],[1,0,1],[1,2,0]], 2, [1], 4),
         ([[0,0,1,1,0],[1,0,0,0,1],[0,1,0,1,0],[1,1,0,0,0],[1,0,0,1,0]], 3, [1,2], 3)]
for A, p, taus, M in cases:
    print("A =", A, "p =", p, "charpoly", sp.factor(sp.Matrix(A).charpoly(x).as_expr()))
    for tau in taus:
        for m in range(M if p == 2 else 2+1):
            if p**m*len(A) > 60: break
            B = layer(A, p, m, tau); a, b = ab(B)
            print(f"  tau={tau} m={m} |V|={B.shape[0]} SC={sc(B)} a={a} b={b} defect={a-b}")
