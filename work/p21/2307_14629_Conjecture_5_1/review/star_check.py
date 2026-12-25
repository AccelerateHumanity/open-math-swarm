"""F = star K_{1,n-m}: F-free iff max degree <= d = n-m-1.  Over all graphs with n<=7 vertices check
ex = floor(n d/2), spex = d, and that K_{n-m} + m isolated vertices is in SPEX but not in EX (d>=2)."""
import networkx as nx, numpy as np
from networkx.generators.atlas import graph_atlas_g
rho = lambda G: float(max(np.linalg.eigvalsh(nx.to_numpy_array(G))))
for n in (4, 5, 6, 7):
    A = [(max(dict(G.degree).values()), G.number_of_edges(), rho(G)) for G in graph_atlas_g() if len(G) == n]
    for m in range(1, n-2):
        d = n-m-1
        fr = [(e, r) for D, e, r in A if D <= d]
        ex = max(e for e, _ in fr); sp = max(r for _, r in fr)
        e0 = (n-m)*(n-m-1)//2
        assert ex == n*d//2 and abs(sp-d) < 1e-9 and e0 < ex
        print(n, m, "ex", ex, "n^2/2-kn with k=(m+1)/2:", n*n/2-(m+1)/2*n, "clique edges", e0)
