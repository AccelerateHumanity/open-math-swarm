"""Independent check of the construction by brute force on finite groups H(F_p, l).
Computes A^{-1}A and AA^{-1} from the definition, then clique data of the Cayley graph of the
complement, for l = 0 (abelian) and l = 1 (Heisenberg)."""
import itertools, networkx as nx

def run(p, n, l):
    C = {k % p for k in range(-(n-1), n) if k} | {2*n % p, -2*n % p}
    mul = lambda a, b: ((a[0]+b[0]) % p, (a[1]+b[1]) % p, (a[2]+b[2]+l*a[0]*b[1]) % p)
    inv = lambda a: (-a[0] % p, -a[1] % p, (-a[2]+l*a[0]*a[1]) % p)
    G = list(itertools.product(range(p), repeat=3))
    A = {(x, y, (x*x+y*y+t) % p) for x in range(p) for y in range(p)
         for t in ([0] if x in C else [0, x])}
    for diff in ({mul(inv(a), b) for a in A for b in A}, {mul(a, inv(b)) for a in A for b in A}):
        comp = set(G) - diff
        assert comp == {(0, 0, c) for c in C}
        # sets B containing 1 with AB direct (or BA, for the second set) lie in 0 x 0 x F_p
        g = nx.Graph(); g.add_nodes_from(range(p))
        g.add_edges_from((s, t) for s in range(p) for t in range(s) if (s-t) % p in C)
        sizes = sorted({len(c) for c in nx.find_cliques(g)})
        assert sizes[0] == 2 and sizes[-1] == n, sizes
    print("p", p, "n", n, "l", l, "|A|", len(A), "clique sizes", sizes)

for p, n in [(13, 2), (17, 2), (19, 3)]:
    for l in (0, 1):
        run(p, n, l)
