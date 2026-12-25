# Sanity check (not part of the proof), in exact integer arithmetic: the n(n+1) contact equations
# of Step 4 are linearly independent on the grid {0,...,6}^n for random simplices with centroid 0.
import itertools, random
import sympy as sp
random.seed(0)
for n in (2, 3):
    for _ in range(8):
        u = [[random.randint(-9, 9) for _ in range(n)] for _ in range(n)]
        if sp.Matrix(u).det() == 0:
            continue
        u.append([-sum(c) for c in zip(*u)])
        G = list(itertools.product(range(7), repeat=n))
        if n == 3:
            G = random.sample(G, 60)
        S = [[sum(x * y for x, y in zip(a, v)) for v in u] for a in G]
        R = sp.Matrix([[r[j] ** 5 * r[k] for r in S] for j in range(n + 1) for k in range(n)])
        print(n, "rank", R.rank(), "of", n * (n + 1), "vertices", u)
