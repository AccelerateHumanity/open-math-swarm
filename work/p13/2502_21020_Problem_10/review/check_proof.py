"""Independent check of the counterexample, on the monomial (dense graded) model
D0 = k[w^2,w^3,y,wy] = span of w^i y^j with (i,j) != (1,0);  I = (z,y), z = w^2.
Everything is Z^2-graded with pieces of dimension <= 1 per free summand.
1. minimal Z^2-graded free resolution of I in a box (mod p linear algebra);
2. fiber cone: z^j y^(e-j) are minimal generators of I^e (analytic independence);
3. D0 closed under products; y*w not in yD0, m*(yw) in yD0."""
P = 32003
inD = lambda i, j: i >= 0 and j >= 0 and (i, j) != (1, 0)
GEN = [(2, 0), (3, 0), (0, 1), (1, 1)]          # generators of m

def rref(rows, n):
    rows = [r[:] for r in rows]; piv = []; r = 0
    for c in range(n):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        iv = pow(rows[r][c], P - 2, P); rows[r] = [x * iv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x - f * t) % P for x, t in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return rows[:r], piv

def kernel(M, n):                                 # M: list of rows, n columns
    R, piv = rref(M, n) if M else ([], [])
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [0] * n; v[f] = 1
        for row, c in zip(R, piv): v[c] = -row[f] % P
        out.append(v)
    return out

def syz(gens, box):
    """gens: list of (degree, scalar vector in ambient free module). Returns minimal
    generators of the syzygy module with degrees < box (total degree)."""
    n = len(gens); K = {}; new = []
    for t in range(box):
        for j in range(t + 1):
            d = (t - j, j)
            act = [inD(d[0] - g[0][0], d[1] - g[0][1]) for g in gens]
            m = len(gens[0][1])
            M = [[gens[c][1][r] if act[c] else 0 for c in range(n)] for r in range(m)]
            M += [[int(c == q) for c in range(n)] for q in range(n) if not act[q]]
            ker = kernel(M, n); K[d] = ker
            old = [v for g in GEN for v in K.get((d[0] - g[0], d[1] - g[1]), [])]
            rk = len(rref(old, n)[0]) if old else 0
            for v in ker:
                if len(rref(old + [v], n)[0]) > rk: old.append(v); rk += 1; new.append((d, v))
    return new

# 3. ring facts
B = [(i, j) for i in range(12) for j in range(12) if inD(i, j)]
assert all(inD(a + c, b + d) for a, b in B for c, d in B)
assert not inD(1, 0)                              # yw / y = w
assert all(inD(a + 1, b) for a, b in B if (a, b) != (0, 0))   # c*yw / y = c*w
# 2. analytic independence
for e in range(1, 40):
    for j in range(e + 1):
        for i in range(e + 1):
            q = (2 * (j - i), i - j)
            assert inD(*q) == (i == j)
# 1. resolution
for name, gens in (("I=(z,y)", [((2, 0), [1]), ((0, 1), [1])]),
                   ("control: principal ideal (y)", [((0, 1), [1])])):
    betti = [len(gens)]
    for s in range(6):
        gens = syz(gens, 21)
        betti.append(len(gens))
        if s < 3: print(name, "syzygy", s + 1, "degrees", sorted(g[0] for g in gens)[:12])
        if not gens: break
    print(name, "Betti numbers", betti)
