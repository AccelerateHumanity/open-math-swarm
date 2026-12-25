"""Independent recheck (review, PROOF part). Characters of S_n are obtained by Gram-Schmidt on the
permutation characters of Young subgroups (not Murnaghan-Nakayama). The Hessian is obtained by literally
differentiating f (no symmetry assumed); the system HX = X^T H is solved exactly over Q.
The solution space is compared with the multiplication matrices. A_4 and C_3 (not all characters
real) are run for contrast, with f = sum g_ijk x_i x_j x_k as is."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial
from itertools import product

def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield (k,)+r

def sn(n):
    P = list(parts(n)); N = factorial(n); sizes = []
    for m in P:
        z = 1
        for a, e in Counter(m).items(): z *= a**e*factorial(e)
        sizes.append(N//z)
    def perm(lam, mu):  # coefficient of x^lam in prod p_{mu_i}
        st = Counter({lam: 1})
        for c in mu:
            new = Counter()
            for v, k in st.items():
                for i in range(len(v)):
                    if v[i] >= c: new[v[:i]+(v[i]-c,)+v[i+1:]] += k
            st = new
        return sum(st.values())
    ip = lambda a, b: Fraction(sum(z*x*y for z, x, y in zip(sizes, a, b)), N)
    irr = []
    for lam in P:              # reverse lexicographic: each brings exactly one new irreducible
        v = [perm(lam, mu) for mu in P]
        for w in irr:
            c = ip(v, w); v = [x-c*y for x, y in zip(v, w)]
        assert ip(v, v) == 1
        irr.append([int(x) for x in v])
    s = len(P); R = range(s)
    g = {}
    for i, j, k in product(R, R, R):
        q = Fraction(sum(sizes[t]*irr[i][t]*irr[j][t]*irr[k][t] for t in R), N)
        assert q.denominator == 1 and q >= 0
        g[i, j, k] = int(q)
    return s, g

def hessian(s, g):
    f = Counter()
    for (i, j, k), c in g.items():
        if c: f[tuple(sorted((i, j, k)))] += c
    def d(p, i):
        q = Counter()
        for m, c in p.items():
            e = m.count(i)
            if e: l = list(m); l.remove(i); q[tuple(l)] += c*e
        return q
    D = [d(f, j) for j in range(s)]
    return f, [[d(D[j], i) for j in range(s)] for i in range(s)]

def centre(s, H):
    """Reduced row echelon form of the system, return nullspace basis."""
    piv = {}
    for i, j, k in product(range(s), repeat=3):
        r = defaultdict(Fraction)
        for l in range(s):
            r[l*s+j] += H[i][l][(k,)]; r[l*s+i] -= H[l][j][(k,)]
        r = {a: v for a, v in r.items() if v}
        while r:
            a = min(r)
            if a not in piv:
                u = r[a]; piv[a] = {x: v/u for x, v in r.items()}; break
            c = r[a]
            for x, v in piv[a].items():
                w = r.get(x, 0)-c*v
                if w: r[x] = w
                else: r.pop(x, None)
    free = [x for x in range(s*s) if x not in piv]; basis = []
    for fr in free:
        v = {fr: Fraction(1)}
        for a in sorted(piv, reverse=True):
            t = -sum(c*v.get(x, 0) for x, c in piv[a].items() if x != a)
            if t: v[a] = t
        basis.append([[v.get(i*s+j, Fraction(0)) for j in range(s)] for i in range(s)])
    return basis

def report(name, s, g, unit):
    R = range(s)
    f, H = hessian(s, g)
    sym = all(g[i, j, k] == g[i, k, j] == g[j, i, k] for i, j, k in product(R, repeat=3))
    six = all(H[i][j][(k,)] == 6*g[i, j, k] for i, j, k in product(R, repeat=3))
    Z = centre(s, H)
    # L[a][l][j] = coefficient of b_l in b_a b_j
    L = [[[g[a, j, l] for j in R] for l in R] for a in R]
    # each X in Z must equal sum_a X[a][unit] L_a : multiplication by T(1); so integral X <-> integral a
    ismult = all(X[l][j] == sum(X[a][unit]*L[a][l][j] for a in R) for X in Z for l in R for j in R)
    inZ = all(sum(H[i][l][(k,)]*L[a][l][j]-L[a][l][i]*H[l][j][(k,)] for l in R) == 0
              for a, i, j, k in product(R, repeat=4))
    print(f"{name}: s={s} g symmetric={sym} H=6g.x={six} dim Z={len(Z)} "
          f"every X is mult. by T(1)={ismult} all mults in Z={inZ}", flush=True)
    return f

if __name__ == "__main__":
    for n in range(0, 9):
        s, g = sn(n)
        f = report(f"S_{n}", s, g, 0)
        if n == 4: print("   f_S4 =", dict(f))
    # C_3: b_i b_j = b_{i+j}
    report("C_3", 3, {(i, j, k): int((i+j-k) % 3 == 0) for i, j, k in product(range(3), repeat=3)}, 0)
    # A_4: 1, w, w^2, V with V*V = 1+w+w^2+2V
    g = {}
    for i, j, k in product(range(4), repeat=3):
        if i < 3 and j < 3: v = int(k < 3 and (i+j-k) % 3 == 0)
        elif i < 3 or j < 3: v = int(k == 3)
        else: v = 2 if k == 3 else 1
        g[i, j, k] = v
    report("A_4", 4, g, 0)
