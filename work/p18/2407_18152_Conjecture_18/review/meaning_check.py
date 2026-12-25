"""Exact check of the reading of f, its Hessian and Z(f) against the displays for S_4 in
arXiv:2407.18152v4 (pp. 16-17), and dim Z(f) for S_0..S_6, plus the effect of characteristic 3."""
import itertools, sympy as sp
from math import factorial
from functools import lru_cache
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
@lru_cache(None)
def chi(la, mu):  # Murnaghan-Nakayama through beta numbers
    if not mu: return 1
    r, L = mu[0], len(la); b = [la[i]+L-1-i for i in range(L)]; t = 0
    for i, x in enumerate(b):
        y = x-r
        if y >= 0 and y not in b:
            s = (-1)**sum(y < z < x for z in b)
            c = sorted(b[:i]+b[i+1:]+[y], reverse=True)
            t += s*chi(tuple(v for v in (c[j]-(L-1-j) for j in range(L)) if v), mu[1:])
    return t
def z(mu):
    p = 1
    for k in set(mu): p *= k**mu.count(k)*factorial(mu.count(k))
    return p
def kron(ch, ze):
    s = len(ch); R = range(s)
    return [[[int(sum(sp.Rational(ch[i][t]*ch[j][t]*ch[k][t], ze[t]) for t in R)) for k in R] for j in R] for i in R]
def centre_dim(g, p=None):
    s = len(g); rows = []
    for i, j, k in itertools.product(range(s), repeat=3):   # 6*(sum g_ilk X_lj - X_li g_ljk)=0
        r = [0]*(s*s)
        for l in range(s): r[l*s+j] += 6*g[i][l][k]; r[l*s+i] -= 6*g[l][j][k]
        rows.append([v % p for v in r] if p else r)
    q = p or 1000003   # a rank mod a prime is at most the rank over Q; equality with s follows as dim >= s
    piv = {}; rk = 0
    for r in rows:
        r = [v % q for v in r]
        for c in range(s*s):
            if r[c]:
                if c in piv:
                    f = r[c]; r = [(a-f*b) % q for a, b in zip(r, piv[c])]
                else:
                    iv = pow(r[c], -1, q); piv[c] = [a*iv % q for a in r]; rk += 1; break
    return s*s-rk
# S_4 with the paper's numbering (Table 11); class sizes 1,6,8,6,3
ch = [[1,1,1,1,1],[1,-1,1,-1,1],[2,0,-1,0,2],[3,1,0,-1,-1],[3,-1,0,1,-1]]; ze = [24,4,3,4,8]
g = kron(ch, ze); x = sp.symbols('x1:6'); R = range(5)
f = sp.expand(sum(g[i][j][k]*x[i]*x[j]*x[k] for i in R for j in R for k in R))
x1,x2,x3,x4,x5 = x
F = x1**3+x3**3+x4**3+x5**3+3*x1*x2**2+3*x1*x3**2+3*x1*x4**2+3*x1*x5**2+3*x2*x3**2+3*x3*x4**2+3*x3*x5**2+3*x4**2*x5+3*x4*x5**2+6*x2*x4*x5+6*x3*x4*x5
print("f_S4 equals the paper's display:", sp.expand(f-F) == 0)
H = sp.hessian(f, x)
P = 6*sp.Matrix([[x1,x2,x3,x4,x5],[x2,x1,x3,x5,x4],[x3,x3,x1+x2+x3,x4+x5,x4+x5],[x4,x5,x4+x5,x1+x3+x4+x5,x2+x3+x4+x5],[x5,x4,x4+x5,x2+x3+x4+x5,x1+x3+x4+x5]])
print("Hessian equals the paper's display:", (H-P).expand() == sp.zeros(5))
a,b,c,d,e = sp.symbols('a b c d e')
X = (P/6).subs(dict(zip(x,(a,b,c,d,e))), simultaneous=True)
print("the paper's X_4 lies in Z(f):", (H*X-X.T*H).expand() == sp.zeros(5), "; dim Z(f) =", centre_dim(g))
for n in range(7):
    ps = list(parts(n)); G = kron([[chi(l, m) for m in ps] for l in ps], [z(m) for m in ps])
    print("n", n, "s", len(ps), "dim Z(f)", centre_dim(G), "| char 5:", centre_dim(G, 5), "| char 3:", centre_dim(G, 3), "| max g", max(v for A in G for B in A for v in B))
