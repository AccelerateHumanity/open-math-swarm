# Test Bandini-Valentino Conj 1.1(3) for odd n = dim S_{k,m}(Gamma0(t)):
# need P(w)=det(T*diag(w^{i-c}) - I) != 0 in F_p[w,w^-1], c=(n+1)/2, using Dalal's matrices.
import random, sys, itertools
from math import comb

def lucas(nn, kk, p):
    r = 1
    while nn or kk:
        a, b = nn % p, kk % p
        if b > a: return 0
        r = r * comb(a, b) % p
        nn //= p; kk //= p
    return r

class GF:
    def __init__(self, p, e):
        self.p, self.e = p, e
        self.size = p**e
        # find irreducible poly giving primitive element x
        while True:
            f = [random.randrange(p) for _ in range(e)] + [1]
            if self._try(f): break
    def _try(self, f):
        p, e = self.p, self.e
        N = self.size
        exp = [0]*(N-1); log = {}
        cur = [1] + [0]*(e-1)
        for i in range(N-1):
            v = 0
            for c in reversed(cur): v = v*p + c
            if v in log: return False
            exp[i] = v; log[v] = i
            # multiply by x
            nxt = [0] + cur[:-1]
            top = cur[-1]
            for t in range(e): nxt[t] = (nxt[t] - top*f[t]) % p
            cur = nxt
        self.exp, self.log = exp, log
        # addition table via digit vectors: precompute digits
        self.dig = [self._digits(v) for v in range(N)]
        return True
    def _digits(self, v):
        d = []
        for _ in range(self.e): d.append(v % self.p); v //= self.p
        return tuple(d)
    def frm(self, d):
        v = 0
        for c in reversed(d): v = v*self.p + c
        return v
    def add(self, a, b):
        p = self.p
        return self.frm([(x+y) % p for x, y in zip(self.dig[a], self.dig[b])])
    def neg(self, a):
        p = self.p
        return self.frm([(-x) % p for x in self.dig[a]])
    def mul(self, a, b):
        if a == 0 or b == 0: return 0
        return self.exp[(self.log[a]+self.log[b]) % (self.size-1)]
    def inv(self, a):
        return self.exp[(-self.log[a]) % (self.size-1)]
    def scal(self, c):  # embed F_p element
        return self.frm([c % self.p] + [0]*(self.e-1))
    def pw(self, a, k):
        if a == 0: return 0
        return self.exp[(self.log[a]*k) % (self.size-1)]

def det(F, M):
    n = len(M); M = [row[:] for row in M]; d = F.scal(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col]), None)
        if piv is None: return 0
        if piv != col: M[col], M[piv] = M[piv], M[col]; d = F.neg(d)
        d = F.mul(d, M[col][col]); iv = F.inv(M[col][col])
        for r in range(col+1, n):
            if M[r][col]:
                fct = F.neg(F.mul(M[r][col], iv))
                M[r] = [F.add(x, F.mul(fct, y)) for x, y in zip(M[r], M[col])]
    return d

def Tmat(q, p, j, n):
    eps = (-1)**(j+1)
    eta = lambda a, b: lucas(j+(n-a)*(q-1), j+(n-b)*(q-1), p)
    T = [[0]*n for _ in range(n)]
    for a in range(1, n+1):
        for b in range(1, n+1):
            v = (a == b) - eta(a, b) - eps*eta(a, n+1-b) + eps*(a == n+1-b)
            T[a-1][b-1] = v % p
    return T

def rank_p(M, p):
    M = [r[:] for r in M]; n = len(M); rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, n) if M[r][col] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; iv = pow(M[rk][col], p-2, p)
        for r in range(n):
            if r != rk and M[r][col] % p:
                f = M[r][col]*iv % p
                M[r] = [(x - f*y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk

if __name__ == "__main__":
    fields = {}
    for (p, r) in [(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(5,2),(3,3)]:
        q = p**r
        e = {3:11,5:7,7:6,11:5,13:5}[p]
        F = GF(p, e)
        bad = []
        for j in range(q-1):
            for n in range(1, int(sys.argv[1]) if len(sys.argv)>1 else 40, 2):
                T = Tmat(q, p, j, n)
                rk = rank_p(T, p)
                # sanity: T idempotent?
                c = (n+1)//2
                zero = 0
                for trial in range(4):
                    w = random.randrange(1, F.size)
                    Mw = [[F.mul(F.scal(T[a][b]), F.pw(w, (b+1-c) % (F.size-1))) for b in range(n)] for a in range(n)]
                    for a in range(n): Mw[a][a] = F.add(Mw[a][a], F.neg(F.scal(1)))
                    if det(F, Mw) == 0: zero += 1
                    else: break
                if zero == 4: bad.append((j, n, rk))
        print("q=%d p=%d: suspicious (j,n,rank)=" % (q, p), bad, flush=True)
