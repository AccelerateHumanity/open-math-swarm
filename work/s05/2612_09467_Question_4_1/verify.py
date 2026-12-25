import sys
from search import *
import mpmath
mpmath.mp.dps = 60
def picf_val(b, per, reps=60):
    seq = [b] + list(per)*reps
    # evaluate truncations from the back with inf conventions
    def ev(s):
        x = None  # 1/inf = 0 start: value of empty tail is inf
        for c in reversed(s):
            if x is None: x = mpmath.mpf(c)
            elif x == 0: x = None
            else: x = c + 1/x
        return x
    return ev(seq), ev(seq[:-1])
def complete(E, cs):
    P = (1,0,0,1)
    for c in cs: P = mul(P, Mc(c))
    a,b,c,d = P; det = a*d-b*c
    Pinv = (d*det, -b*det, -c*det, a*det)
    xL1 = mob(E, F(cs[0])); y = mob(Pinv, xL1)
    assert y.denominator == 1
    return list(cs) + [int(y)]
allfail = []
for m in range(2, int(sys.argv[1])+1):
    if isqrt(m)**2 == m: continue
    u1, v1 = fund(m); n1 = u1*u1-m*v1*v1
    u, v = u1, v1
    for k in range(1, 30):
        par = 0 if n1**k == 1 else 1
        d = dist(F(u,v)); Lk = d if d%2==par else d+1
        if Lk > int(sys.argv[2]): break
        f = search((u,m*v,v,u), Lk)
        if not f: allfail.append((m,k,d,Lk))
        else:
            cs = complete((u,m*v,v,u), f[0])
            assert all(c != 0 for c in cs[1:]), cs
            assert len(cs) == Lk+1
            v1_, v2_ = picf_val(cs[0], cs[1:])
            r = mpmath.sqrt(m)
            ok = abs(abs(v1_) - r) < 1e-20 and abs(abs(v2_)-r) < 1e-20
            if not ok: print("NUMFAIL", m, k, cs, v1_, v2_)
        u, v = u*u1+m*v*v1, u*v1+v*u1
print("fails (non-min E included):", allfail[:50], len(allfail))
