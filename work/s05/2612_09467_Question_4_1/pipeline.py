# End-to-end test of the proof's construction:
#  E Pell matrix with det (-1)^l, L = minimal length = l (mod 2) of an ICF of u/v;
#  take ANY such ICF (geodesic, padded by [..,c-1,1] if parity is off), complete by Lemma 2.5,
#  check non-degeneracy (Lemma A), pad by Lemma B to length l, check numerically value = +-sqrt m.
import sys
from search import dist, mob, mul, Mc, fund, F, floor, isqrt
import mpmath
mpmath.mp.dps = 80
def geodesic(x):
    cs = []; y = x
    while y is not None:
        if y.denominator == 1: cs.append(int(y)); y = None; break
        n = floor(y)
        a, b = 1/(y-n), 1/(y-n-1)
        if dist(a) <= dist(b): cs.append(n); y = a
        else: cs.append(n+1); y = b
    return cs
def matprod(cs):
    P = (1,0,0,1)
    for c in cs: P = mul(P, Mc(c))
    return P
def complete(E, cs):
    P = matprod(cs); a,b,c,d = P; det = a*d-b*c
    Pinv = (d*det, -b*det, -c*det, a*det)
    y = mob(Pinv, mob(E, F(cs[0]))); assert y.denominator == 1
    return [cs[0]], list(cs[1:]) + [int(y)]
def lemmaB(per):
    if len(per) == 1: return per*3
    x, y = per[0], per[1]
    for s, z in [(1,-2),(-1,2),(2,-1),(-2,1)]:
        if x+z != 0 and y+s != 0: return [x+z, s, z, y+s] + per[2:]
    raise Exception
def val(b, per, reps):
    seq = [b] + per*reps; x = None
    for c in reversed(seq):
        if x is None: x = mpmath.mpf(c)
        elif x == 0: x = None
        else: x = c + 1/x
    return x
def check(m, b, per, E):
    # algebraic: M(b) A M(b)^-1 = +-[[u,mv],[v,u]]
    A = matprod(per); B = Mc(b); Binv = (0,1,1,-b)
    G = mul(mul(B, A), Binv)
    assert G[0] == G[3] and G[1] == m*G[2] and G[2] != 0
    assert all(a != 0 for a in per)
    r = mpmath.sqrt(m); ok = True
    for reps in (40, 41):
        for cut in range(len(per)):
            seq_v = None
        v1 = val(b, per, reps)
        ok &= v1 is not None and abs(abs(v1) - r) < mpmath.mpf(10)**-30
    return ok
Mx, Lmax = int(sys.argv[1]), int(sys.argv[2])
cnt = 0
for m in range(2, Mx+1):
    if isqrt(m)**2 == m: continue
    u1, v1 = fund(m); n1 = u1*u1-m*v1*v1
    for l in range(1, Lmax+1):
        u, v = u1, v1; best = None
        for k in range(1, 40):
            if n1**k == (-1)**l:
                d = dist(F(u,v)); L = d if (d-l) % 2 == 0 else d+1
                if d > l+1: break
                if L <= l and (best is None or L < best[0]): best = (L, u, v)
            u, v = u*u1+m*v*v1, u*v1+v*u1
        if best is None: continue
        L, u, v = best; E = (u, m*v, v, u)
        cs = geodesic(F(u, v))
        if len(cs) < L: cs = cs[:-1] + [cs[-1]-1, 1]
        assert len(cs) == L
        if L == 1:
            b, per = [u], [2*u]   # paper: sqrt(u^2+1) = [u, 2u]
            b = b[0]
        else:
            bl, per = complete(E, cs); b = bl[0]
        assert all(c != 0 for c in per), (m, l, cs, per)   # Lemma A
        while len(per) < l: per = lemmaB(per)
        assert len(per) == l
        if not check(m, b, per, E): print("NUMFAIL", m, l, b, per)
        cnt += 1
print("ok", cnt, "pairs (m,l) in M_{1,l} handled")
