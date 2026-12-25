import sys
from search import *
def allpaths(E, L):
    x = mob(E, None); out = []
    def rec(P, y, r, cs):
        if r == 0:
            if y is None:
                x1 = F(cs[0]); xl1 = mob(P, F(0))
                out.append((tuple(cs), mob(E, x1) != xl1))
            return
        if dist(y) > r or y is None: return
        for c in range(floor(y)-r-2, ceil(y)+r+3):
            if c == 0 and cs: continue
            rec(mul(P, Mc(c)), (None if y == c else 1/(y-c)), r-1, cs+[c])
    rec((1,0,0,1), x, L, [])
    return out
for m in range(2, int(sys.argv[1])+1):
    if isqrt(m)**2 == m: continue
    u1, v1 = fund(m); n1 = u1*u1-m*v1*v1
    u, v = u1, v1
    for k in range(1, 4):
        par = 0 if n1**k == 1 else 1
        d = dist(F(u,v)); Lk = d if d%2==par else d+1
        ps = allpaths((u,m*v,v,u), Lk)
        nb = sum(1 for p in ps if not p[1])
        if nb: print(m, k, "u/v=%d/%d"%(u,v), "d",d,"L",Lk, "good", [p[0] for p in ps if p[1]][:3], "bad", [p[0] for p in ps if not p[1]][:3])
        u, v = u*u1+m*v*v1, u*v1+v*u1
