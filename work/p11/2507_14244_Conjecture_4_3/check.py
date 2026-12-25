"""Exact check: for quadratic irrationals a=(r+sqrt d)/b, find the least n with f(n)=k for each 1<=k<=floor a."""
from math import isqrt, gcd
def fl(p, q, d, b):  # floor((p + q sqrt d)/b), b>0, d not a square
    s = isqrt(q*q*d)
    if q < 0: s = -s-1
    return (p + s)//b
worst = (0,); cnt = 0; miss = []
for d in range(2, 60):
    if isqrt(d)**2 == d: continue
    for b in range(1, 13):
        for r in range(-40, 41):
            fa = fl(r, 1, d, b)
            if not 1 <= fa <= 8: continue
            need = set(range(1, fa+1)); n = 0; cnt += 1
            while need and n < 200000:
                n += 1
                m = fl(r*n, n, d, b)
                v = fl((r*r+d)*n, 2*r*n, d, b*b) - fl(r*m, m, d, b)
                assert 0 <= v <= fa+1
                if v in need:
                    need.discard(v)
                    if n > worst[0]: worst = (n, r, d, b, v)
            if need: miss.append((r, d, b, sorted(need)))
print("parameters", cnt, "missing", miss, "largest least n (n,r,d,b,k)", worst)
