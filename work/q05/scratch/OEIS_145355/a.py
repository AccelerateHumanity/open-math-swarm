from math import isqrt
from fractions import Fraction
f=1; best=0
for n in range(1,3001):
    f*=n
    s=isqrt(f)
    r = s if f-s*s <= s else s+1   # round(sqrt f): sqrt f < s+1/2 iff f < s^2+s+1/4 iff f<=s^2+s
    d=abs(r*r-f)
    if d==0: continue
    q=Fraction(r,d); a=int(q+Fraction(1,2))  # round half up
    if a>best: best=a; print(n,a,flush=True)
