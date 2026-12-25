# Independent exact check of the proof of Conj. 4.5 (arXiv:2507.14244).
# Numbers (u+v*sqrt(d))/w are handled with integers only (isqrt); no floating point.
from math import isqrt
from fractions import Fraction as F
import random
class Q:                       # u+v*sqrt(d), u,v rational, d fixed nonsquare (or v=0)
    def __init__(s,u,v,d): s.u,s.v,s.d=F(u),F(v),d
    def __add__(s,o): o=s.c(o); return Q(s.u+o.u,s.v+o.v,s.d)
    def c(s,o): return o if isinstance(o,Q) else Q(o,0,s.d)
    def __sub__(s,o): o=s.c(o); return Q(s.u-o.u,s.v-o.v,s.d)
    def __mul__(s,o): o=s.c(o); return Q(s.u*o.u+s.v*o.v*s.d,s.u*o.v+s.v*o.u,s.d)
    def inv(s): n=s.u**2-s.v**2*s.d; return Q(s.u/n,-s.v/n,s.d)
    def sign(s):
        u,v=s.u,s.v
        if v==0: return (u>0)-(u<0)
        if u>=0 and v>0: return 1
        if u<=0 and v<0: return -1
        t=u*u-v*v*s.d
        return ((t>0)-(t<0))*(1 if u>0 else -1)
    def lt(s,o): return (s-o).sign()<0
    def le(s,o): return (s-o).sign()<=0
    def floor(s):
        w=s.u.denominator*s.v.denominator
        U=int(s.u*w);V=int(s.v*w)
        r=isqrt(V*V*s.d)
        if V<0: r=-r-(1 if r*r!=V*V*s.d else 0)
        return (U+r)//w
def f(al,n): return (al*al*n).floor()-(al*(al*n).floor()).floor()
def test(al,stats):
    be=al.inv(); b2=be*be; a=be.floor(); b=b2.floor()
    assert Q(a,0,al.d).lt(be)                       # beta not an integer
    for n in range(1,60): assert f(al,n) in (0,1)
    assert f(al,1)==0
    def triple(k,m,n):
        return k>=1 and Q(m,0,al.d).lt(be*k) and (b2*k).le(Q(n,0,al.d)) and Q(n,0,al.d).lt(be*(m+1))
    def good(k,m,n):
        assert (al*n).floor()==m and f(al,n)==1
    if Q(b,0,al.d).lt(b2) is False:
        assert triple(1,a,b); good(1,a,b); stats['sq']+=1; return
    if triple(1,a,b+1): good(1,a,b+1); stats['k=1']+=1; return
    e1=Q(a+1,0,al.d)-be; e2=b2-b
    N=2
    while True:                                    # first N meeting the three eps conditions
        x=be*N; y=b2*N
        p=(x+F(1,2)).floor(); q=(y+F(1,2)).floor()
        dx=x-p; dy=y-q
        if dx.sign()<0: dx=dx*-1
        if dy.sign()<0: dy=dy*-1
        eps=dx if dy.lt(dx) else dy
        if eps.lt(e1) and eps.lt(e2) and (eps*(be+1)).lt(be-1): break
        N+=1
        if N>200000: stats['noN']+=1; return
    assert triple(N-1,p-a-1,q-b),(al.u,al.v,al.d,N)
    good(N-1,p-a-1,q-b); stats['k=N-1']+=1; stats['maxN']=max(stats['maxN'],N)
from collections import Counter
S=Counter(); seen=0
for d in range(2,60):
    if isqrt(d)**2==d: continue
    for w in range(1,10):
        for v in (1,-1):
            for u in range(-12,13):
                al=Q(F(u,w),F(v,w),d)
                if al.sign()>0 and al.lt(Q(1,0,d)): test(al,S); seen+=1
print('quadratic irrationals',seen,dict(S))
T=Counter(); seen=0                                # rationals j/k, j>1: same argument applies
from math import gcd
for k in range(3,45):
    for j in range(2,k):
        if gcd(j,k)==1: test(Q(F(j,k),0,2),T); seen+=1
print('rationals not 1/b',seen,dict(T))
for b in range(2,40): assert all(f(Q(F(1,b),0,2),n)==0 for n in range(1,3*b*b))
print('1/b: f=0 on tested range')
