# gamma-vector of h* of -K on P(O^r + O(a)...)-type smooth Fano: P = {(x in s-simplex cone)...}
from math import comb
from itertools import combinations_with_replacement as cwr
import sys
from fractions import Fraction
def hstar(L,d):
    a=[L(k) for k in range(d+1)]
    return [sum((-1)**j*comb(d+1,j)*a[i-j] for j in range(i+1)) for i in range(d+1)]
def gam(h):
    h=list(h); 
    while h and h[-1]==0: h.pop()
    s=len(h)-1; assert h==h[::-1],h
    g=[]
    for i in range(s//2+1):
        c=h[i]; g.append(c)
        for j in range(s-2*i+1): h[i+j]-=c*comb(s-2*i,j)
    return g
from functools import lru_cache
def bundle(s,a):
    # X=P(O+O(a1)+..+O(ar)) over P^s ; L=O(r+1)_P(1) twisted: -K=(r+1)xi + (s+1-sum a)H (xi=O(1) with sections sum O(a_i)), need base>0
    r=len(a); b=s+1-sum(a)
    if b<=0: return None
    d=s+r
    from collections import Counter
    def L(k):
        # sum over monomials degree k(r+1) in vars weight 0,a1..ar: C(k b + w + s, s)
        D=k*(r+1); W={ (0):0}
        # dp over degree,weight
        dp={(0,0):1}
        cnt=Counter(a)
        for w,c in cnt.items():
            nd={}
            for (q,ww),v in dp.items():
                for t in range(D-q+1):
                    key=(q+t,ww+w*t); nd[key]=nd.get(key,0)+v*comb(t+c-1,c-1)
            dp=nd
        by={}
        for (q,ww),v in dp.items(): by[ww]=by.get(ww,0)+v
        return sum(v*comb(k*b+ww+s,s) for ww,v in by.items())
    return d,L
bad=0;n=0
for d in range(2,11):
    for r in range(1,d):
        s=d-r
        for a in cwr(range(0,s+1),r):
            if sum(a)>s or len(set(a))>2: continue
            x=bundle(s,a)
            if not x: continue
            h=hstar(x[1],d); g=gam(h); n+=1
            if min(g)<0: bad+=1; print('NEG',s,a,h,g,flush=True)
    print('d',d,n,bad,flush=True)
