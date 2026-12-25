# high-precision recheck of apparent negatives, and well-conditioned search with mpmath
import mpmath as mp, random, sys
from math import factorial as F
mp.mp.dps=60
def poly(r):
    c=[mp.mpf(1)]
    for a in r:
        c=[(c[i] if i<len(c) else 0)-(a*c[i-1] if i else 0) for i in range(len(c)+1)]
    return c
def V(r): return [sum(1/(a-b) for j,b in enumerate(r) if j!=i) for i,a in enumerate(r)]
def conv(a,b):
    n=len(a);A=poly(a);B=poly(b)
    C=[sum(mp.mpf(F(n-i)*F(n-k+i))/(F(n)*F(n-k))*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)]
    r=mp.polyroots(C,maxsteps=2000,extraprec=400); assert max(abs(mp.im(z)) for z in r)<mp.mpf(10)**-25
    return sorted(mp.re(z) for z in r)
def rts(x):
    r=[mp.mpf(0)]
    for t in x: r.append(r[-1]+mp.exp(t))
    m=sum(r)/len(r); return [t-m for t in r]
def val(a,b,p):
    p=mp.mpf(p);h=conv(a,b)
    L=[-mp.log(sum(abs(v)**p for v in V(r)))/(p-1) for r in (a,b,h)]
    return L[2]-mp.log(mp.exp(L[0])+mp.exp(L[1]))
if __name__=='__main__':
    # shapes printed by pstam.py are relative to the first gap; sizes scanned
    T=[(5,1.02,[0]*4,[14,4.555,5.297,5.289]),(5,1.1,[0,-3.056,8.702,8.702],[-5.298]*4),(5,1.25,[0,.399,.454,10.341],[-3.659,-.673,-3.659,-.929]),
     (6,1.02,[0,-1.708,-1.749,7.692,.016],[-6.308,-6.308,-4.244,-6.308,-3.675]),(6,1.1,[0,-3.641,-3.641,-3.641,.012],[3.387,2.189,3.219,10.359,10.359]),
     (6,1.5,[0,-.267,-.377,8.195,8.195],[-1.667]+[-5.805]*4),(6,1.9,[0,0,0,.146,.659],[5.217,6.692,4.966,14,9.469])]
    for n,p,x,y in T:
        print(n,p,mp.nstr([mp.nstr(val(rts(x),rts([t+s for t in y]),p) for s in range(-10,11,2)),8),flush=True)
