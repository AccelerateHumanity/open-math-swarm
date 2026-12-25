"""Independent recheck (proof reviewer).
1. two-point system: exact enumeration.  2. rotations by 1/n: hitting times of B(0,1/8),B(1/2,1/8), strong transitivity bound.
3. exact interval check of the non-syndetic inequality.  4. all eventually constant systems on 2 and 3 points:
   how often strong transitivity holds without syndetical transitivity (under collective convergence)."""
from fractions import Fraction as Q
from itertools import product
from math import exp
# 1
sw=(1,0); idm=(0,1)
def images(fs,x):
    out=[]
    for f in fs: x=f[x]; out.append(x)
    return out
for a in (0,1):
    o=images([sw,sw]+[idm]*50,a)
    assert set(o[:2])=={0,1}
    assert [n+1 for n,y in enumerate(o) if y==1-a]==[1]
print("1 ok: N({0},{1})={1}, M=2 works")
# 2a exact: least cover time for U=ball(0,eps): shifts H_1..H_M leave circular gaps < 2 eps
def cover_time(eps):
    import bisect
    pts=[];h=Q(0);n=0
    while True:
        n+=1;h+=Q(1,n);bisect.insort(pts,h%1)
        g=max([pts[k+1]-pts[k] for k in range(len(pts)-1)]+[pts[0]+1-pts[-1]])
        if g<2*eps: return n      # open arcs of radius eps round these points cover the circle
for eps in (Q(1,4),Q(1,8),Q(1,20),Q(1,50)):
    M=cover_time(eps)
    N=int(1/eps)                  # 1/(N+1)<eps
    h=Q(0);HN=None;n=0
    while HN is None or h<HN+1:
        n+=1;h+=Q(1,n)
        if n==N: HN=h
    assert M<=n; print("2a eps",eps,"least cover time",M,"<= proof bound",n)
# 2b hitting-time gaps in floating point (illustration)
h=0.;last=0;gaps=[]
for n in range(1,6*10**6):
    h+=1/n
    if .25<h%1<.75:
        if n-last>1: gaps.append((last,n))
        last=n
print("2b gaps",gaps); print("   ratios",[round(b/a,4) for a,b in gaps if a],"exp(1/2)=",round(exp(.5),4))
# 3 the proof's window, exact rationals: L>4(K+1), m>H_L, i least with H_i>=m, all n in [i,i+K] satisfy m<=H_n<m+1/4
for K in (1,2,3,5,10,20):
    L=4*(K+1)+1; h=Q(0);n=0
    while n<L: n+=1;h+=Q(1,n)
    m=h.numerator//h.denominator+1
    while h<m: n+=1;h+=Q(1,n)
    i=n
    for t in range(K+1):
        assert m<=h<m+Q(1,4); n+=1;h+=Q(1,n)
    print("3 K",K,"window starts at",i,"with m =",m)
# 4 finite spaces, f_1,f_2 arbitrary, f_n=g for n>=3 (then the tails converge collectively to g)
for k in (2,3):
    maps=list(product(range(k),repeat=k)); st=bad=0; badbij=0
    for f1,f2,g in product(maps,repeat=3):
        fs=[f1,f2]+[g]*(4*k+12)           # preperiod<=k, period<=k, so this is past the transient
        orb=[images(fs,x) for x in range(k)]
        if any(len(set(o))<k for o in orb): continue
        st+=1
        tail=[set(o[2+k:]) for o in orb]  # values taken infinitely often
        if any(len(t)<k for t in tail):
            bad+=1; badbij+=all(len(set(q))==k for q in (f1,f2,g))
    print("4 |X| =",k,": strongly transitive",st,", of these not syndetically transitive",bad,"(all maps bijective:",badbij,")")
