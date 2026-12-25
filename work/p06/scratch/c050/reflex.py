# (A) r_P for polars of reduced reflexive simplices n=4,5 ; (B) r_{Pmax} for n=4..7   (2611.41076 Conj 3.12)
from fractions import Fraction as F
from math import comb,lcm
import itertools,sys
sys.setrecursionlimit(10000)
def egypt(k,r,mn):
    if k==1:
        if r.numerator==1 and r.denominator>=mn: yield (r.denominator,)
        return
    lo=max(mn,r.denominator//r.numerator+ (0 if F(1,max(1,r.denominator//r.numerator))<r else 1) if r.numerator else mn)
    hi=int(F(k)/r)
    for d in range(max(mn,int(1/r)),hi+1):
        if F(1,d)<r: 
            for t in egypt(k-1,r-F(1,d),d): yield (d,)+t
def npts(den):
    # monomials: sum a_i/d_i =1
    D=lcm(*den); w=sorted(D//d for d in den)[::-1]
    return D,w
def count(w,D):
    import numpy as np
    c=np.zeros(D+1,dtype=np.int64); c[0]=1
    for q in w:
        if q==1: c=np.cumsum(c)
        else:
            m=(D//q+1)*q; z=np.zeros(m if m>D else D+q,dtype=np.int64); z=np.concatenate([c,np.zeros((-len(c))%q,dtype=np.int64)])
            c=np.cumsum(z.reshape(-1,q),axis=0).ravel()[:D+1]
    return int(c[D])
n=4
res=[]
for den in egypt(5,F(1),2):
    D,w=npts(den); mu=1
    vol=F(D**5,1)
    for q in w: vol/=q
    mu=vol/D; h1=count(w,D)-5
    res.append(((8+2*h1)/mu-F(1,3),mu,w))
res.sort(); print(len(res)); print([(float(a),str(a),int(b),c) for a,b,c in res[:6]],flush=True)
def egy_best5():
    out=[]
    for den in egypt(6,F(1),2):
        D,w=npts(den); mu=F(D**5,1)
        for q in w: mu/=q
        # quick lower bound skip: h1>=0 ; use all but skip enormous D
        if D>400000: big.append(w)
        h1=count(w,D)-6; out.append(((12+4*h1)/mu+F(1,4)-F(5,12),mu,w))
    return sorted(out)
big=[]
o=egy_best5(); print(len(o),[(float(a),str(a),int(b),c) for a,b,c in o[:6]],flush=True)
