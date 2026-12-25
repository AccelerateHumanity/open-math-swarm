# local lemma, wide test: D_{s,n} = 1/((q)_{s-2}(q)_{n+2}) - q^{3m+4}(1-q^m)/((q)_s(q)_n), m=s/2-1. exact mod 2^61-ish? use python ints via object numpy
from numba import njit
import numpy as np
@njit
def run(s,n,M):
    m=s//2-1
    x=np.zeros(M,np.float64)
    def_=0
    return x
def test(s,n,M):
    m=s//2-1; x=np.zeros(M,dtype=object)
    def add(p,c):
        if p<M: x[p]+=c
    for a,ca in ((0,1),(s-1,-1)):
        for b,cb in ((0,1),(s,-1)): add(a+b,ca*cb)
    for a,ca in ((0,1),(m,-1)):
        for b,cb in ((0,1),(n+1,-1)):
            for c,cc in ((0,1),(n+2,-1)): add(3*m+4+a+b+c,-ca*cb*cc)
    for i in list(range(1,s+1))+list(range(1,n+3)):
        for r in range(i): 
            x[r::i]=np.cumsum(x[r::i])
    neg=np.nonzero(x<0)[0]
    return neg[:5].tolist()
bad=[]
for s in list(range(4,31,2))+[40,50]:
    for n in list(range(0,31))+[40,60]:
        g=test(s,n,500)
        if g: bad.append((s,n,g))
print(bad)
for s in (4,6,8,10):
    for n in (0,1,2,5,10): 
        g=test(s,n,3000)
        if g: print(s,n,g)
print('ok')
