import numpy as np, itertools
from sympy import primerange
def geo(n,s): # (x^{ns}-1)/(x^s-1)
    a=np.zeros((n-1)*s+1,dtype=object); a[::s]=1; return a
def mul(a,b): return np.convolve(a.astype(np.int64),b.astype(np.int64))
def div(a,b):
    a=list(map(int,a)); b=list(map(int,b)); q=[0]*(len(a)-len(b)+1)
    nz=[(i,c) for i,c in enumerate(b) if c]
    for i in range(len(q)):
        q[i]=a[i]
        if q[i]:
            for j,c in nz: a[i+j]-=q[i]*c
    return np.array(q,dtype=np.int64)
def ph(p): return np.ones(p,dtype=np.int64)
def up(a,s):
    r=np.zeros((len(a)-1)*s+1,dtype=np.int64); r[::s]=a; return r
def phpq(p,q): return div(up(ph(p),q),ph(p))
print("Q01")
P=list(primerange(2,60))
for p in P[:9]:
    for q in P[:12]:
        if p==q: continue
        f=mul(mul(ph(q),ph(q)),up(phpq(p,q),p))
        neg=np.nonzero(f<0)[0]
        if len(neg)==0: print(p,q,"NONNEG")
        elif p>2: print(p,q,'q=%d mod p'%(q%p),"q=%d mod p^2"%(q%(p*p)),"first neg",neg[:4],"min",f.min())
