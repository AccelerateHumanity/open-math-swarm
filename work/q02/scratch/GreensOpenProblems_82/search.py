# min distinct zeros on [0,1) of sum_{a in A}cos(2 pi a t), |A|=n, A in [-M,M] (upper bounds for minZeros)
import numpy as np, sympy as sp, sys
from functools import reduce
from math import gcd
t=sp.symbols('t')
def exact(c):  # c[j]=multiplicity of freq +-j
    p=sp.Poly(sum(ci*sp.chebyshevt(j,t) for j,ci in enumerate(c)),t)
    m1=1 if p.eval(-1)==0 else 0
    return 2*(p.count_roots(-1,1)-m1)+m1   # p(1)=n>0
M=int(sys.argv[1]); G=700
x=(np.arange(G)+.5)*np.pi/G
C=np.cos(np.outer(np.arange(M+1),x)).astype(np.float32)
# enumerate all c in {0,1}x{0,1,2}^M in blocks
L=M//2
def allv(k):
    g=np.indices((3,)*k).reshape(k,-1).T if k else np.zeros((1,0),int); return g.astype(np.int8)
lo=allv(L); hi=allv(M-L)
vlo=lo@C[1:L+1]; vhi=hi@C[L+1:]
slo=lo.sum(1)
best={}
for c0 in (0,1):
  for h in range(len(hi)):
    v=vlo+vhi[h]+c0
    s=v>0
    sc=2*(s[:,1:]!=s[:,:-1]).sum(1)
    n=slo+hi[h].sum()+c0
    for N in np.unique(n):
        idx=np.where(n==N)[0]
        m=sc[idx].min()
        for i in idx[sc[idx]==m][:3]:
            c=[c0]+list(map(int,lo[i]))+list(map(int,hi[h]))
            best.setdefault(int(N),{}).setdefault(int(m),[])
            if len(best[int(N)][int(m)])<200: best[int(N)][int(m)].append(c)
for N in sorted(best):
    if N==0: continue
    r=None
    for m in sorted(best[N]):
        if r and r[0]<=m: break
        for c in best[N][m]:
            e=exact(c)
            if r is None or e<r[0]: r=(e,c)
            if e<=m: break
    print(N,r,flush=True)
