# d=4: LP bound on hitting-set density for {x,2x,3x} in Z_N, N=2^S 3^T u, by (v2,v3) classes
from scipy.optimize import linprog
from fractions import Fraction as F
for S in range(2,9):
  for T in range(0,7):
    def mu(a,b): return (2.0**-(a+1) if a<S else 2.0**-S)*(2*3.0**-(b+1) if b<T else 3.0**-T)
    ix={(a,b):a*(T+1)+b for a in range(S+1) for b in range(T+1)}
    A=[]
    for (a,b) in ix:
      r=[0]*len(ix)
      for c in ((a,b),(min(a+1,S),b),(a,min(b+1,T))): r[ix[c]]-=1
      A.append(r)
    c=[0]*len(ix)
    for k,i in ix.items(): c[i]=mu(*k)
    s=linprog(c,A_ub=A,b_ub=[-1]*len(A),bounds=(0,1),method='highs')
    print(S,T,round(s.fun,7),end=' | ')
  print()
