import pynauty,sys
from itertools import permutations
from math import factorial as f
def go(V,adj): 
    g=pynauty.autgrp(pynauty.Graph(len(V),adjacency_dict=adj)); return round(g[1]*10**g[2]),g[0]
for n in range(3,7):
  for k in range(1,n+1):
    V=list(permutations(range(n),k))
    D=[[sum(a!=b for a,b in zip(v,w)) for w in V] for v in V]
    for r in range(1,k+1):
      if k==n and r==1: continue
      o,_=go(V,{i:[j for j,x in enumerate(D[i]) if x==r] for i in range(len(V))})
      e=f(n)*f(k)*(2 if n==k else 1); print(n,k,r,o,'ok' if o==e else 'EXCEPTION ratio %s'%(o/e),flush=True)
def even(p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2==0
for n in (4,5,6):
    V=[p for p in permutations(range(n)) if even(p)]
    o,_=go(V,{i:[j for j,w in enumerate(V) if sum(a!=b for a,b in zip(v,w))==3] for i,v in enumerate(V)})
    print('Cay(A_n,3cyc)',n,o,f(n)**2)
