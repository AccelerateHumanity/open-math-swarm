"""nauty orders for n<=5 (all 2<=r<=k<=n) and (6,6,4),(6,6,5)"""
import pynauty
from itertools import permutations
from math import factorial as f
for n in range(3,7):
  for k in range(2,n+1):
    V=list(permutations(range(n),k));ix={v:i for i,v in enumerate(V)}
    for r in range(2,k+1):
      if n==6 and k!=6: continue
      adj={i:[j for j,w in enumerate(V) if sum(a!=b for a,b in zip(v,w))==r] for i,v in enumerate(V)}
      g=pynauty.autgrp(pynauty.Graph(len(V),adjacency_dict=adj)); o=round(g[1]*10**g[2])
      e=f(n)*f(k)*(2 if n==k else 1)
      print(n,k,r,o,e,'' if o==e else 'EXCEPTION')
