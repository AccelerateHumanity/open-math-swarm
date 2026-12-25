from p4types import *
import sys
def E2(lam):
    """E[i,j] = a(i,j)+a(B-i,j)+a(i,A-j)+a(B-i,A-j), separately listed"""
    n=1+sum(lam);A=1+sum(x//2 for x in lam);return A,n-A,bip(lam)
n=int(sys.argv[1]);L=[l for l in parts(n-1) if len(l)>=3]
from collections import defaultdict
g=defaultdict(list)
for l in L:g[len(l)].append(l)
stat=defaultdict(Counter)
for ll,X in g.items():
  dat={l:data(l) for l in X}
  for x,y in itertools.combinations(X,2):
    dx,dy=dat[x],dat[y]
    if {dx[2],dx[3]}!={dy[2],dy[3]}: continue
    a=1
    while x.count(a)==y.count(a): a+=1
    de=x.count(a)-y.count(a); d1=x.count(a+1)-y.count(a+1)
    Ex,Ey=dx[5],dy[5]
    diffs=[]
    for t in set(Ex)|set(Ey):
        if Ex[t]!=Ey[t]:
            for S in {tuple(sorted(t))}: diffs.append((S[0]+S[1],S[0],S[1],Ex[t]-Ey[t]))
    diffs.sort()
    k=diffs[0][0]
    stat[a%2][k-a, tuple((d[1]-a//2,d[2]-a//2,round(d[3]/de,2)) for d in diffs if d[0]==k), ll if a%2 else 0, d1/de if a%2 else 0, 'same' if dx[2]==dy[2] else 'flip']+=1
for p in stat:
  print("a parity",p)
  for k,v in stat[p].most_common(40): print("  ",v,k)
