"""delta=0. State g[0..a+1], g[0]=0, g[a+1]=b, g[j]=# east steps at height < j, g[j]<=A[j]=floor(b(j-1)/a) for 1<=j<=a.
Row: g'[j]=g[j]-1 if g[j]>g[j-1] else min(A[j],g'[j+1]).  Row statistics per orbit."""
import sys
from math import gcd
from fractions import Fraction
from collections import Counter
def states(a,b):
    A=[0]+[b*(j-1)//a for j in range(1,a+1)]+[b]
    def rec(j,g):
        if j==a+1: yield tuple(g)+(b,);return
        for v in range(g[-1],A[j]+1): yield from rec(j+1,g+[v])
    return A,list(rec(1,[0]))
def row(g,A,a):
    n=list(g)
    for j in range(a,0,-1): n[j]=g[j]-1 if g[j]>g[j-1] else min(A[j],n[j+1])
    return tuple(n)
if __name__=="__main__":
  for a in range(2,int(sys.argv[1])+1):
    for b in range(a+1,int(sys.argv[2])-a):
        if gcd(a,b)>1: continue
        A,S=states(a,b);N=a+b-1;seen=set();tab=Counter()
        for s in S:
            if s in seen: continue
            o=[];q=s
            while q not in seen: seen.add(q);o.append(q);q=row(q,A,a)
            assert q==s and N%len(o)==0
            v=tuple(sum(g[j]>g[j-1] for g in o)*N//len(o) for j in range(1,a+1))
            assert sum(v)==(a-1)*(b-1)
            tab[v]+=1
        print(a,b,N,len(S),dict(tab) if len(tab)<9 else (len(tab),list(tab.items())[:4]))
