# 7.15(2), first half: for atoms a,b of every order, the shorter chain of [0,a v b] has length 2
import sys; T=sys.argv[1:]; sys.argv.append("u")
from flips import *
for t in T:
    n,M=cox(t);cs=set();S={}
    for c in itertools.permutations(range(n)):
        k=tuple(c.index(i)<c.index(j) for (i,j) in M)
        if k in cs: continue
        cs.add(k);N,cov=covers(cambrian(t,c));R=allorders(N,cov)
        for x in R:
            U,_,out=upsets(N,R[x]);j=joinf(U)
            for a,b in itertools.combinations(out[x],2):
                top=j(a,b);ls=[]
                for s in (a,b):
                    l=1
                    while s!=top: s=[w for w in out[s] if U[w]>>top&1][0];l+=1
                    ls.append(l)
                S[tuple(sorted(ls))]=S.get(tuple(sorted(ls)),0)+1
    print(t,S,flush=True)
