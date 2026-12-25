"""For every indecomposable 1324-avoider of length m<=9: check each step of the proof."""
from itertools import permutations, combinations
import sys
def avoids(p):
    m=len(p)
    for b in range(m):
        for c in range(b+1,m):
            if p[b]>p[c] and any(p[a]<p[c] for a in range(b)) and any(p[d]>p[b] for d in range(c+1,m)): return False
    return True
for m in range(2,int(sys.argv[1])+1):
    n=pairs=triples=0; tight=0
    for p in permutations(range(1,m+1)):
        if any(max(p[:k])==k for k in range(1,m)) or not avoids(p): continue
        n+=1
        E=[(i,j) for i in range(m) for j in range(i+1,m) if p[i]>p[j]]
        g=len(E)-(m-1); assert g>=0
        typ={}
        for i,j in E:
            S=any(p[z]<p[j] for z in range(i)); N=any(p[z]>p[i] for z in range(j+1,m))
            assert not(S and N); typ[i,j]='S' if S else 'N' if N else 'D'
        dom=[e for e in E if typ[e]=='D']
        if dom: T=set(dom[0]); pairs+=1
        else:
            T=next(set(e)|set(f) for e in E for f in E if set(e)&set(f) and typ[e]=='S' and typ[f]=='N'); triples+=1
        for v in range(m): assert v in T or any(v in e and (set(e)-{v})&T for e in E)
        left=sum(1 for e in E if not set(e)&T); assert left<=g
        for v in range(m):
            if len(T)<min(3,m): T.add(v)
        assert len(T)==min(3,m) and sum(1 for e in E if not set(e)&T)<=g
        best=min(sum(1 for e in E if not set(e)&set(t)) for t in combinations(range(m),2)); tight+=best>g
    print(m,"indecomposable avoiders",n,"dominating inversion",pairs,"triple needed",triples,"two entries do not suffice",tight,flush=True)
