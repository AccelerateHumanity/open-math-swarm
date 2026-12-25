# m=1 mod 3, D=3: exact positions A..B containing 0..3 with t0=t3; other visits: distinct vertices each with an outside partner,
# or identified with one another (when the simple-graph rule allows it)
import itertools,arc,win3,sys
win3.M=1
def ident(ps):   # partitions of ps into singletons / pairs (pair = same vertex, complete)
    if not ps: yield []; return
    a=ps[0]
    for r in ident(ps[1:]): yield [(a,)]+r
    for b in ps[1:]:
        for r in ident([x for x in ps[1:] if x!=b]): yield [(a,b)]+r
def go(A,B,d):
    c={};ex=[]; ps=[x for x in range(A,B+1) if x not in(0,3)]
    for part in ident(ps):
        lab={0:0,3:0}
        for cl in part:
            for x in cl: lab[x]=cl[0] if cl[0]!=0 else 99
        E=[frozenset((lab[i],lab[i+1])) for i in range(A,B)]
        if any(len(e)<2 for e in E) or len(set(E))<len(E): continue
        S=[cl[0] for cl in part if len(cl)==1]
        for f in itertools.product(range(3),repeat=len(S)):
            for p in itertools.permutations(range(len(S))):
                L=[(lab[i],(1,1)) for i in range(A,B)]
                pts=[(lab[B],B%3)]+[(lab[S[j]],(S[j]+f[j])%3) for j in p]
                for q in range(len(pts)):
                    nx=pts[q+1][1] if q+1<len(pts) else A+1
                    L.append((pts[q][0],((nx-pts[q][1])%3,0)))
                r=arc.wins(tuple(L),d);c[r]=c.get(r,0)+1
                if r is None: ex.append((part,f,p))
    print(A,B,d,c,len(ex),ex[:6],flush=True)
go(0,5,0);go(0,5,3);go(-1,4,0);go(-1,4,3);go(-1,5,0);go(-1,5,2)
