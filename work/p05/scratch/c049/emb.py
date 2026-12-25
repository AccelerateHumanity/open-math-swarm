# exact expectation of regular/good/bad singular edges over all embeddings (2605.01410 Conj 1)
import itertools
from fractions import Fraction as Fr
def run(name,n,E):
    m=len(E); inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append((i,0)); inc[b].append((i,1))
    assert all(len(x)==3 for x in inc)
    nxt={}
    for v in range(n):
        for k in range(3): nxt[inc[v][k]]=(inc[v][(k+1)%3],inc[v][(k+2)%3])
    reg=good=bad=0
    # rotations are equivalent to twists, so fix pi and sum over signatures
    for lam in range(1<<m):
        # states (halfedge out, orientation o)
        seen=[[None,None] for _ in range(m)]  # per edge: two traversals
        tr=[[] for _ in range(m)]
        vis=set();f=0
        for i in range(m):
            for s in(0,1):
                for o in(0,1):
                    if ((i,s),o) in vis: continue
                    h,oo=(i,s),o; walk=[]
                    while (h,oo) not in vis:
                        vis.add((h,oo)); e,sd=h
                        tr[e].append((f,sd))
                        o2=oo^(lam>>e&1)
                        # reversed traversal: arriving at other end with orientation o2, leave
                        g=(e,1-sd)
                        rv=(g,1-o2)
                        vis.add(rv)
                        h=nxt[g][o2]; oo=o2
                    f+=1
        for e in range(m):
            assert len(tr[e])==2,(tr[e])
            (f1,d1),(f2,d2)=tr[e]
            if f1!=f2: reg+=1
            elif d1==d2: good+=1
            else: bad+=1
    N=1<<m
    print(name,"m/3=",Fr(m,3),"bad",Fr(bad,N),"good",Fr(good,N),"reg",Fr(reg,N),float(Fr(3*bad,N*m)),float(Fr(3*good,N*m)),float(Fr(3*reg,N*m)),flush=True)
run("theta",2,[(0,1)]*3)
run("K4",4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
run("necklace4",4,[(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)])
run("K33",6,[(a,b) for a in(0,1,2) for b in(3,4,5)])
run("prism",6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])
run("cube",8,[(a,a^b) for a in range(8) for b in(1,2,4) if a<a^b])
run("petersen",10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)])
