# full enumeration over rotations pi (2^|V|) and signatures (2^m)
from fractions import Fraction as Fr

import itertools
def full(name,n,E):
    m=len(E);T=[0,0,0]
    for rot in range(1<<n):
        # reverse rotation at v by swapping order of the incident edges: reorder E endpoints via permuting inc lists -> emulate by relabel
        for lam in range(1<<m):
            l=[lam>>e&1 for e in range(m)]
            x=stats_rot(n,E,l,rot)
            for i in range(3): T[i]+=x[i]
    N=1<<(n+m); print(name,"reg,good,bad =",[Fr(t,N) for t in T],"m/3=",Fr(m,3))
def stats_rot(n,E,lam,rot):

    m=len(E); inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append((i,0)); inc[b].append((i,1))
    for v in range(n):
        if rot>>v&1: inc[v]=inc[v][::-1]
    nxt={}
    for v in range(n):
        for k in range(3): nxt[inc[v][k]]=(inc[v][(k+1)%3],inc[v][(k+2)%3])
    tr=[[] for _ in range(m)]; vis=set(); f=0
    for i in range(m):
        for s in (0,1):
            for o in (0,1):
                if ((i,s),o) in vis: continue
                h,oo=(i,s),o
                while (h,oo) not in vis:
                    vis.add((h,oo)); e,sd=h; tr[e].append((f,sd))
                    o2=oo^lam[e]; g=(e,1-sd); vis.add((g,1-o2)); h=nxt[g][o2]; oo=o2
                f+=1
    r=g_=b=0
    for e in range(m):
        (f1,d1),(f2,d2)=tr[e]
        if f1!=f2: r+=1
        elif d1==d2: g_+=1
        else: b+=1
    return r,g_,b
full("theta",2,[(0,1)]*3)
full("K4",4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
full("K33",6,[(a,b) for a in(0,1,2) for b in(3,4,5)])
