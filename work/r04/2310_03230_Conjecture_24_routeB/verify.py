"""All simply connected fixed polyhexes with <= N cells: trace the counterclockwise boundary, multiply the exact
matrices (Z[t]/(t^4-t^2+1), covers n=3 and n=6), compare with the colour criterion n0=n1=n2 mod 2."""
import sys
from collections import defaultdict
from gauge import *
N=int(sys.argv[1])
NB=[(2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2)]
def boundary(R):
    out={}
    for P in R:
        for x in C:
            v=(P[0]+x[0],P[1]+x[1]); e=(rot(x)[0]-x[0],rot(x)[1]-x[1])
            r=(v[0]+e[0]+e[1],v[1]-e[0])     # centre of the cell on the right
            if r not in R:
                assert v not in out; out[v]=e
    v0=min(out); v=v0; seq=[]
    while True:
        e=out[v]; seq.append(e); v=(v[0]+e[0],v[1]+e[1])
        if v==v0: break
    return seq,len(seq)==len(out)
def tr(M): return add(M[0][0],M[1][1])
level={frozenset([(0,0)])}
sgn=defaultdict(lambda:defaultdict(int))
for n in range(1,N+1):
    ok=0;til=0
    for R in level:
        seq,simple=boundary(R)
        if not simple: continue
        M=I
        for e in seq: M=mm(C[e],M)
        cnt=[0,0,0]
        for P in R: cnt[P[0]%3]+=1
        good=len({x%2 for x in cnt})==1
        if good:
            assert M in (I,mneg(I)); til+=1; sgn[tuple(sorted(cnt))][1 if M==I else -1]+=1
        else: assert tr(M)==Z
        ok+=1
    print(n,"cells: loops",ok,"tilable",til,flush=True)
    if n<N:
        new=set()
        for R in level:
            for P in R:
                for a in NB:
                    T=(P[0]+a[0],P[1]+a[1])
                    if T not in R:
                        S=R|{T}; m=min(S)
                        # normalise by translations of the cell lattice
                        new.add(frozenset((x-m[0],y-m[1]) for x,y in S))
        level=new
for k in sorted(sgn): print(k,dict(sgn[k]))
