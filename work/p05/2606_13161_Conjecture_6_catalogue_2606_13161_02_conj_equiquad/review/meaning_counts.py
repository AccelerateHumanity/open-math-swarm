"""Literal transcription of the Lean definitions (TorusMap, HasTwoEdgeCut, SameComponent, Mixed,
mixedCount, SplitWitnessed, Prime, EquiQuadrilateral), loops ALLOWED as in Lean.  Counts unsensed
classes, to compare with arXiv:2606.13161 Tables 1, 2 and arXiv:2601.15512 Table 6."""
from collections import Counter
from itertools import combinations
def orbits(n,gens):
    lab=[-1]*n;k=0
    for i in range(n):
        if lab[i]<0:
            st=[i];lab[i]=k
            while st:
                x=st.pop()
                for g in gens:
                    y=g[x]
                    if lab[y]<0: lab[y]=k;st.append(y)
            k+=1
    return k,lab
def analyse(s,a):
    n=len(s);s2=[s[s[i]] for i in range(n)]
    ncyc,_=orbits(n,[[a[s2[i]] for i in range(n)]])
    nc,comp=orbits(n,[s2,a])
    assert ncyc==2*nc                       # c = #cyc(rho)/2 is the number of components
    _,vert=orbits(n,[s])
    edges=[i for i in range(n) if i<a[i]]
    cut=False
    for p,q in combinations(edges,2):       # a set S of sigma-orbits, closed under all other edges
        b=[i if i in(p,a[p],q,a[q]) else a[i] for i in range(n)]
        if orbits(n,[s,b])[0]>1: cut=True;break
    mixed={v for v in range(n//4) if len({comp[d] for d in range(n) if vert[d]==v})>1}
    split=ncyc>=4 and any(len({vert[d] for d in range(n) if comp[d]==K and vert[d] in mixed})<=1 for K in range(nc))
    phi=[a[s[i]] for i in range(n)]
    k,l=orbits(n,[phi]);eq=set(Counter(l).values())=={4}
    loop=any(vert[d]==vert[a[d]] for d in range(n))
    return ncyc//2,(not cut and not split),eq,loop,split and not cut
def canon(s,a):
    n=len(s);inv=[0]*n
    for i in range(n):inv[s[i]]=i
    best=None
    for t in(s,inv):
        for r in range(n):
            num=[-1]*n;num[r]=0;o=[r];w=[]
            for x in o:
                for y in(t[x],a[x]):
                    if num[y]<0:num[y]=len(o);o.append(y)
                    w.append(num[y])
            if best is None or w<best:best=w
    return tuple(best)
def matchings(a,n):
    try:i=a.index(-1)
    except ValueError: yield a;return
    for j in range(i+1,n):
        if a[j]<0:
            a[i]=j;a[j]=i
            yield from matchings(a,n)
            a[i]=a[j]=-1
def nface(s,a):
    n=len(s);seen=[0]*n;k=0
    for i in range(n):
        if not seen[i]:
            k+=1
            while not seen[i]:seen[i]=1;i=a[s[i]]
    return k
for N in(1,2,3,4):
    n=4*N;s=[4*(i//4)+(i+1)%4 for i in range(n)];seen={}
    for a in matchings([-1]*n,n):
        if nface(s,a)!=N or orbits(n,[s,a])[0]>1:continue
        c=canon(s,a)
        if c not in seen: seen[c]=analyse(s,a)
    v=list(seen.values());P=[x for x in v if x[1]]
    print("all maps N",N,"classes",len(v),"loopless",sum(not x[3] for x in v),"prime",len(P),"prime with loop",sum(x[3] for x in P),
      "by c",sorted(Counter(x[0] for x in P).items()),"split only",sum(x[4] for x in v),
      "equi-quad",sum(x[2] for x in v),"prime equi c",sorted(x[0] for x in P if x[2]),flush=True)
for N in range(1,11):
    seen={}
    for p in range(1,N+1):
        if N%p:continue
        q=N//p
        for r in range(p):
            def red(x,y):
                t=y//q;return (x-t*r)%p+p*(y-t*q)
            s=[];a=[]
            for v in range(N):
                for d,(dx,dy) in enumerate(((1,0),(0,1),(-1,0),(0,-1))):
                    s.append(4*v+(d+1)%4);a.append(4*red(v%p+dx,v//p+dy)+(d+2)%4)
            seen[canon(s,a)]=analyse(s,a)
    print("lattice N",N,"classes",len(seen),"prime c",sorted(x[0] for x in seen.values() if x[1]),"nonprime c",sorted(x[0] for x in seen.values() if not x[1]),flush=True)
