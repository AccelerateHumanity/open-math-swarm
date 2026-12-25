"""Closure of (n, D) pairs under disjoint union and join, starting from
domination polynomials of all connected graphs with <=6 vertices (via networkx atlas).
Search for multiquadratic splitting fields with new square classes."""
import sys, itertools, cypari2, networkx as nx
from networkx.generators.atlas import graph_atlas_g
pari=cypari2.Pari(); pari.allocatemem(4*10**8)
from analyze import fieldclasses, rank
x=pari('x'); y=x+1
def dompoly(G):
    V=list(G); n=len(V); idx={v:i for i,v in enumerate(V)}
    nb=[(1<<i)|sum(1<<idx[u] for u in G[v]) for i,v in enumerate(V)]
    full=(1<<n)-1; c=[0]*(n+1); dom=[0]*(1<<n)
    for S in range(1,1<<n):
        low=S&-S; v=low.bit_length()-1; dom[S]=dom[S^low]|nb[v]
        if dom[S]==full: c[bin(S).count('1')]+=1
    return sum(ci*x**i for i,ci in enumerate(c))
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 14
level={}  # n -> set of polys (as strings)
for G in graph_atlas_g()[1:]:
    if nx.is_connected(G):
        level.setdefault(G.number_of_nodes(),set()).add(str(dompoly(G)))
primes=[1009,1013,1019,1021,1031,1033]
def quick(f):
    for p in primes:
        F=pari.factormod(f,p)
        for g in F[0]:
            if int(pari.poldegree(g))>2: return False
    return True
found={}
allp={n:set(s) for n,s in level.items()}
for n in range(2,NMAX+1):
    S=allp.setdefault(n,set())
    for a in range(1,n//2+1):
        b=n-a
        for f1 in list(allp.get(a,())):
            P1=pari(f1)
            for f2 in list(allp.get(b,())):
                if a==b and f2<f1: continue
                P2=pari(f2)
                S.add(str(P1*P2))
                S.add(str((y**a-1)*(y**b-1)+P1+P2))
    cnt=0
    for f in S:
        P=pari(f)
        if quick(P):
            c=[int(pari.polcoef(P,i)) for i in range(int(pari.poldegree(P))+1)]
            ok,cl=fieldclasses(c)
            if ok and cl:
                key=tuple(sorted(cl))
                if key not in found: found[key]=(n,f); cnt+=1
    allcl=set().union(*found) if found else set()
    print(n,len(S),"new fields",cnt,"rank so far",rank(allcl),sorted(allcl),flush=True)
for k,v in sorted(found.items(),key=lambda t:-len(t[0])): print(k,v)
