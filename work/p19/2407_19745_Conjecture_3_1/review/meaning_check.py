"""Independent check of Swarm.Statement against Conjecture 3.1 (arXiv:2407.19745).
Exact, no nauty: (1) the graph of the Lean definition is A(n,n,n-k); (2) the graph is simple and the other product
convention gives an isomorphic graph through inversion; (3) K={x->axb, x->ax^-1b} has order 2(n!)^2 (n=3,4) and acts
on the graph; (4) exact |Aut| for (3,0),(3,1),(4,1) from the complete multipartite structure of the components;
(5) four-parameter automorphisms for (4,1); (6) nauty orders for n=3,4,5."""
from itertools import permutations, product
from math import factorial as f
from collections import Counter
mul=lambda p,q: tuple(p[i] for i in q)
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def sign(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def graph(n,k):
    P=list(permutations(range(n))); S={p for p in P if sum(p[i]==i for i in range(n))==k}
    return P,S,{x:{mul(s,x) for s in S} for x in P}
for n in (3,4,5):
    for k in range(n-1):
        P,S,A=graph(n,k)
        assert {inv(s) for s in S}==S and tuple(range(n)) not in S
        for x in P:
            assert A[x]=={y for y in P if sum(a!=b for a,b in zip(x,y))==n-k}      # A(n,n,n-k)
            assert {inv(y) for y in A[x]}=={mul(inv(x),s) for s in S}              # other convention
print("Lean graph = A(n,n,n-k), loop-free, convention-independent: n=3,4,5")
for n in (3,4):
    P=list(permutations(range(n)))
    K={tuple(mul(mul(a,x if e else inv(x)),b) for x in P) for a in P for b in P for e in (0,1)}
    assert len(K)==2*f(n)**2
    for k in range(n-1):
        _,S,A=graph(n,k)
        assert all({m[y] for y in A[x]}==A[m[x]] for g in K for m in [dict(zip(P,g))] for x in P)
    print("n",n,"|K|",len(K))
def multipartite(n,k):
    P,S,A=graph(n,k); left=set(P); comps=[]
    while left:
        c={left.pop()}; st=list(c)
        while st:
            for y in A[st.pop()]:
                if y not in c: c.add(y); st.append(y)
        left-=c
        parts={frozenset(c-A[x]) for x in c}
        if sum(map(len,parts))!=len(c): return None
        comps.append(tuple(sorted(map(len,parts))))
    o=1
    for t,m in Counter(comps).items():
        a=1
        for s,r in Counter(t).items(): a*=f(s)**r*f(r)
        o*=a**m*f(m)
    return comps,o
for n,k in ((3,0),(3,1),(4,1)): print((n,k),multipartite(n,k),"claimed",2*f(n)**2)
P,S,A=graph(4,1); Alt=[p for p in P if sign(p)==1]; maps=set()
for a,b,c,d in product(Alt,repeat=4):
    maps.add(tuple(mul(mul(a,x),b) if sign(x)==1 else mul(mul(c,x),d) for x in P))
print("(4,1): distinct four-parameter maps",len(maps),"> 1152")
import random
for g in random.Random(1).sample(sorted(maps),300):
    m=dict(zip(P,g)); assert all({m[y] for y in A[x]}==A[m[x]] for x in P)
from pynauty import Graph,autgrp
for n in (3,4,5):
    for k in range(n-1):
        P,S,A=graph(n,k); ix={p:i for i,p in enumerate(P)}
        r=autgrp(Graph(len(P),adjacency_dict={ix[x]:[ix[y] for y in A[x]] for x in P}))
        print("nauty",n,k,r[1]*10**r[2],"claimed",2*f(n)**2)
