"""Order of Aut(Cay(S_n,F_k)) by nauty for 3<=n<=6 (all k<=n-2), against 2(n!)^2.
Also checks the explicit extra automorphism (an outer automorphism of S_6) for (n,k)=(6,2)."""
import itertools, math, sys
from pynauty import Graph, autgrp
def mul(p,q): return tuple(p[i] for i in q)          # p after q
def setup(n):
    P=list(itertools.permutations(range(n))); return P,{p:i for i,p in enumerate(P)}
def F(P,n,k): return [p for p in P if sum(p[i]==i for i in range(n))==k]
def order(n,k):
    P,ix=setup(n); S=F(P,n,k)
    g=Graph(len(P),adjacency_dict={ix[p]:[ix[mul(s,p)] for s in S] for p in P})
    r=autgrp(g); return round(r[1]*10**r[2]) if r[2]<6 else r[1]*10**r[2], len(S)
for n in range(3,int(sys.argv[1]) if len(sys.argv)>1 else 7):
    for k in range(n-1):
        o,s=order(n,k); c=2*math.factorial(n)**2
        print(n,k,"valency",s,"order",o,"claimed",c,"OK" if o==c else f"DIFFERENT ratio {o/c}",flush=True)
# outer automorphism: S_6 acting on the six 1-factorisations (totals) of K_6
n=6; P,ix=setup(6)
E=[frozenset(e) for e in itertools.combinations(range(6),2)]
syn=[frozenset(t) for t in itertools.combinations(E,3) if len(frozenset().union(*t))==6]
tot=[frozenset(t) for t in itertools.combinations(syn,5) if len(frozenset().union(*t))==15]
assert (len(syn),len(tot))==(15,6)
act=lambda p,t: frozenset(frozenset(frozenset(p[i] for i in e) for e in s) for s in t)
th={p:tuple(tot.index(act(p,t)) for t in tot) for p in P}
assert len(set(th.values()))==720
assert all(th[mul(p,q)]==mul(th[p],th[q]) for p in P for q in P)
S=set(F(P,6,2)); assert {th[s] for s in S}==S
t=(1,0,2,3,4,5); print("theta: automorphism of S_6, preserves F_2; image of a transposition:",th[t],
  "fixed points",sum(th[t][i]==i for i in range(6)))
