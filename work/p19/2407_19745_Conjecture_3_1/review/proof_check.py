"""Independent recheck of the proof: F_{n-3} = 3-cycles, twisted maps, orders, and the (6,2) example."""
from itertools import permutations, product, combinations
from math import factorial
import random
random.seed(1)
def mul(p,q): return tuple(p[i] for i in q)          # (p q)(i) = p(q(i))
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def ctype(p):
    seen=set(); t=[]
    for i in range(len(p)):
        c=0
        while i not in seen: seen.add(i); i=p[i]; c+=1
        if c: t.append(c)
    return tuple(sorted(t,reverse=True))
def even(p): return (len(p)-len(ctype(p)))%2==0
def setup(n,k):
    G=list(permutations(range(n))); F=[s for s in G if sum(s[i]==i for i in range(n))==k]
    return G,F,{g:frozenset(mul(s,g) for s in F) for g in G}
def isaut(f,adj): return len(set(f.values()))==len(adj) and all(frozenset(f[y] for y in adj[x])==adj[f[x]] for x in adj)

for n in (4,5,6):
    G,F,adj=setup(n,n-3); A=[g for g in G if even(g)]
    assert {ctype(s) for s in F}=={(3,)+(1,)*(n-3)} and all(map(even,F)) and all(inv(s) in F for s in F)
    assert [u for u in G if all(mul(u,s)==mul(s,u) for s in F)]==[tuple(range(n))]   # centraliser of A_n
    for _ in range(30 if n<6 else 5):
        a,b,c,d=(random.choice(A) for _ in range(4))
        assert isaut({x:mul(mul(a,x),b) if even(x) else mul(mul(c,x),d) for x in G},adj)
    print(n,"3-cycles, centraliser, random twisted maps ok; (n!/2)^4 =",len(A)**4,"> 2(n!)^2 =",2*len(G)**2)

# n=4 exhaustively, all in plain python
G,F,adj=setup(4,1); A=[g for g in G if even(g)]; O=[g for g in G if not even(g)]
he={tuple(mul(mul(a,x),b) for x in A) for a in A for b in A}
ho={tuple(mul(mul(a,x),b) for x in O) for a in A for b in A}
K={tuple(mul(mul(a,x),b) for x in G) for a in G for b in G}|{tuple(mul(mul(a,inv(x)),b) for x in G) for a in G for b in G}
for im in he: assert all((im[j] in adj[im[i]])==(A[j] in adj[A[i]]) for i in range(12) for j in range(12))
for im in ho: assert all((im[j] in adj[im[i]])==(O[j] in adj[O[i]]) for i in range(12) for j in range(12))
print("n=4: distinct twisted maps",len(he)*len(ho),"|K| =",len(K))
nonadj={x:frozenset(y for y in G if even(y)==even(x) and y not in adj[x]) for x in G}
assert all(len(s)==4 and all(nonadj[y]==s for y in s) for s in nonadj.values())
print("n=4 graph is 2 K_{4,4,4}; order",2*(24**3*6)**2)

# (6,2): outer automorphism from the 6 one-factorisations of K_6
G,F,adj=setup(6,2)
edges=[frozenset(e) for e in combinations(range(6),2)]
pm=[frozenset(m) for m in combinations(edges,3) if len(frozenset().union(*m))==6]
of=[frozenset(t) for t in combinations(pm,5) if len(frozenset().union(*t))==15]
assert len(pm)==15 and len(of)==6
ix={t:i for i,t in enumerate(of)}
th={g:tuple(ix[frozenset(frozenset(frozenset(g[i] for i in e) for e in m) for m in t)] for t in of) for g in G}
assert all(th[mul(g,h)]==mul(th[g],th[h]) for g in F for h in G)
assert isaut(th,adj)
print("(6,2): F types",{ctype(s) for s in F},"theta(transpositions) has type",{ctype(th[g]) for g in G if ctype(g)==(2,1,1,1,1)})
seen={G[0]};st=[G[0]]
while st:
    for y in adj[st.pop()]:
        if y not in seen: seen.add(y); st.append(y)
print("(6,2) connected:",len(seen)==720)

try:
    import pynauty
except ImportError: pynauty=None
if pynauty:
    for n in (3,4,5,6):
        for k in range(n-1):
            G,F,adj=setup(n,k); ix={g:i for i,g in enumerate(G)}
            g=pynauty.Graph(len(G),adjacency_dict={ix[x]:[ix[y] for y in adj[x]] for x in G})
            r=pynauty.autgrp(g); o=round(r[1]*10**r[2]); c=2*factorial(n)**2
            print("nauty",n,k,o,"claimed",c,"" if o==c else "DIFFERS")
else: print("pynauty missing")
