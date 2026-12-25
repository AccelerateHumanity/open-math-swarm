"""Independent transcription of the Lean definitions (Fin-indexed), small cases.
Ancestor = transitive closure of parent; Contains = exists v with consecutive ancestors and iff on orders."""
from itertools import product, permutations
from math import factorial
def closure(p):
    n=len(p); A={(p[w],w) for w in range(n) if p[w] is not None}
    while True:
        B=A|{(a,d) for a,b in A for c,d in A if b==c}
        if B==A: return A
        A=B
def contains(n,A,pi):
    k=len(pi)
    return any(all((v[i],v[i+1]) in A for i in range(k-1)) and
               all((v[i]<v[j])==(pi[i]<pi[j]) for i in range(k) for j in range(k))
               for v in product(range(n),repeat=k))
def red(pi):
    t=pi[1:]; return tuple(sorted(t).index(x) for x in t)
def forests(n):
    for p in product([None]+list(range(n)),repeat=n):
        A=closure(p)
        if all((v,v) not in A for v in range(n)): yield A
P132,P312,P12,P21,P1=(0,2,1),(2,0,1),(0,1),(1,0),(0,)
assert red(P132)==P21 and red(P312)==P12 and red(P12)==P1==red(P21)
sets={"S={132,312}":[P132,P312],"S1={21,312}":[P21,P312],"S2={132,12}":[P132,P12],
      "{12,312}":[P12,P312],"{12}":[P12],"{1,312}":[P1,P312],"{12,21}":[P12,P21],"{1,21}":[P1,P21]}
for n in range(0,6):
    F=list(forests(n)); assert len(F)==(n+1)**(n-1) if n else len(F)==1
    print(n,"all",len(F),{s:sum(not any(contains(n,A,q) for q in S) for A in F) for s,S in sets.items()},"n!",factorial(n))
