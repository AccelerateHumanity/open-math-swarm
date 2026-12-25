# Independent check, written from the paper's definitions (3.2, 3.6, Conj. 5.5), exhaustive in a box.
# Universal freeness is tested over all arrangements (list form), not the set form.
import itertools, math, sys
from functools import lru_cache
@lru_cache(None)
def mem(x, gens):            # x in <gens>
    r=1; m=(1<<(x+1))-1
    for g in gens:
        s=g
        while s<=x: r|=(r<<s)&m; s*=2
    return bool(r>>x&1)
def lcm(*a): return math.lcm(*a)
def mingen(A):
    return min(A)>0 and math.gcd(*A)==1 and all(not mem(a,tuple(b for b in A if b!=a)) for a in A)
@lru_cache(None)
def step(a,T): return mem(lcm(a,math.gcd(*T)),T)
def uf(A):
    return all(step(p[i],tuple(sorted(p[i+1:]))) for p in itertools.permutations(A) for i in range(len(p)-1))
def rhs(A, normalize=True, minimal=True):
    n=len(A); L=lcm(*A)
    for m in range(1,2**n-1):
        B=tuple(A[i] for i in range(n) if m>>i&1); C=tuple(A[i] for i in range(n) if not m>>i&1)
        g,h=math.gcd(*B),math.gcd(*C)
        if lcm(g,h)!=L: continue
        if normalize: B=tuple(b//g for b in B); C=tuple(c//h for c in C)
        if uf(B) and uf(C) and (not minimal or mingen(B) and mingen(C)): return True
    return False
for n,N in ((2,120),(3,110),(4,60)):
    tot=u=bad=lit=0
    for A in itertools.combinations(range(1,N+1),n):
        if math.gcd(*A)!=1 or not mingen(A): continue
        tot+=1; x=uf(A); u+=x; bad+= x!=rhs(A); lit+=rhs(A,normalize=False)
    print(f"n={n} max={N}: semigroups {tot}, universally free {u}, mismatches {bad}, literal unnormalised RHS true {lit}",flush=True)
print("n=1, A={1}: uf",uf((1,)),"rhs",rhs((1,)))
A=(390,546,770,1155); print("Ex 5.6",uf(A),rhs(A))
A=(1,2,4); print("non-minimal (1,2,4): uf",uf(A),"rhs with minimal blocks",rhs(A),"rhs without",rhs(A,minimal=False))
