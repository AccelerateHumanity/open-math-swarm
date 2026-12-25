"""Literal check of the definitions of arXiv:2505.24657 on small finite spaces (every subset is open).
Example A, and the autonomous case (which should always satisfy the implication)."""
from itertools import product, combinations
def subsets(n): return [frozenset(c) for k in range(1,n+1) for c in combinations(range(n),k)]
def images(maps,U,T):
    out=[]; S=set(U)
    for t in range(T):
        S={maps(t+1)[x] for x in S}; out.append(frozenset(S))
    return out                       # out[n-1] = f_1^n(U)
def strong(maps,n,T): return all(set().union(*images(maps,U,T))==set(range(n)) for U in subsets(n))
sw,idn=(1,0),(0,1)
A=lambda k: sw if k<=2 else idn
print("A strongly transitive:",strong(A,2,2),"; N({0},{1}) up to 50:",[i+1 for i,S in enumerate(images(A,{0},50)) if 1 in S])
B=lambda k: A(k+1)
print("Theorem 19 with k=2, example A: f_{2,oo} strongly transitive up to 50:",strong(B,2,50))
bad=tot=0
for n in range(1,6):
    for f in product(range(n),repeat=n):
        F=lambda k: f
        if strong(F,n,2*n):
            tot+=1
            for u in range(n):
                im=images(F,{u},8*n)
                for v in range(n):
                    h=[i for i,S in enumerate(im,1) if v in S]
                    if not all(any(i<=x<=i+n for x in h) for i in range(1,6*n)): bad+=1
print("autonomous, |X|<=5: strongly transitive maps",tot,"failures of syndetical transitivity",bad)
