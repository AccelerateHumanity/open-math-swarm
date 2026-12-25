"""Compare Definition 3.4 of arXiv:2405.14635v4 (runs a_i, sigma) with the Lean definition (Swarm.krew),
test Example 3.6, the conjectured formula, the literal bound in Prop. 3.10(2), the hypothesis n>=d+m-1,
and the alternative reading with dft (shift m-n) in place of pdft."""
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction as F
from math import factorial as f
def parts(m,M=None):
    M=M or m
    if m==0: yield (); return
    for a in range(min(m,M),0,-1):
        for r in parts(m-a,a): yield (a,)+r
def paper(m,n,lam,shift=0):          # Definition 3.4: set of tuples a_1^{lam_s(1)} ... a_k^{lam_s(k)}
    S=set()
    for s in set(permutations(lam)):
        for a in combinations(range(1,n+2),len(lam)):
            S.add(tuple(v for v,l in zip(a,s) for _ in range(l)))
    return Counter(max(max(x[i]-(i+1) for i in range(m))+shift,0) for x in S)
def lean(m,n):                       # all functions Fin m -> Fin (n+1), 0-based, truncated subtraction
    C=Counter()
    for x in product(range(n+1),repeat=m):
        if any(x[i]>x[i+1] for i in range(m-1)): continue
        rs=tuple(sorted((c for c in (sum(y==i for y in x) for i in range(n+1)) if c),reverse=True))
        C[rs,max([0]+[max((x[j]+1)-(j+1),0) for j in range(m)])]+=1
    return C
def rhs(m,d,lam):                    # Lean right side: multinomial over range(m+1)
    e=[m+d+1-len(lam)]+[lam.count(i) for i in range(1,m+1)]
    M=f(sum(e))
    for a in e: M//=f(a)
    return F(m+d*len(lam),m+d)*F(1,m+d+1)*M
print("Example 3.6:",dict(paper(3,3,(2,1))))
same=conj=0; p310=[]; sharp=Counter(); alt=[]
for m in range(1,6):
    for n in range(1,8 if m<5 else 7):
        L=lean(m,n)
        for lam in parts(m):
            P=paper(m,n,lam); A=paper(m,n,lam,m-n)
            for d in range(0,n+m+3):
                assert P[d]==L[lam,d]; same+=1
                if n>=d+m-1:
                    assert P[d]==rhs(m,d,lam); conj+=1
                    if A[d]!=rhs(m,d,lam): alt.append((m,n,d,lam,A[d],str(rhs(m,d,lam))))
                elif n==d+m-2: sharp[P[d]==rhs(m,d,lam)]+=1
                if n>=len(lam)-1 and d>m-len(lam)+1 and P[d]: p310.append((m,n,d,lam,P[d]))
print("definition agreements",same,"; formula agreements (n>=d+m-1)",conj)
print("n=d+m-2: formula holds/fails",dict(sharp))
print("literal Prop 3.10(2) violated",len(p310),p310[:3],"; all with n>m:",all(t[1]>t[0] for t in p310))
print("dft reading contradicts formula",len(alt),alt[:3])
