"""Check E T_MRCA(2,0) = (1+K)^2, K = sum c_i/l_i, exactly for finite discrete mu, by
solving the full first-step linear system (no use of the symmetry of f)."""
from fractions import Fraction as F
import random
def solve(A,b):
    n=len(b); M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0); M[i],M[p]=M[p],M[i]
        d=M[i][i]; M[i]=[x/d for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:
                m=M[r][i]; M[r]=[x-m*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
def ET(l,c):
    # flags of the two blocks; 0 = active, i>0 = dormant in bank i
    k=len(l); S=[(a,b) for a in range(k+1) for b in range(k+1)]; ix={s:i for i,s in enumerate(S)}
    A=[];B=[]
    for s in S:
        row=[F(0)]*len(S); r=F(0)
        for w in (0,1):
            if s[w]==0:
                for i in range(k):
                    t=list(s); t[w]=i+1; row[ix[tuple(t)]]-=c[i]; r+=c[i]
            else:
                t=list(s); t[w]=0; row[ix[tuple(t)]]-=l[s[w]-1]; r+=l[s[w]-1]
        if s==(0,0): r+=1
        row[ix[s]]+=r; A.append(row); B.append(F(1))
    return solve(A,B)[ix[(0,0)]]
random.seed(1)
for _ in range(40):
    k=random.randint(1,4); l=random.sample([F(a,b) for a in range(1,9) for b in range(1,9)],k) 
    c=[F(random.randint(1,9),random.randint(1,9)) for _ in range(k)]
    assert ET(l,c)==(1+sum(x/y for x,y in zip(c,l)))**2
print("40 random discrete measures: E T(2,0) = (1+K)^2 exactly")
