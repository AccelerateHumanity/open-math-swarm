"""Exact check for finite discrete mu: solve the full first-step system of the two-block process
(no use of (2.15)) with an extra null atom at the test labels, and verify
 (a) E T(1,delta_l) strictly decreasing in l, (b) E T(1,delta_l) >= E T(2,0) + 1/l."""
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
def times(l,c):
    # unordered pairs of flags; 0 = active, i>0 = dormant with label l[i-1]
    k=len(l); S=[(a,b) for a in range(k+1) for b in range(a,k+1)]; ix={s:i for i,s in enumerate(S)}
    A=[];B=[]
    for s in S:
        row=[F(0)]*len(S); r=F(0)
        for w in (0,1):
            for i,q in ([(i+1,c[i]) for i in range(k)] if s[w]==0 else [(0,l[s[w]-1])]):
                t=list(s); t[w]=i; row[ix[tuple(sorted(t))]]-=q; r+=q
        if s==(0,0): r+=1
        row[ix[s]]+=r; A.append(row); B.append(F(1))
    x=solve(A,B)
    return x[ix[(0,0)]],[x[ix[(0,i+1)]] for i in range(k)]
random.seed(2)
N=300
for _ in range(N):
    k=random.randint(2,6); e=lambda: F(random.randint(1,9),random.randint(1,9))*F(10)**random.randint(-3,3)
    l=sorted({e() for _ in range(k)}); c=[random.choice([F(0),e()]) for _ in l]
    A,u=times(l,c)
    assert all(x>y for x,y in zip(u,u[1:])), (l,c)
    assert all(x>=A+1/y for x,y in zip(u,l)), (l,c)
print(N,"random discrete measures: strictly decreasing, and u >= A + 1/l, exactly")
