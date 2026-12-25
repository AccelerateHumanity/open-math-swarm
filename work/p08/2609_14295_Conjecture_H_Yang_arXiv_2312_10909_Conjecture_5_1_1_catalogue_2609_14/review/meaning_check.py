"""MEANING review: independent evaluation, definitions coded directly from the papers.
p by the parts DP, pbar by brute definition for small n and by product for large n.
Evaluates forward (Yang), backward (2609.14295) and centred index readings."""
from math import comb
M=3960
p=[1]+[0]*M
for e in range(1,M+1):
    for i in range(e,M+1): p[i]+=p[i-e]
q=[1]+[0]*M
for e in range(1,M+1):
    for i in range(M,e-1,-1): q[i]+=q[i-e]
pb=[sum(p[i]*q[n-i] for i in range(n+1)) for n in range(M+1)]
def parts(n,mx):
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
for n in range(16):
    P=list(parts(n,n)); assert len(P)==p[n] and sum(2**len(set(x)) for x in P)==pb[n]
def fwd(a): return [a[i+1]-a[i] for i in range(len(a)-1)]
def bwd(a): return [a[0]]+[a[i]-a[i-1] for i in range(1,len(a))]
def L2(a,m,n): return sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))
for nm,s,k,m,t in [('p',p,3,4,1767),('p',p,4,5,2346),('pb',pb,1,9,2146),('pb',pb,2,8,1859),('pb',pb,2,11,3785),('pb',pb,3,6,1126)]:
    f=b=s
    for _ in range(k): f=fwd(f); b=bwd(b)
    top=3930
    F=[n for n in range(t,top) if L2(f,m,n)<0]; B=[n for n in range(t,top) if L2(b,m,n)<0]
    C=[n for n in range(t,top) if L2(f,m,n-m)<0]
    print(nm,k,m,t,'forward',len(F),F[-3:],'backward',len(B),B[-3:],'centred',len(C),C[-3:])
