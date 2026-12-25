"""Exact checks for writeup.md (integer arithmetic only)."""
import sys
from math import comb
from itertools import product
from sweep_fn import seq
def brute(m,n,t):
    c=0
    for a in product(range(1,n+1),repeat=m):
        p=[]
        for i,x in enumerate(a):
            occ=set(p[max(0,i-t):i])
            while x in occ: x+=1
            if x>n: break
            p.append(x)
        else: c+=1
    return c
assert all(brute(m,n,t)==seq(n,t,m)[m] for n in range(1,5) for m in range(1,7) for t in range(0,7)); print("DP = brute force ok")
# Lemma 2: gf for t=1
for n in range(1,11):
    M=30;r=seq(n,1,M)
    den=[1,-n,1]+[0]*M
    lhs=[0]*(M+1)              # (1+x)^n (1-nx+x^2) - x^(n+2)  = 1/(R/(1+x)^n)
    Q=[sum(comb(n,k-j)*den[j] for j in range(3) if 0<=k-j<=n) for k in range(n+3)]; Q[n+2]-=1
    assert Q[0]==1 and (n==1 or all(q<=0 for q in Q[1:]))
    bn=[comb(n,k) for k in range(n+1)]
    for k in range(M+1):       # R*Q = (1+x)^n
        assert sum(r[k-j]*Q[j] for j in range(min(k,n+2)+1))==(bn[k] if k<=n else 0)
    if n>=2: assert all(r[m+1]>=n*r[m]-r[m-1] for m in range(1,M))
print("t=1 generating function ok")
for n in range(2,8):
    M=20 if n<7 else 14
    r1=seq(n,1,M);c=[1,n]
    while len(c)<=M:c.append(n*c[-1]-c[-2])
    assert all(r1[m]>=c[m] for m in range(M+1))
    assert all(c[m+3]>=(n-2)*(n+1)**2*c[m] for m in range(M-2))
    for t in range(2,n+2):
        r=seq(n,t,M)
        assert all(r[m+3]<=(n-2)*(n+1)**2*r[m] for m in range(M-2)) and all(r[m]<=c[m] for m in range(M+1))
print("Theorem A chain ok")
# Theorem B: circle recursion and E Y' bound, exhaustively
for N,m in [(4,5),(5,5),(6,5),(7,5),(5,6),(8,5)]:
    n=N-1
    for t in range(0,min(n,m-1)+1):
        X=[0]*(m+1);Y=[0]*(m+1)
        for a in product(range(N),repeat=m):
            p=[]
            for i in range(1,m+1):
                O=p[max(0,i-1-t):];V=set(p);D=V-set(O)
                for x in O:
                    z=x
                    while z in O: z=(z+1)%N
                    Y[i]+= z in D
                z=a[i-1]
                while z in O: z=(z+1)%N
                p.append(z);X[i]+=len(set(p))
        T=N**m
        for i in range(1,m+1):
            assert N*X[i]==(N-1)*X[i-1]+N*T+min(t,i-1)*T-Y[i]
            assert Y[i]*N<=2*t*t*max(0,i-1-t)*T
        assert N*seq(n,t,m)[m]==N*T-X[m]
print("Theorem B identities ok")
