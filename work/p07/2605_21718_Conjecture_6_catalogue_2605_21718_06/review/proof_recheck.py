# Independent exact recheck of every step of the proof (PROOF review).
# Polynomials are coefficient lists of Python ints. No code shared with check.py.
import sys
from math import comb
from functools import reduce
DEF, REC, KER, FULL = 48, 140, 400, 80
def mul(a,b):                                   # Kronecker substitution, nonneg coefficients
    w=(sum(a)*sum(b)).bit_length()+1; w=(w+7)//8
    f=lambda p:int.from_bytes(b''.join(c.to_bytes(w,'little') for c in p),'little')
    n=len(a)+len(b)-1; z=(f(a)*f(b)).to_bytes(w*n,'little')
    return [int.from_bytes(z[w*i:w*i+w],'little') for i in range(n)]
def add(a,b):
    if len(a)<len(b): a,b=b,a
    return [x+(b[i] if i<len(b) else 0) for i,x in enumerate(a)]
def binp(e,k=1):                                # (1+x^k)^e
    r=[0]*(e*k+1)
    for j in range(e+1): r[j*k]=comb(e,j)
    return r
def sq(a):
    r=[0]*(2*len(a)-1); r[::2]=a; return r
def at(a,i): return a[i] if 0<=i<len(a) else 0
def parts(n,k):                                 # multiplicity vectors for 1,2,..,2^k
    if k==0: yield (n,); return
    for c in range(n>>k,-1,-1):
        for r in parts(n-(c<<k),k-1): yield r+(c,)
def defn(n):                                    # literal definition (sum of h_lambda)
    K=n.bit_length()-1; tot=[0]; cnt=0
    for la in parts(n,K):
        assert sum(c<<j for j,c in enumerate(la))==n
        tot=add(tot,reduce(mul,[binp((n>>j)-la[j],1<<j) for j in range(K+1)],[1])); cnt+=1
    return tot,cnt
def Lf(l): return 2*(l&-l)
N=[[1]]; c=[0]
for m in range(1,REC+1):
    A=[1 if i%2==0 else 0 for i in range(2*Lf(m)-1)]      # J_L(x^2)
    N.append(add(mul(A,N[m-1]),mul(binp(2*m),sq(N[m//2])))); c.append(m+2*c[m//2])
    f=N[m]; assert len(f)==2*c[m]+1 and f==f[::-1]
for n in range(1,DEF+1):
    t,cnt=defn(n); assert t==N[n//2],n
print("definition == recursion for 1<=n<=",DEF,"; partitions at the end:",cnt); print("num_B(4)=",N[2])
badS=[]
for m in range(REC+1):
    f=N[m]
    assert all(f[k]<=f[k+1] for k in range(c[m])),m
    if not all(f[k]<=2**(m//2)*(f[k+1]-f[k]) for k in range(c[m])): badS.append(m)
    lc=all(f[k]**2>=f[k-1]*f[k+1] for k in range(1,len(f)-1))
    if not lc: print(" not log-concave: m=",m)
print("unimodal for m<=",REC,"; slope bound fails exactly at m=",badS); assert max(badS)<22
# termwise facts
for m in range(1,FULL+1):
    F=sq(N[m//2]); tot=[0]; a1=m//3+1; nb=[]
    P=[1]; taus={}
    for a in range(m,-1,-1):
        core=mul(sq(N[a//2]),P); t=mul(binp(2*a),core); taus[a]=t
        assert len(t)==2*c[m]+1 and t==t[::-1]
        d=mul(binp(m-a,2),F); assert all(x<=at(d,i) for i,x in enumerate(core))      # (3)
        uni=all(t[k]<=t[k+1] for k in range(c[m]))
        if 3*a>=m+1: assert uni,(a,m)
        if a: P=mul(P,[1 if i%2==0 else 0 for i in range(2*Lf(a)-1)])
        tot=add(tot,t)
    assert tot==N[m]
    Bad=reduce(add,[taus[a] for a in range(a1)],[0])
    G=mul(binp(2*a1),binp(m+1-a1,2)); GF=mul(G,F); BF=mul(binp(2*m+2),F)
    assert all(2*x<=at(GF,i+1) for i,x in enumerate(Bad))
    assert all(2*x<=at(BF,i+1) for i,x in enumerate(N[m]))
    if m>=52:
        R=2**(m//2); U=taus[m]
        for k in range(1,c[m]+1):
            assert R*at(GF,k)+at(BF,k)<=2*R*(U[k]-U[k-1]),(m,k)                      # (6)
print("term facts (2),(3),(4), good terms: m<=",FULL,"; inequality (6): 52..",FULL)
# kernel facts, all relevant p; n>m//2 gives the same coefficients for p<=m
f1=[];f3=[]
for m in range(1,KER+1):
    a1=m//3+1; G=mul(binp(2*a1),binp(m+1-a1,2)); R=2**(m//2); r=binp(2*m); W=binp(2*m+2)
    b=[r[p]-at(r,p-1) for p in range(m+1)]
    # E_n nested in n, so the largest n is the worst case
    ok1=True; g=[0,0]; w=[0,0]
    for p in range(m+1):
        g[p%2]+=at(G,p); w[p%2]+=W[p]
        if m>=14: assert g[p%2]<=b[p],(m,p)
        if R*g[p%2]+w[p%2]>2*R*b[p]: ok1=False
    if not ok1: f1.append(m)
    H=R*sum(G)+4**(m+1); assert sum(G)==2**(m+1+a1)
    if any((1+2**(m//2//2))*H>2*R*b[p] for p in (m-1,m)): f3.append(m)
print("K1 fails only at m=",f1); print("K3 fails only at m=",f3); assert max(f1+f3)<52
for m in range(1,41):
    r=binp(2*m); b=[at(r,p)-at(r,p-1) for p in range(2*m+2)]
    for n in range(1,60):
        for p in range(m+n):
            u=sum(at(b,p-2*i) for i in range(n)); q=2*m-1
            assert u==(comb(q,p) if p>=0 else 0)-(comb(q,p-2*n) if p>=2*n else 0)>=0
            if p<=m: assert u>=b[p]
print("u_s facts: m<=40, n<60")
for t in range(13,400): assert 5*(4*t+1)*(4*t+2)<=2*2**t
for m in range(17,2000): assert m*(m+1)<=2**(m-m//3-2)
for m in range(52,2000): assert (m+1)*(2*m+1)<=2**(m//2)
print("ALL OK")
