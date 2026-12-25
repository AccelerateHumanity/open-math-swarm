# numerical check of every inequality used in writeup.md (exact integers)
import sys
from math import comb
from itertools import accumulate
M=int(sys.argv[1])
def mul(a,s):
    r=a+[0]*s
    for i,c in enumerate(a): r[i+s]+=c
    return r
def conv(a,b):
    # Kronecker substitution
    B=(max(a)*max(b)*min(len(a),len(b))).bit_length()//8+1
    f=lambda a:int.from_bytes(b''.join(c.to_bytes(B,'little') for c in a),'little')
    n=len(a)+len(b)-1; z=(f(a)*f(b)).to_bytes(B*n+B,'little')
    return [int.from_bytes(z[B*i:B*i+B],'little') for i in range(n)]
def sq(a):
    r=[0]*(2*len(a)-1); r[::2]=a; return r
# brute force definition for small n
def bpart(n,mx):
    if n==0: yield []; return
    while mx>n: mx//=2
    p=mx
    while p>=1:
        for r in bpart(n-p,p): yield [p]+r
        p//=2
def brute(n):
    tot=None
    for la in bpart(n,1<<n.bit_length()):
        h=[1];i=1
        while i<=n:
            for _ in range(n//i-la.count(i)): h=mul(h,i)
            i*=2
        tot=h if tot is None else [u+v for u,v in zip(tot,h)]
    return tot
N=[[1]]
for m in range(1,M+1):
    A=N[m-1];j=0
    while m%(1<<j)==0: A=mul(A,2<<j); j+=1
    U=conv([comb(2*m,i) for i in range(2*m+1)],sq(N[m//2]))
    assert len(A)==len(U)
    f=[u+v for u,v in zip(A,U)]; N.append(f)
    c=len(f)//2
    assert f==f[::-1] and all(f[k]>=f[k-1] for k in range(1,c+1))
    if m<=12: assert brute(2*m)==f==brute(2*m+1)
    R=2**(m//2)
    if not all(f[k-1]<=R*(f[k]-f[k-1]) for k in range(1,c+1)):
        k=c; print("slope R=2^(m//2) fails m=",m)
    # inequalities
    a1=m//3+1
    G=conv([comb(2*a1,i) for i in range(2*a1+1)],sq([comb(m-a1+1,i) for i in range(m-a1+2)])) if m>=a1 else None
    b=[comb(2*m,p)-(comb(2*m,p-1) if p else 0) for p in range(m+1)]
    if G:
        h=[sum(G[p::-2]) for p in range(m+1)]
        if not all(h[p]<=b[p] for p in range(m+1)): print("G fails",m)
        if not all(b[p]>=2**(m+a1) for p in range(max(0,m-2),m+1)): print("tot fails",m)
        RF=2**(m//2//2)
        if not (2**(m+a1)*R+4**m)*(1+RF)<=2*R*min(b[m],b[m-1])  : print("I2 fails",m)
        S=list(accumulate(comb(2*m+1,u) for u in range(m+1)))
        if not all(S[p]<=R*b[p] for p in range(m+1)): print("I1b fails",m)
print("done",M)
