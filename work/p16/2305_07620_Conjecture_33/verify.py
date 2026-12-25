"""Exact check. Usage: verify.py n:e n:e ...   f = prod Phi_n^e (default: scout's example)."""
import sys
from collections import Counter
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q): r[i+j]+=a*b
    return r
def div(p,q):  # exact division by monic q
    p=p[:];n=len(q)-1;o=[0]*(len(p)-n)
    for i in range(len(o)-1,-1,-1):
        c=o[i]=p[i+n]
        if c:
            for j,b in enumerate(q): p[i+j]-=c*b
    assert not any(p); return o
def cyc(n,_c={}):
    if n not in _c:
        p=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d==0: p=div(p,cyc(d))
        _c[n]=p
    return _c[n]
def mu(n):
    r=1;p=2
    while n>1:
        if n%p==0:
            n//=p
            if n%p==0: return 0
            r=-r
        p+=1
    return r
def multisets(e):
    c=Counter()
    for n,k in e.items():
        for a in range(2,n+1):
            if n%a==0: c[a]+=k*mu(n//a)
    c[1]=-sum(c.values())
    return ([a for a in sorted(c) for _ in range(c[a])],[a for a in sorted(c) for _ in range(-c[a])])
def check(e):
    f=[1]
    for n,k in e.items():
        for _ in range(k): f=mul(f,cyc(n))
    A,B=multisets(e); assert len(A)==len(B)
    # independent check: f * prod(1-q^b) = prod(1-q^a)
    L=f
    for b in B: L=mul(L,[1]+[0]*(b-1)+[-1])
    R=[1]
    for a in A: R=mul(R,[1]+[0]*(a-1)+[-1])
    assert L==R
    low=[sum(A[:l])-sum(B[:l]) for l in range(1,len(A)+1)]
    top=[sum(A[l:])-sum(B[l:]) for l in range(len(A))]
    return f,A,B,low,top
if __name__=="__main__":
    e={2:10,3:36,5:8,8:35,12:39,14:39}
    if len(sys.argv)>1: e={int(x.split(':')[0]):int(x.split(':')[1]) for x in sys.argv[1:]}
    f,A,B,low,top=check(e)
    print("degree",len(f)-1,"min coeff",min(f),"m",len(A))
    print("A",dict(Counter(A)),"B",dict(Counter(B)))
    print("low min",min(low),"at l =",low.index(min(low))+1,"top min",min(top))
    if len(f)<400: print("half coeffs",f[:len(f)//2+1])
