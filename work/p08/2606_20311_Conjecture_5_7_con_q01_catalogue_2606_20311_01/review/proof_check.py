# Independent recomputation: exact integer polynomials, no Lean, no use of the author's code.
from sympy import primerange
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def divexact(a,d):              # exact division by a monic polynomial
    a=a[:];n=len(d)-1;q=[0]*(len(a)-n)
    nz=[(j,c) for j,c in enumerate(d) if c]
    for i in range(len(q)-1,-1,-1):
        c=a[i+n];q[i]=c
        if c:
            for j,y in nz: a[i+j]-=c*y
    assert not any(a); return q
def cyc_from_def(n,memo={}):    # x^n-1 = prod_{d|n} Phi_d
    if n not in memo:
        r=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d==0: r=divexact(r,cyc_from_def(d))
        memo[n]=r
    return memo[n]
def H(p,n): return 0 if n<0 else p*(n//p**2)+min(n%p**2+1,p)
def witness(p,q):
    m=p//2;P=p*p
    if 2*q<p: return 'B',p,-1
    if q+m<P: return 'A',q+m,-1
    assert 2*q+P<=p*q
    a,t=divmod(q,P); assert t
    if t<p: return 'C1',q+P*a+p-1,-t
    return ('C2',q+P*(a+1)+p-1,-p) if t+p-1<P else ('C3',q+P*(a+1)+p-1,t-P)
from collections import Counter
cnt=Counter();pairs=0
def one(p,q):
    global pairs
    f=cyc_from_def(q)
    A=mul(mul(f,f),cyc_from_def(p*p*q))
    assert len(A)==2*(q-1)+p*(p-1)*(q-1)+1 and A==A[::-1]
    for k in range(min(p*q,len(A))): assert A[k]==H(p,k)-2*H(p,k-q)+H(p,k-2*q)
    if p==2:
        for k in range(len(A)+20):
            v=H(2,k)-2*H(2,k-q)+2*H(2,k-2*q)-2*H(2,k-3*q)+H(2,k-4*q)
            assert v==(A[k] if k<len(A) else 0)
        if q%4==3: assert A[2*q-2]==-1
    else:
        c,k,v=witness(p,q); assert k<p*q and A[k]==v<0; cnt[c]+=1
    assert (min(A)>=0)==(p==2 and q%4==1); pairs+=1
for p in primerange(2,14):
    for q in primerange(2,120 if p<8 else 60):
        if p!=q: one(p,q)
for p in (17,19,23):
    for q in primerange(2,24):
        if p!=q: one(p,q)
print("full polynomial check: pairs",pairs,dict(cnt))
# witness formula alone (coefficient formula of step 3), much larger range
cnt=Counter();ps=list(primerange(3,200));qs=list(primerange(2,60000))
for p in ps:
    for q in qs:
        if p==q: continue
        c,k,v=witness(p,q)
        assert 0<=k<p*q and H(p,k)-2*H(p,k-q)+H(p,k-2*q)==v<0; cnt[c]+=1
print("witness formula check",sum(cnt.values()),dict(cnt))
# hand argument for p=2, q=4j+1: coefficient at q+r (0<=r<=q-2) is 2j+H(r+1)-2H(r) >= 0
for q in range(5,2000,4):
    j=q//4
    for r in range(q-1):
        assert H(2,q+r)==2*j+H(2,r+1) and H(2,r)<=2*j and H(2,r+1)>=H(2,r)
print("p=2 hand argument ok")
