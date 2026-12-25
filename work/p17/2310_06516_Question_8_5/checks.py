"""Independent numerical checks of the formulas in writeup.md (standard library only)."""
from fractions import Fraction as F
from math import gcd, prod
def Sp(n,q): return q**(n*n)*prod(q**(2*i)-1 for i in range(1,n+1))
def GL(n,q): return prod(q**n-q**i for i in range(n))
def GU(n,q): return q**(n*(n-1)//2)*prod(q**i-(-1)**i for i in range(1,n+1))
def Oe(k,q,e): return 2*q**(k*(k-1))*(q**k-e)*prod(q**(2*i)-1 for i in range(1,k))
def inv_psp(n,q):
    s=sum(F(Sp(n,q),Sp(k,q)*Sp(n-k,q)) for k in range(1,n))/2       # x^2=1, mod +-1
    return s+F(Sp(n,q),2*(GL(n,q) if q%4==1 else GU(n,q)))          # x^2=-1, mod +-1
def inv_om(n,q):
    return sum(F(Sp(n,q),Oe(k,q,1 if q%4==1 else (-1)**k)*Sp(n-k,q)) for k in range(1,n+1))
for (n,q),a,b in [((3,3),196911,354159),((3,5),153969375,138345375),((4,3),1284001551,2414735631)]:
    assert inv_psp(n,q)==a and inv_om(n,q)==b          # agree with the GAP tables
for q in [5,9,13,17,25,29,37,41,49,53]:
    for n in range(3,12): assert inv_psp(n,q)>inv_om(n,q)
print("involution formulas agree with the tables; PSp has more for q=1 mod 4, 3<=n<=11")
# spinor lemma: brute force. F_{p^(2d)} as polynomials mod an irreducible f
def test(p,d):
    m=2*d
    import itertools
    def mul(a,b,f):
        r=[0]*(2*m-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
        for i in range(2*m-2,m-1,-1):
            c=r[i]
            if c:
                for j in range(m): r[i-m+j]=(r[i-m+j]-c*f[j])%p
        return tuple(r[:m])
    def pw(a,e,f):
        r=(1,)+(0,)*(m-1)
        while e:
            if e&1: r=mul(r,a,f)
            a=mul(a,a,f); e>>=1
        return r
    one=(1,)+(0,)*(m-1); x=(0,1)+(0,)*(m-2)
    pr=[r for r in range(2,p**m) if (p**m-1)%r==0 and all(r%s for s in range(2,int(r**.5)+1))]
    for f in itertools.product(range(p),repeat=m):   # f primitive: x has order p^m-1
        if f[0] and pw(x,p**m-1,f)==one and all(pw(x,(p**m-1)//r,f)!=one for r in pr): break
    N=p**d+1; g=pw(x,p**d-1,f); lam=one
    for k in range(N):
        y=tuple((lam[i]+(i==0))%p for i in range(m))   # 1+lambda
        if any(y):
            nm=pw(y,(p**m-1)//(p-1),f); assert not any(nm[1:])   # norm to F_p = det(1+s)
            assert (pow(nm[0],(p-1)//2,p)==1)==(k%2==0)
        lam=mul(lam,g,f)
for p,d in [(5,1),(5,2),(5,3),(13,2),(7,2),(3,2),(3,3)]: test(p,d); print("spinor lemma ok",p,d)
