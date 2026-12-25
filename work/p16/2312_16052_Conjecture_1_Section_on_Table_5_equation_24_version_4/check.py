from math import comb
from fractions import Fraction
from functools import lru_cache
def formula(r,n):
    return sum(Fraction(comb(n,i)*comb(max(n+(r-1)*i-1,0),n-i),n-i+1) for i in range(n+1))
def words(r,n):
    cnt=[r]*n; w=[]
    def go():
        if len(w)==r*n: yield tuple(w); return
        for a in range(n):
            if cnt[a]:
                cnt[a]-=1; w.append(a+1); yield from go(); w.pop(); cnt[a]+=1
    yield from go()
def has(w,p):
    L=len(w); o=lambda s:tuple((x>y)-(x<y) for x in s for y in s)
    P=o(p)
    return any(o((w[i],w[j],w[k]))==P for i in range(L) for j in range(i+1,L) for k in range(j+1,L))
@lru_cache(None)
def b(r,n,l):
    return 1 if n==0 else b(r,n-1,l+r)+sum(b(r,n-1,p) for p in range(1,l+1))
for r in range(1,7):
    for n in range(0,13): assert b(r,n,0)==formula(r,n),(r,n)
print("tree = formula for r<=6,n<=12; r=2:",[b(2,n,0) for n in range(9)])
# generate the two classes from the insertion trees; compare with full brute force
def ins(w,q,a,r): return w[:q]+(a,)*r+w[q:]
def sitesA(w): return [q for q in range(len(w)+1) if all(w[i]>=w[i+1] for i in range(q,len(w)-1))]
def sitesB(w): return [q for q in range(len(w)+1) if all(x>=y for x in w[:q] for y in w[q:])]
for r,N in [(1,6),(2,4),(3,3),(4,2),(5,2)]:
    for n in range(N+1):
        A=[()]; B=[()]
        for k in range(n):
            for (S,st) in ((A,sitesA),(B,sitesB)):
                for w in S:
                    a=n-k if st is sitesA else k+1
                    l=len(st(w))-1
                    assert sorted(len(st(ins(w,q,a,r)))-1 for q in st(w))==sorted([l+r]+list(range(1,l+1)))
            A=[ins(w,q,n-k,r) for w in A for q in sitesA(w)]
            B=[ins(w,q,k+1,r) for w in B for q in sitesB(w)]
        W=list(words(r,n))
        X={w for w in W if not has(w,(1,2,3)) and not has(w,(1,2,1))}
        Y={w for w in W if not has(w,(1,3,2)) and not has(w,(2,1,2))}
        assert len(set(A))==len(A) and set(A)==X and len(set(B))==len(B) and set(B)==Y and len(X)==len(Y)==formula(r,n)
        print(r,n,len(X))
