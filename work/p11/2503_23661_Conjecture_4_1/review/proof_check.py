"""Independent recheck for the PROOF review (arXiv:2503.23661, Conjecture 4.1).
A. m=1: literal definition by brute force; valid orderings of M^n <-> the n order types Desc(t).
B. literal definition = face insertion for all assignments with <= 6 creases.
C. the case step of the Lean induction, over all relative orders of 4 faces.
D. counts of S(m,k), m-th differences against m^m."""
from itertools import permutations, product
from math import e, pi, sqrt
def circ(p,q,r,s): return p<q<r<s or q<r<s<p or r<s<p<q or s<p<q<r
def valid(mu,a):
    n=len(mu)
    for i in range(n):
        if ((mu[i]=='M')==(i%2==0))!=(a[i]>a[i+1]): return False
    return not any((i-j)%2==0 and circ(a[i],a[j],a[i+1],a[j+1]) for i in range(n) for j in range(n))
def desc(t,n):  # order type -> permutation, or None if comparisons are not a linear order
    less=lambda i,j:(i<=t and i%2==1) or (t<i and j<t and t%2==1) or (t<i and t<=j and j%2==0)
    pos=[0]*(n+1)
    for i in range(n+1):
        for j in range(i): pos[j if less(i,j) else i]+=1
    return tuple(pos) if sorted(pos)==list(range(n+1)) else None
for n in range(1,9):
    L={a for a in permutations(range(n+1)) if valid('M'*n,a)}
    T={desc(t,n) for t in range(1,n+1)}
    assert L==T and len(L)==n and None not in T
print("A ok: c(M^n)=n and the orderings are exactly Desc(1..n), n<=8")
def insert(mu):
    cur={(0,)}
    for i,x in enumerate(mu):
        new=set(); side=i%2; d=-1 if (x=='M')==(i%2==0) else 1
        for w in cur:
            at={f:p for p,f in enumerate(w)}; p=at[i]
            while True:
                g=p if d<0 else p+1
                new.add(w[:g]+(i+1,)+w[g:])
                p+=d
                if not 0<=p<=i: break
                f=w[p]; h=f+1 if f%2==side else f-1   # partner of f on this side
                if h<0: continue
                if (at[h]-p)*d<0: break
                p=at[h]
        cur=new
    return cur
for n in range(1,7):
    cnt={mu:0 for mu in product('MV',repeat=n)}
    for a in permutations(range(n+1)):
        mu=tuple('M' if (a[i]>a[i+1])==(i%2==0) else 'V' for i in range(n))
        cnt[mu]+=valid(mu,a)
    assert all(len(insert(mu))==c for mu,c in cnt.items())
print("B ok")
for par in (0,1):   # p even / odd ; faces p,p+1,p+2,p+3 = w,x,y,z
    s=-1 if par else 1
    for w,x,y,z in permutations(range(4)):
        if circ(w,y,x,z) or circ(y,w,z,x) or not s*z<s*y or not s*x<s*w: continue
        if s*x<s*y<s*w: assert s*x<s*z<s*y          # inward: forced
        if s*x<s*w<s*y: assert s*z<s*x or s*w<s*z   # outward: outermost, or just inside y
print("C ok; e/sqrt(2pi) =",e/sqrt(2*pi))
for m,K in ((1,12),(2,16),(3,12),(4,8)):
    v=[len(insert([ 'MV'[(i//k)%2] for i in range(m*k)])) for k in range(1,K+1)]
    df=v
    for _ in range(m): df=[b-a for a,b in zip(df,df[1:])]
    print(m,v,"m-th differences",set(df),"m^m",m**m)
    assert set(df)=={m**m}
