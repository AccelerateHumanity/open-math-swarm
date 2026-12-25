"""Independent checks of each step of the proof (PROOF review)."""
from itertools import product, combinations
from math import comb
from fractions import Fraction
from collections import Counter

def std(u): return tuple(1+sum(b<a for b in u) for a in u)
def leaders(w): return [w[i] for i in range(len(w)) if i==0 or not w[i-1]<w[i]]
def flat(w):
    l=leaders(w); return all(a<b for a,b in zip(l,l[1:]))
def Q(u): return all(u[j-1]<u[j] or all(u[j]<x for x in u[j+1:]) for j in range(1,len(u)))
def fubini(n): return {w for w in product(range(1,n+1),repeat=n) if std(w)==w}

# s_n straight from the definition; Table-2 style run distribution
F={n:fubini(n) for n in range(8)}
FL={n:{w for w in F[n] if flat(w)} for n in F}
s=[len(FL[n]) for n in range(8)]
print("Fubini numbers",[len(F[n]) for n in F]); print("s_0..s_7",s)
for n in range(1,8): print(n,sorted(Counter(len(leaders(w)) for w in FL[n]).items()))

# step 1: flattened <=> first letter < rest and tail good, ALL words
for m in range(1,7):
    for w in product(range(1,6),repeat=m):
        assert flat(w)==(all(w[0]<x for x in w[1:]) and Q(w[1:]))
# step 2: bijection r -> 1,(r+1)
R={m:{r for r in F[m] if Q(r)} for m in range(7)}
for m in R: assert {(1,)+tuple(x+1 for x in r) for r in R[m]}==FL[m+1]

# products
def mul(a,b,M):
    c=[0]*(M+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j<=M: c[i+j]+=x*y
    return c
def P(n,M):
    p=[1]+[0]*M
    for i in range(1,n+1):
        p=mul(p,[1]+[comb(i,j) for j in range(M)],M)
    return p
# step 3: count good words over [n]; decomposition unique; step 4: fibres and binomial sum
for n in range(0,6):
    p=P(n,6)
    for m in range(0,7):
        g=[u for u in product(range(1,n+1),repeat=m) if Q(u)]
        assert len(g)==p[m]==sum(comb(n,len(set(r))) for r in R[m]),(n,m)
        c=Counter(map(std,g)); assert all(c[r]==comb(n,len(set(r))) for r in R[m]) and set(c)<=R[m]
for n in range(1,5):   # the gluing map itself, lengths <=5
    inner=[v for m in range(6) for v in product(range(2,n+1),repeat=m) if Q(v)]
    im=Counter()
    for e in (0,1):
        for k in range(n):
            for S in combinations(range(2,n+1),k):
                for v in inner:
                    w=(1,)*e+S+(1,)+v
                    if len(w)<=5: im[w]+=1
    assert max(im.values())==1
    assert set(im)=={u for m in range(6) for u in product(range(1,n+1),repeat=m) if 1 in u and Q(u)}
# exact series: [x^m]P_n is a polynomial in n of degree <=2m, so expand in C(n,k); sum C(n,k)/2^(n+1)=1
M=10; T=[P(n,M) for n in range(2*M+3)]
ser=[]
for m in range(M+1):
    d=[t[m] for t in T]; tot=0; co=[]
    while d: co.append(d[0]); d=[b-a for a,b in zip(d,d[1:])]
    assert all(c==0 for c in co[2*m+1:]); ser.append(sum(co))
print("series coefficients",ser); assert ser[:7]==s[1:]
assert ser[2]==3!=s[2]
# numerical partial sum as a check on the expansion
N=400; tot=[Fraction(0)]*6; p=[1]+[0]*5
for n in range(N):
    for m in range(6): tot[m]+=Fraction(p[m],2**(n+1))
    p=mul(p,[1]+[comb(n+1,j) for j in range(5)],5)
print("partial sums",[float(t) for t in tot]); print("all assertions passed")
