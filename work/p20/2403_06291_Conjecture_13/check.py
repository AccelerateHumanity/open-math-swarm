# Checks: pairwise disjoint k-sets A_1..A_m and k-sets C_1..C_n have at least k^(m-1) C(k,n+1)
# distinct transversal images, k >= m+n. Random C_j; also checks that equality occurs at C_j = A_1.
import random, itertools
from math import comb
random.seed(1)
def images(sets):
    S={frozenset()}
    for X in sets: S={B|{c} for B in S for c in X if c not in B}
    return len(S)
def bound(k,m,n): return k**(m-1)*comb(k,n+1)
tot=0
for m,n,k,T in [(2,1,3,300),(2,1,5,300),(2,2,4,1500),(2,2,5,500),(2,3,5,300),(3,1,4,300),(3,2,5,150),(2,4,6,30),(4,1,5,60),(1,3,4,300),(3,3,6,5)]:
    A=[frozenset(range(i*k,i*k+k)) for i in range(m)]
    assert images(A+[A[0]]*n)==bound(k,m,n)
    lo=10**9
    for _ in range(T):
        U=list(range(random.choice([k*m,k*m,k*m+1,k*m+k])))
        C=[]
        for j in range(n):
            if C and random.random()<.5:
                c=set(random.choice(C)); c.remove(random.choice(sorted(c)))
                c.add(random.choice([u for u in U if u not in c]))
            else: c=set(random.sample(U,k))
            C.append(frozenset(c))
        v=images(A+C); assert v>=bound(k,m,n),(m,n,k,C); lo=min(lo,v); tot+=1
    print(f"m={m} n={n} k={k}: bound {bound(k,m,n)}, smallest random value {lo}")
print("exhaustive m=2,n=2,k=4 inside A1 u A2")
A=[frozenset(range(4)),frozenset(range(4,8))]
P=[frozenset(c) for c in itertools.combinations(range(8),4)]
print("min",min(images(A+[c,d]) for c in P for d in P),"bound",bound(4,2,2))
print("ok",tot)
