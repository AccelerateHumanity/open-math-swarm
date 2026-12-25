"""Numerical checks of the steps in writeup.md (prime case, prime-power case)."""
import random
from itertools import combinations
from math import comb
random.seed(1)
# Step 3 (Theorem 1): the weighted sum L equals the predicted nonzero multiple of b, for random symmetric U.
def step3(q,n):
    k=n//2; pos=random.sample(range(1,(q+1)//2),k); U=[0]+pos+[q-x for x in pos]
    a,b=random.sample(pos,2); a=random.choice([a,q-a]); b=random.choice([b,q-b])
    C=[u for u in U if u!=(-a)%q]; R=[u for u in U if u!=(-b)%q]
    M=set(C)&set(R); N=set(C)&{(-r)%q for r in R}; assert len(M)==len(N)==n-1
    def prod(l):
        p=1
        for t in l:p=p*t%q
        return p
    L=0
    for c in C:
        for r in R:
            num=c*prod(c+r-m for m in M)*prod(c-r-m for m in N)
            den=prod(c-x for x in C if x!=c)*prod(r-x for x in R if x!=r)
            L+=num*pow(den,-1,q)
    pred=b*(-1)**(k-1)*(2*comb(n-2,k-1)-comb(n-1,k))
    assert (L-pred)%q==0 and pred%q, (q,n,L%q,pred%q)
t=0
for q in [7,11,13,17,23,31,53,101]:
    for n in range(4,min(q-1,24)+1,2):
        for _ in range(10): step3(q,n); t+=1
print("step 3 identity ok",t)
# direct check of the two theorems by enumeration: single C, set of admissible y
def Dstar(e,C):
    S=set(C); return [y for y in range(e) if all((c+y)%e in S or (c-y)%e in S for c in C)]
for q in [3,5,7,11,13,17]:
    for n in range(1,q):
        for T in combinations(range(1,q),n-1):
            assert len(Dstar(q,(0,)+T))<=n+1
print("Lemma 1 ok for primes <=17")
for q,e in [(2,8),(2,16),(3,9),(5,25),(7,49)]:
    for n in range(1,e,2):
        if comb(n,(n-1)//2)%q==0 or comb(e-1,n-1)>60000: continue
        for T in combinations(range(1,e),n-1):
            assert len([y for y in Dstar(e,(0,)+T) if True])<=n
        print("Lemma 2 ok e",e,"n",n)
