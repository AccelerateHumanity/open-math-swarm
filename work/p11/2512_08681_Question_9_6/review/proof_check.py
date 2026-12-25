# Independent recheck of every step of the proof (reviewer, part PROOF).
from math import gcd
from itertools import combinations
# 1. Lemma and each intermediate claim; c is NOT restricted to divisors here: all e<c<=e+2*(r-1) .. plus c up to e(e-1)+1 for small e
n=0
for e in range(2,61):
    N=e*(e-1)
    for a in range(e,N+1):            # a=r-1>=e
        if N%a: continue
        r=a+1
        for c in range(e+1,N+2*a+2):
            if c*(e-1)%a: continue
            g,h=gcd(c,e),gcd(r,e)
            assert g*(e-1)%a==0
            k=g*(e-1)//a
            assert 1<=k<g and (g-k)%h==0 and h<=g-k<g
            n+=1
print("lemma: all intermediate claims hold in",n,"cases")
# 2. direct search for parameters admissible in both orientations, by brute force on (r,c)
bad=0; one=0
for e in range(2,401):
    N=e*(e-1); D=[d+1 for d in range(e,N+1) if N%d==0]
    for r in D:
        for c in D:
            x=c*(e-1)%(r-1)==0; y=r*(e-1)%(c-1)==0
            one+=x; bad+=x and y
print("e<=400: ordered pairs passing one orientation",one,", both",bad)
# without e<r,c the claim is false (trivial parameters)
print("boundary e=r=c=5 passes both:",5*4%4==0 and 5*4%4==0)
# 3. counting identities on the paper's Figure 1 array
cols=[[5,3,4,6],[7,8,3,9],[6,7,10,1],[8,5,2,10],[11,2,7,4],[9,1,5,11],[4,12,1,8],[12,6,9,2],[10,11,12,3]]
C=[set(x) for x in cols]; R=[set(x) for x in zip(*cols)]; r,c,v,e=4,9,12,3
assert v*e==r*c and all(sum(x in q for q in R)==e==sum(x in q for q in C) for x in range(1,13))
assert {len(p&q) for p in R for q in C}=={e}
for i in range(r):
    for S in [R[i]]+[R[i]&q for q in C]:
        assert sum(len(S&R[s]) for s in range(r) if s!=i)==len(S)*(e-1)
print("Figure 1: RR",{len(p&q) for p,q in combinations(R,2)},"CC",{len(p&q) for p,q in combinations(C,2)},
 "RRC",{len(p&q&k) for p,q in combinations(R,2) for k in C},"CCR",{len(p&q&k) for p,q in combinations(C,2) for k in R})
