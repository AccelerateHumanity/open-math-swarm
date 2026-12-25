"""Independent recomputation: M is found by brute force over all natural matrices in a box, not from the formula."""
import itertools, random
from fractions import Fraction as F
def mul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def U(a,b,c): return ((1,a,c),(0,1,b),(0,0,1))
I=U(0,0,0); J=U(1,1,0)
# group membership from the two equations only
inG=lambda x: x[1][2]==x[0][1] and 2*x[0][2]==x[0][1]*(x[0][1]-1)
random.seed(1)
def rnd():
    a=F(random.randint(-50,50),random.randint(1,9)); return U(a,a,a*(a-1)/2)
for _ in range(500):
    x,y=rnd(),rnd(); a=x[0][1]
    assert inG(mul(x,y)) and mul(x,U(-a,-a,a*(a+1)/2))==I and inG(U(-a,-a,a*(a+1)/2))
B=60  # every natural point with all entries <= B
box=[U(a,b,c) for a in range(B+1) for b in range(B+1) for c in range(B+1) if inG(U(a,b,c))]
pw=[I]
for _ in range(60): pw.append(mul(pw[-1],J))
assert set(box)=={p for p in pw if max(map(max,p))<=B}   # natural points = powers of J
for g in range(1,30):
    N=6*g+8
    P=[I]
    for _ in range(2*N): P.append(mul(P[-1],J))
    idx={p:i for i,p in enumerate(P)}
    S=[P[a] for a in range(N+1) if a%2==0 or a>=2*g+1]; Sset=set(S)
    assert I in Sset
    for x in S:
        for y in S:
            k=idx[mul(x,y)]; assert k%2==0 or k>=2*g+1
    holes=[P[a] for a in range(N+1) if P[a] not in Sset]
    assert len(holes)==g
    r=max(max(map(max,h)) for h in holes)+1      # least k>=1 such that no hole has max entry >=k
    # direct search by the definition
    k=1
    while not all(p in Sset for p in P[:N+1] if p==I or max(map(max,p))>=k): k+=1
    assert k==r
    if g>=2: assert r==(2*g-1)*(g-1)+1
    if g<=8: print("g",g,"r",r,"floor(r/2)",r//2,"lower bound",r//2<=g,"upper",g<r)
print("all checks passed")
