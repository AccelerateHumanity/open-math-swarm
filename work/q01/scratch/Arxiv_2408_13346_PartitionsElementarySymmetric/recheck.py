# Independent recheck of the finite range 21<=n<=99999 and of the tail constants.
from itertools import combinations
from math import comb, factorial
from fractions import Fraction as F
import time
t0=time.time()
def parts(n,m,step_ok,distinct):
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        if step_ok(p):
            for r in parts(n-p,p-1 if distinct else p,step_ok,distinct): yield (p,)+r
def pre(p): return tuple(sorted(a*b*c for a,b,c in combinations(p,3)))
# A. exact o3,d3 from ALL partitions (definition), n<=32: validates the reductions
bad=[]
for n in range(1,33):
    O=set();Dd=set()
    for p in parts(n,n,lambda x:True,False):
        m=pre(p)
        if all(x%2 for x in m): O.add(m)
        if len(set(m))==len(m): Dd.add(m)
    if len(O)<len(Dd): bad.append(n)
    if n>=18: print(n,'o3',len(O),'d3',len(Dd))
print('A: n<=32 with o3<d3:',bad,time.time()-t0,flush=True)
assert all(n<21 for n in bad)
# B. 33<=n<=79. d3 <= 1 + #3-part + #(distinct, >=4 parts, nodup pre)
N=100000
def nod(p):
    s=set()
    for a,b,c in combinations(p,3):
        q=a*b*c
        if q in s: return False
        s.add(q)
    return True
q=[1]+[0]*200
for k in range(1,201):
    for s in range(200,k-1,-1): q[s]+=q[s-k]
for n in range(33,80):
    ub=1+sum(1 for a in range(1,n//3+1) for b in range(a,(n-a)//2+1))
    ub+=sum(1 for p in parts(n,n,lambda x:True,True) if len(p)>=4 and nod(p))
    lb=1+q[n-2]; how='bound'
    if lb<ub:
        lb=len({pre(p) for p in parts(n,n,lambda x:x%2==1,False)}); how='exact o3'
    assert lb>=ub,(n,lb,ub)
    print(n,how,lb,ub,flush=True)
print('B ok',time.time()-t0,flush=True)
# C. 80<=n<=99999. D via Q(q)=P(q)/P(q^2): sum over triangular numbers:
#    sum_k (-1)^k q^{k^2} (k in Z) * Q(q) = pentagonal series sum (-1)^k q^{k(3k-1)/2}
#    since prod(1-q^n)/(1+q^n)=theta4 and Q*theta4=prod(1-q^n)
D=[0]*(N+1); pent={0:1}
k=1
while k*(3*k-1)//2<=N:
    for g in (k*(3*k-1)//2,k*(3*k+1)//2): pent[g]=(-1)**k
    k+=1
for n in range(N+1):
    s=0;k=1
    while k*k<=n:
        s = s+D[n-k*k] if k&1 else s-D[n-k*k]
        k+=1
    D[n]=pent.get(n,0)+2*s
assert D[:201]==q
print('D ok',time.time()-t0,flush=True)
S=(1,2,3,4,5,6,8,9,10,12)
G=D[:]
for x in S:
    for n in range(x,N+1): G[n]-=G[n-x]
g=[1]+[0]*300
for k in range(1,301):
    if k not in S:
        for s in range(300,k-1,-1): g[s]+=g[s-k]
assert G[:301]==g
def good(A):
    return not any(a*b==c*d or a*c==b*d or a*d==b*c for a,b,c,d in combinations(A,4))
subs=[A for r in range(11) for A in combinations(S,r)]
gs=[sum(A) for A in subs if good(A)]
h={}
for s in gs: h[s]=h.get(s,0)+1
print('good subsets',len(gs))
worst=None
for n in range(80,N+1):
    R=sum(c*G[n-s] for s,c in h.items())
    m=D[n-2]-R-(n*n//12+n)
    assert m>=0,n
    if n<84: print(n,m)
print('C ok',time.time()-t0,flush=True)
# D. tail constants
als=[sum(A) for A in subs]
def cnt(l,j): return sum(1 for s in l if s<=j)
# Abel: histogram of (A shifted by 2) + 38*[0] - good - 430*[50] has nonneg prefix sums
for j in range(63):
    assert cnt(als,j-2)+38-cnt(gs,j)-430*(j>=50)>=0,j
assert cnt(als,42)==887
t=199;M=(5*t*t+11*t+4)//2
E=sum(F(comb(44,r)*2**(44-r)*M**(r-1),2**(r-1)*factorial(r-1)) for r in range(1,45))
assert 10**6*(M+1)*E<=comb(3*t,t)
assert F(1011,1000)**44<6 and F(1,45)+F(1,10**6)<=F(1,44)
assert F(430,1024)*F(43,44)**92-F(38,887)>F(1,150)
assert 10**6*comb(44,3)*2**41//8>150
print('D ok',time.time()-t0)
