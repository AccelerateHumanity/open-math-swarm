# Independent check (PROOF review). Everything is computed from the definitions, by running tau on odd partitions.
# Checked: the conjecture, l_h, sum/distinctness, Lemma 1, facts (a),(b),(c), P'(i)=P(i+1)+d(i),
# "idle => multiplicity 0", and the statement that the lexmax of candidates drops by (1,0) per level.
import random, sys
from fractions import Fraction
def tops(c):                      # greedy blocks: scan from the largest part
    D=set()
    for t in sorted((x for x in c if c[x]),reverse=True):
        if t+2 not in D: D.add(t)
    return D
def tau(c,D):
    c=dict(c)
    for t in D:
        c[t]-=1
        if t>1: c[t-2]=c.get(t-2,0)+1
    return {x:v for x,v in c.items() if v}
def lh(pi):
    N=len(pi)
    while True:
        q=pi+[0]*(N-len(pi))
        if all(q[i]*(N-i-1)>=q[i+1]*(N-i) for i in range(N-1)): return N
        N+=1
def cands(P):
    out=[]
    for j in range(1,len(P)):
        m=P[j-1]-P[j]
        if P[j-1]>0: out.append((-(-P[j-1]//m)+j-1,(P[j-1]-1)%m+1))
    return out
def check(c0):
    g=max(c0); r=c0[g]; n=sum(x*v for x,v in c0.items())
    orb=[]; c=dict(c0)
    while c:
        D=tops(c); orb.append((c,D)); c=tau(c,D)
    b=lambda t,D:2*sum(x>t for x in D)+(t in D)
    bo=[sum(1 if t==1 else 2 for t in D) for c,D in orb]
    pi=[sum(x>=i for x in bo) for i in range(1,max(bo)+1)]
    assert sum(pi)==n and all(x>y for x,y in zip(pi,pi[1:]))
    N=lh(pi); assert 2*N-1==g
    # position literally, conditions (a),(b),(c)
    q=pi+[0]; k=len(pi); m=[q[i]-q[i+1] for i in range(k)]
    att=[j for j in range(1,k+1) if -(-pi[j-1]//m[j-1])+j-1==N]
    R={j:pi[j-1]-(N-j)*m[j-1] for j in att}
    j=min(j for j in att if R[j]==max(R.values()))
    rp=pi[j-1]%m[j-1] or m[j-1]
    assert rp==r,(c0,pi)
    prev=None
    for t in range(1,g+1,2):
        bs=[b(t,D) for _,D in orb]; bu=[b(t+2,D) for _,D in orb]
        K=max(bs)
        ext=bs+[0]
        assert all(ext[i]-ext[i+1] in(0,1) for i in range(len(bs)))
        P=[0]+[sum(x>=i for x in bs) for i in range(1,K+3)]
        Nn=[0]+[P[i]-P[i+1] for i in range(1,K+2)]
        d=[0]*(K+2)
        for (cc,D),x in zip(orb,bs):
            if x and t not in D and t+2 not in D:
                d[x]+=1; assert cc.get(t,0)==0
        Pu=[0]+[sum(x>=i for x in bu) for i in range(1,K+2)]
        for i in range(1,K+1):
            assert Nn[i]>=1 and Pu[i]==P[i+1]+d[i]
            if i%2: assert d[i]==0
            if d[i]: assert Nn[i]-d[i]>=Nn[i-1]
            if i%2 and (i==1 or d[i-1]) : assert Nn[i+1]-d[i+1]<=Nn[i]
        M=max(cands(P[1:]+[0]))
        assert M==((g-t)//2+1,r)
        if prev: assert prev==(M[0]+1,r)
        prev=M
def parts(n,mx):
    if n==0: yield {}; return
    if mx<1: return
    for v in range(n//mx,-1,-1):
        for p in parts(n-v*mx,mx-2):
            if v: p=dict(p); p[mx]=v
            yield p
cnt=0
for n in range(1,46):
    for p in parts(n,n if n%2 else n-1): check(p); cnt+=1
print("all odd partitions n<=45:",cnt)
random.seed(5)
for _ in range(6000):
    K=random.randint(1,14); c={}
    for t in range(1,2*K,2):
        if random.random()<.65: c[t]=random.randint(1,random.choice([1,3,10,25]))
    if c: check(c); cnt+=1
print("with random:",cnt)
