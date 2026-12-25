"""Checks for the proof in writeup.md (standard library only).
A: direct brute force on partitions of n<=N, from the definition of the game.
B: every lemma of the proof on all run-pair lists with boundary length <=M.
Run pairs here are true (multiplicity, drop), both >=1."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10**6)
N=int(sys.argv[1]);M=int(sys.argv[2])
def mex(s):
    n=0
    while n in s:n+=1
    return n
# --- A
def parts(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
cp={():(0,1)}
bad=cnt=0
def popts(l):
    s={l[:i]+l[i+1:] for i in range(len(l))}
    s|={tuple(x for x in (y-(y>=j) for y in l) if x) for j in range(1,l[0]+1)}
    return s
for n in range(1,N+1):
    for l in parts(n,n):
        o=[cp[q] for q in popts(l)]
        cp[l]=(mex({x for x,_ in o}),mex({y for _,y in o}))
        hook=len(l)%2==0 and l[0]%2==0 and all(x==1 for x in l[1:])
        cnt+=1; bad+=(cp[l]==(0,1))!=hook
print("A: nonempty partitions",cnt,"exceptions",bad)
# --- B
A=lambda x:x[0]==1 and x[1]%2==1
B=lambda x:x[1]==1 and x[0]%2==1
@lru_cache(None)
def opts(p):
    s=set();k=len(p)
    for i,(a,b) in enumerate(p):
        P,Q=p[:i],p[i+1:]
        if a>1:s.add(P+((a-1,b),)+Q)
        elif i==0:s.add(Q)
        else:s.add(P[:-1]+((P[-1][0],P[-1][1]+b),)+Q)
        if b>1:s.add(P+((a,b-1),)+Q)
        elif i==k-1:s.add(P)
        else:s.add(P+((a+Q[0][0],Q[0][1]),)+Q[1:])
    return s
def lists(m):
    if m==0: yield ();return
    for t in range(2,m+1):
        for q in lists(m-t):
            for a in range(1,t): yield ((a,t-a),)+q
g={():(0,1)}
c=dict.fromkeys("n T Gen F1 F2".split(),0)
for m in range(2,M+1):
    for p in lists(m):
        o=[g[q] for q in opts(p)]
        v=g[p]=(mex({x for x,_ in o}),mex({y for _,y in o}))
        k=len(p);L=0
        while L<k and A(p[L]):L+=1
        R=0
        while R<k and B(p[k-1-R]):R+=1
        D=min(k,L+R);cov=L+R>=k;V=v[1]==1
        c["n"]+=1
        assert (v[0]==0)==(m%2==0 and D%2==0)
        assert (v[1]==0)==(m%2==0 and (D%2==0)!=cov)
        if m%2==0:
            c["T"]+=1; assert V==(k==2 and A(p[0]) and B(p[1])),p
        else:
            assert not cov
            K=p[L:k-R]
            if len(K)>1 or min(K[0])>=2:
                c["Gen"]+=1; assert V==((L+R)%2==0),p
            if k>1 and p[0][0]==1 and p[0][1]%2==0 and p[1]==(1,1) and R==k-1:
                c["F1"]+=1; assert V==(k-2>=2 and k%2==0),p
            if p[0]==(2,1) and R==k-1:
                c["F2"]+=1; assert V==(k-1>=2 and k%2==1),p
print("B: all lemmas hold; lists checked",c)
