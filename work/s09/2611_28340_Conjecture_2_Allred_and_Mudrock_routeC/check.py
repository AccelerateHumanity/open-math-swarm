# random tests of Lemma A (direct inequality) and Lemma B (gain step) on K_p v G
import random, itertools
from fractions import Fraction as F
def cnt(adj,L):
    n=len(L); col=[None]*n
    def rec(i):
        if i==n: return 1
        s=0
        for c in L[i]:
            if all(col[j]!=c for j in adj[i] if j<i):
                col[i]=c; s+=rec(i+1)
        return s
    return rec(0)
random.seed(1); tA=tB=0
for it in range(4000):
    p=random.randint(1,4); n=random.randint(1,4); d=random.randint(1,3)
    N=p+n; m=p+d
    adj=[set() for _ in range(N)]
    for i in range(N):
        for j in range(i):
            if j<p or random.random()<.5: adj[i].add(j); adj[j].add(i)
    base=set(range(m)); L=[]
    for v in range(N):
        s=set(base)
        for _ in range(random.choice([0,0,0,1,1,2])):
            s.discard(random.choice(sorted(s))); 
        while len(s)<m: s.add(random.randrange(m+3))
        L.append(sorted(s))
    PL=cnt(adj,L); P=cnt(adj,[sorted(base)]*N)
    A=set(L[0]); t=[len(A-set(l)) for l in L]; T=sum(t)
    if T<=m:
        assert PL>=F(m-T,m)*(1+F(T,d+1))*P; tA+=1
    if T<=p-1: assert PL>=P
    # B: exact averaging identity for the lists after colouring vertex 0
    if N>1 and m>1:
        c=L[0][0]; sub=[[x for x in l if x!=c] for l in L[1:]]
        ad=[{j-1 for j in adj[i] if j>0} for i in range(1,N)]
        big=[i for i,l in enumerate(sub) if len(l)==m]
        if big:
            i=big[0]; tot=sum(cnt(ad,sub[:i]+[[y for y in sub[i] if y!=x]]+sub[i+1:]) for x in sub[i])
            assert tot==(m-1)*cnt(ad,sub); tB+=1
print("ok",tA,tB)
