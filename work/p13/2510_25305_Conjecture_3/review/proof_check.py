"""Independent recheck (written without reusing check.py).
A: every regular family (n<=6; all for <=20 possible edges via orbit-free enumeration by bitmask in DFS with degree pruning),
   exact E[T] by inclusion-exclusion, exact tail P(T<=k) by inclusion-exclusion.
B: brute force of the key counting claim #{z in A^k: contains g, covers} <= #{w in B^k: contains h, meets C_c (c in J)}
   for random g,A,h,B on small ticket sets, by direct enumeration of sequences."""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, factorial
import random, sys
def families(n,l):
    """all nonempty regular families, by choosing edges with the degree d fixed (exact)"""
    ed=[c for c in combinations(range(n),l)]
    M=len(ed)
    last=[max(i for i,e in enumerate(ed) if v in e) for v in range(n)]
    for d in range(1,comb(n-1,l-1)+1):
        if n*d%l: continue
        deg=[0]*n; ch=[]
        def rec(i):
            if i==M:
                yield list(ch); return
            for take in (1,0):
                if take:
                    if any(deg[v]>=d for v in ed[i]): continue
                    for v in ed[i]: deg[v]+=1
                    ch.append(ed[i])
                if all(deg[v]==d for v in range(n) if last[v]==i): yield from rec(i+1)
                if take:
                    for v in ed[i]: deg[v]-=1
                    ch.pop()
        yield from rec(0)
def coverstats(n,F,K):
    N=len(F); cnt={}
    ms=[sum(1<<v for v in e) for e in F]
    # a(U) = number of edges avoiding U ; signed sum
    for U in range(1<<n):
        a=sum(1 for x in ms if not x&U)
        cnt[a]=cnt.get(a,0)+(-1)**bin(U).count('1')
    tail=[sum(c*a**k for a,c in cnt.items()) for k in range(K+1)]     # covering sequences of length k
    E=-sum(Fr(c*N,N-a) for a,c in cnt.items() if a<N)                  # sum_k (1-P(T<=k))
    return tail,E
def surj(k,m): return sum((-1)**j*comb(m,j)*(m-j)**k for j in range(m+1))
tot=0
for n in range(1,7):
    for l in range(1,n+1):
        m=n//l; lb=m*sum(Fr(1,j) for j in range(1,m+1)); c=0; best=None; seen={}
        for F in families(n,l):
            c+=1; N=len(F)
            assert m*sum(0 in e for e in F)<=N
            t,E=coverstats(n,F,10)
            assert all(t[k]*m**k<=surj(k,m)*N**k for k in range(11)),(n,F)
            assert E>=lb,(n,F,E)
            best=E if best is None else min(best,E)
        tot+=c; print(n,l,'families',c,'min E',best,'bound',lb,flush=True)
print('A ok',tot)
random.seed(7); trials=0;tight=0
def claim(n,F,k,full=False):
    global trials,tight
    l=len(F[0]); m=n//l; N=len(F)
    X=[(e,i) for e in F for i in range(m)]; Y=[(c,j) for c in range(m) for j in range(N)]
    s=random.randint(0,m); J=set(range(m-s)); r=s
    g=random.sample(X,r)
    rest=[y for y in Y if y[0] not in J]
    if r>len(rest): return
    h=random.sample(rest,r)
    lo=len(J)*N+r
    size=random.randint(lo,m*N) if lo<=m*N else None
    A=g+random.sample([x for x in X if x not in g],size-r)
    must=[y for y in Y if y[0] in J]+h
    B=must+random.sample([y for y in Y if y not in must],size-len(must))
    if size**k>60000: return
    L=sum(1 for z in product(A,repeat=k) if set(g)<=set(z) and len(set().union(*[x[0] for x in z]))==n)
    R=sum(1 for w in product(B,repeat=k) if set(h)<=set(w) and J<={y[0] for y in w})
    assert L<=R,(F,A,g,B,h,L,R); trials+=1; tight+=(L==R and L>0)
pool=[(n,F) for n,l in [(2,1),(3,1),(4,2),(5,2),(3,2),(4,3),(5,3),(4,1),(6,2),(6,3)] for F in (families(n,l) if n<6 else [[c for c in combinations(range(6),l)][:0] or f for f in ([[(0,1),(2,3),(4,5)]] if l==2 else [[(0,1,2),(3,4,5)],[(0,1,2),(3,4,5),(0,1,3),(2,4,5)]])])]
for _ in range(6000):
    n,F=random.choice(pool); claim(n,F,random.randint(1,5))
print('B ok',trials,'nonzero equalities',tight)
