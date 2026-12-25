# Independent checks used in writeup.md (pure python)
from itertools import combinations, product
from math import comb
from fractions import Fraction as Fr
import random
def N(a,b): return sum(2**(i-2)*comb(a+b-2*i,a-i) for i in range(2,a+1))
def alt(a,b): return sum((-1)**j*comb(a+b-2,a-2-2*j) for j in range(a//2))
assert all(N(a,b)==alt(a,b) for a in range(2,25) for b in range(a,40)); print("identity ok")
# 1. skew example, a=b=4, 15 pairs on {0..6}
raw="75 23,90 85,106 57,89 86,27 71,58 105,15 83,120 43,83 92,113 90,99 27,86 89,39 75,108 58,60 106"
st=lambda x:frozenset(i for i in range(12) if x>>i&1)
F=[tuple(st(int(v)) for v in p.split()) for p in raw.split(",")]
C=[A&B for A,B in F]
assert len(F)==15 and all(len(A)==4==len(B) and len(A&B)==2 for A,B in F)
viol=[(i,j) for i in range(15) for j in range(15) if i!=j and any(F[i][0]&F[j][1]<=c for c in C)]
assert all(i>j for i,j in viol) and viol
print("skew example ok: 15 >",N(4,4),"; violations only with i>j:",len(viol))
for A,B in F: print(" ","".join(map(str,sorted(A))),"".join(map(str,sorted(B))))
print("  C:",sorted({"".join(map(str,sorted(c))) for c in C}))
# 2. rank of D over F2 for every graph (m<=5) and random graphs: <= N(a,b)
def rank(rows):
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in piv: r^=piv[h]
            else: piv[h]=r;break
    return len(piv)
def rk(m,a,G):
    idx={s:i for i,s in enumerate(combinations(range(m),a-2))}
    return rank([sum(1<<idx[tuple(x for x in S if x not in e)] for e in G if e[0] in S and e[1] in S) for S in combinations(range(m),a)])
random.seed(1);cnt=0
for a,b in [(2,2),(2,3),(3,3),(3,4),(4,4),(4,5),(5,5),(5,6)]:
    m=a+b-2;E=list(combinations(range(m),2));best=0
    Gs=[[e for i,e in enumerate(E) if g>>i&1] for g in range(1<<len(E))] if m<=5 else [[e for e in E if random.random()<p] for p in (.1,.2,.4,.7) for _ in range(40)]+[[(2*i,2*i+1) for i in range(m//2)]]
    for G in Gs:
        r=rk(m,a,G);best=max(best,r);assert r<=N(a,b);cnt+=1
    assert best==N(a,b)
print("rank bound ok on",cnt,"graphs, attained")
# 3. weighted inequality on random greedy families of mixed sizes
def test(n):
    E=list(combinations(range(n),2));G=random.sample(E,random.randint(1,min(6,len(E))));Gs=[frozenset(e) for e in G]
    fam=[]
    for _ in range(400):
        c=random.choice(Gs);S=set(c);T=set(c)
        for u in range(n):
            if u not in c:
                r=random.random()
                if r<.45:S.add(u)
                elif r<.9:T.add(u)
        if all(not any(S&t<=e or s&T<=e for e in Gs) for s,t in fam): fam.append((S,T))
    p=[Fr(random.randint(1,9),10) for _ in range(n)];tot=Fr(0)
    for S,T in fam:
        w=Fr(1)
        for u in S-T:w*=p[u]
        for u in T-S:w*=1-p[u]
        u,v=S&T; tot+=w*(p[u]*p[v]+(1-p[u])*(1-p[v]))
    assert tot<=1; return tot
print("weighted inequality ok, max seen",float(max(test(random.randint(3,8)) for _ in range(1500))))
