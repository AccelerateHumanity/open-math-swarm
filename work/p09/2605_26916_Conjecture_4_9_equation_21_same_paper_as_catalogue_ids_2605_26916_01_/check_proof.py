# Independent test of (21) and of the two lemmas of the known proof, exact arithmetic.
# (A) direct definition: chain sums at [m]_q for q=2, Lagrange interpolation in [m]_q, value at -1/2 (n<=3)
# (B) support lemma, reciprocity and the resulting identity at p=1/q=2,3,5 (n<=4 all, random n=5)
import itertools, random
from fractions import Fraction as Fr
def closure(r):
    n=len(r)
    for k in range(n):
        for i in range(n):
            for j in range(n): r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    return r
def preorders(n):
    prs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for bits in range(1<<len(prs)):
        r=[[i==j for j in range(n)] for i in range(n)]
        for k,(i,j) in enumerate(prs):
            if bits>>k&1: r[i][j]=True
        if closure([x[:] for x in r])==r: yield r      # r[i][j] means i<=j
def ideals(r):
    n=len(r)
    return [I for I in range(1,1<<n) if all(not(I>>b&1 and r[a][b]) or I>>a&1 for a in range(n) for b in range(n))]
pc=lambda x:bin(x).count('1')
def points(n,Is,cap):   # x>=0, x(I)<=cap[I] for I in Is, all coordinates <=n
    return [x for x in itertools.product(range(n+1),repeat=n) if all(sum(x[e] for e in range(n) if I>>e&1)<=cap[I] for I in Is)]
def gb(top,a):          # generalized binomial
    v=Fr(1)
    for j in range(a): v=v*(top-j)/(j+1)
    return v
sup=lambda x:sum(1<<i for i,c in enumerate(x) if c)
def B(r):
    n=len(r);Is=ideals(r);full=(1<<n)-1;Js=[full^I for I in Is if I!=full]+[full]
    P=points(n,Is,{I:pc(I) for I in Is}); S0=set(P)
    up=lambda a:[tuple(c+(i==e) for i,c in enumerate(a)) for e in range(n)]
    M=[a for a in P if not any(b in S0 for b in up(a))]
    assert M==[a for a in P if sum(a)==n]
    for S in range(1<<n):
        N=len(points(n,Js,{J:pc(J&S)-1 for J in Js}))
        assert N==sum(1 for a in M if sup(a)&~S==0)
        F=Fr(0)
        for a in P:
            t=Fr(1)
            for e in range(n): t*=gb((-2 if S>>e&1 else -1)+a[e]-1,a[e])
            F+=t
        assert F==(-1)**n*N
    for p in (2,3,5):
        w=[1,-(1+p),p]+[0]*n; L=0
        for a in P:
            t=1
            for c in a: t*=w[c]
            L+=t
        assert L==(-1)**n*sum(p**pc(sup(a)) for a in M)
def A(r):
    n=len(r);Is=ideals(r);P=points(n,Is,{I:pc(I) for I in Is});q=2
    M=[a for a in P if sum(a)==n]
    below=[[j for j,b in enumerate(P) if all(x<=y for x,y in zip(b,a))] for a in P]
    d=n*(n+1)//2+n+1       # more nodes than needed: degree in [m]_q is at most n; extra nodes test it
    f=[Fr(q)**sum(a) for a in P]; xs=[];ys=[]
    for m in range(2,d+2):
        xs.append(Fr(q**m-1));ys.append(sum(f))
        f=[Fr(q)**sum(a)*sum(f[j] for j in below[i]) for i,a in enumerate(P)]
    def val(k,x):
        s=Fr(0)
        for i in range(k):
            t=ys[i]
            for j in range(k):
                if j!=i: t*=(x-xs[j])/(xs[i]-xs[j])
            s+=t
        return s
    x=Fr(-1,q); assert val(n+1,x)==val(d,x)==(-1)**n*sum(Fr(1,q)**pc(sup(a)) for a in M)
for n in (1,2,3):
    k=0
    for r in preorders(n): A(r);k+=1
    print('direct definition, n =',n,':',k,'preorders ok')
for n in (1,2,3,4):
    k=0
    for r in preorders(n): B(r);k+=1
    print('lemmas and identity, n =',n,':',k,'preorders ok',flush=True)
random.seed(7)
for _ in range(12):
    p=random.random()*.4;B(closure([[i==j or random.random()<p for j in range(5)] for i in range(5)]))
print('lemmas and identity, n = 5 : 12 random preorders ok')
