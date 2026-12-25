"""Checks for arXiv:2605.26916 Conj 8.2.
(1) key lemma for random bipartite graphs L-E (not only preorders):
    sum_{A: L matchable into E\\A} z^|A|(1-z)^(|E|-|A|) = (1-z)^|L| * sum_c z^|c|,
    c in N^L with c(T)+|T| <= |N(T)| for all T.
(2) dim of span{prod_{e in Y} l_e : E\\Y spans, |Y|=j} = #c of degree j for random matrices with that support (mod p).
(3) the conjecture itself, Mbar computed from the Moebius function, at random rational points,
    for random preorders of size up to 6."""
import itertools,random
from fractions import Fraction as Fr
from math import comb
random.seed(5)
pc=lambda x:bin(x).count('1')
p=1000003
def rank(rows):
    rows=[r[:] for r in rows];rk=0
    if not rows:return 0
    for c in range(len(rows[0])):
        q=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if q is None:continue
        rows[rk],rows[q]=rows[q],rows[rk];iv=pow(rows[rk][c],-1,p)
        rows[rk]=[x*iv%p for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]:
                f=rows[i][c];rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
bad=0;t1=t2=0
for trial in range(500):
    d=random.randint(1,4);m=random.randint(d,8)
    N=[sum(1<<e for e in range(m) if random.random()<.6) for _ in range(d)]
    NT=[0]*(1<<d)
    for T in range(1,1<<d):
        for s in range(d):
            if T>>s&1:NT[T]|=N[s]
    good=[A for A in range(1<<m) if all(pc(NT[T]&~A)>=pc(T) for T in range(1<<d))]
    f=[0]*(m+1)
    for A in good:f[pc(A)]+=1
    h=[0]*(m+1);C=[]
    for c in itertools.product(range(m-d+1),repeat=d):
        if all(sum(c[s] for s in range(d) if T>>s&1)+pc(T)<=pc(NT[T]) for T in range(1<<d)):h[sum(c)]+=1
    r=m-d
    g=[sum(h[j]*comb(r-j,k-j) for j in range(min(k,r)+1) if k-j<=r-j) for k in range(m+1)]
    t1+=1
    if f!=g:bad+=1;print('LEMMA FAIL',N,f,g)
    if trial<120 and m<=7:
        M=[[random.randrange(1,p) if N[s]>>e&1 else 0 for e in range(m)] for s in range(d)]
        for j in range(r+1):
            rows=[]
            for A in good:
                if pc(A)!=j:continue
                pol={(0,)*d:1}
                for e in range(m):
                    if A>>e&1:
                        q={}
                        for k,v in pol.items():
                            for s in range(d):
                                if M[s][e]:
                                    kk=k[:s]+(k[s]+1,)+k[s+1:];q[kk]=(q.get(kk,0)+v*M[s][e])%p
                        pol=q
                rows.append(pol)
            keys=sorted({k for q in rows for k in q})
            t2+=1
            if rank([[q.get(k,0) for k in keys] for q in rows])!=h[j]:bad+=1;print('DIM FAIL',N,j)
t3=0
for trial in range(60):
    n=random.randint(1,5) if trial else 6;q=random.random()*.4
    r=[[i==j or random.random()<q for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    Is=[I for I in range(1<<n) if all(I>>a&1 for b in range(n) if I>>b&1 for a in range(n) if r[a][b])]
    P=[a for a in itertools.product(range(n+1),repeat=n) if all(sum(a[e] for e in range(n) if I>>e&1)<=pc(I) for I in Is)]
    if len(P)>260:P_full=False;continue
    P.sort(key=sum);le=lambda a,b:all(x<=y for x,y in zip(a,b))
    co={}
    for a in P:
        mu={}
        for b in P:
            if le(a,b):
                mu[b]=1 if a==b else -sum(v for c,v in mu.items() if le(c,b))
                k=(sum(a),sum(b));co[k]=co.get(k,0)+mu[b]
    MM=lambda X,Y:sum(v*X**i*Y**j for (i,j),v in co.items())
    bar=lambda X,Y:MM((1-Y)/(1-X*Y),1-X*Y)
    t3+=1
    for _ in range(6):
        X,Y=Fr(random.randint(2,60),7),Fr(random.randint(2,60),11)
        if X*Y==1:continue
        if (X*Y)**n*bar(1/X,1/Y)!=bar(Y,X):bad+=1;print('CONJ FAIL',r)
print('graphs',t1,'dims',t2,'preorders',t3,'failures',bad)
