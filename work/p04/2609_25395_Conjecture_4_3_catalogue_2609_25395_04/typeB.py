# exact check of the type-B argument on every 2-coclosed C (n=2,3) and random ones (n=4)
import itertools, random, sys
from fractions import Fraction as F
def setup(n):
    P=[]
    for a in range(n):
        v=[0]*n; v[a]=1; P.append(tuple(v))
        for b in range(a+1,n):
            for s in(1,-1):
                v=[0]*n; v[b]=1; v[a]=s; P.append(tuple(v))
    pos=lambda v: next(x for x in reversed(v) if x)>0
    dot=lambda x,y:sum(p*q for p,q in zip(x,y))
    def refl(a,x):
        k=F(2*dot(a,x),dot(a,a)); return tuple(int(p-k*q) for p,q in zip(x,a))
    cone={}
    for x,y in itertools.combinations(P,2):
        L=[]
        for z in P:
            if z in(x,y):continue
            g=dot(x,x)*dot(y,y)-dot(x,y)**2
            a=F(dot(z,x)*dot(y,y)-dot(z,y)*dot(x,y),g); b=F(dot(z,y)*dot(x,x)-dot(z,x)*dot(x,y),g)
            if a>=0 and b>=0 and all(a*p+b*q==r for p,q,r in zip(x,y,z)): L.append(z)
        cone[x,y]=cone[y,x]=L
    return P,pos,dot,refl,cone
def cl(A,cone):
    A=set(A)
    while 1:
        new={z for x in A for y in A if x!=y for z in cone[x,y]}-A
        if not new:return A
        A|=new
def Sform(C,n,P):
    e=lambda b,a:tuple((i==b)-(i==a) for i in range(n)); f=lambda a,b:tuple(int(i in(a,b)) for i in range(n)); g=lambda a:tuple(int(i==a) for i in range(n))
    r=[[a==b or(a<b and e(b,a) in C) for b in range(n)]for a in range(n)]
    for k in range(n):
        for a in range(n):
            for b in range(n): r[a][b]|=r[a][k] and r[k][b]
    S=set()
    for a in range(n):
        if any(g(c) in C and r[c][a] for c in range(n)):S.add(g(a))
        for b in range(a+1,n):
            if r[a][b]:S.add(e(b,a))
            if any(c!=d and f(c,d) in C and r[c][a] and r[d][b] for c in range(n) for d in range(n)) or any(g(c) in C and r[c][a] and r[c][b] for c in range(n)):S.add(f(a,b))
    return S
def pbr(C,P,pos,refl):
    out=set()
    for b in P:
        # states: matrix of u = images of standard basis
        n=len(b); I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
        ap=lambda u,x:tuple(sum(x[i]*u[i][j] for i in range(n)) for j in range(n))
        inb={x for x in P if not pos(refl(b,x))}
        seen={I};Q=[I];ok=False
        while Q and not ok:
            u=Q.pop()
            for a in C:
                y=ap(u,a)
                if y not in inb:continue
                if y==b: ok=True;break
                z=tuple(ap(u,refl(a,I[i])) for i in range(n))
                if z not in seen: seen.add(z);Q.append(z)
        if ok:out.add(b)
    return out
random.seed(1)
for n in(2,3,4):
    P,pos,dot,refl,cone=setup(n); cnt=0; bad=0
    if n<4: gen=(set(p for i,p in enumerate(P) if m>>i&1) for m in range(1<<len(P)))
    else: gen=(cl(random.sample(P,random.randint(1,8)),cone) for _ in range(400))
    seen=set()
    for K in gen:
        if cl(K,cone)!=K: continue
        C=frozenset(P)-K
        if C in seen: continue
        seen.add(C); cnt+=1
        X=cl(C,cone); 
        if Sform(C,n,P)!=X or pbr(C,P,pos,refl)!=X: bad+=1
    print("B%d: coclosed sets %d, S formula or pbr differs from closure: %d"%(n,cnt,bad))
