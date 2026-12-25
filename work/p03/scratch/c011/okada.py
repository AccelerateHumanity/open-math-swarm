# Conjecture 7.8 (Gram determinant) at random parameters mod a prime; module built from Okada's path model
import random,sys
from functools import lru_cache
p=(1<<61)-1; random.seed(5)
X=[0]+[random.randrange(2,p) for _ in range(20)]; Y=[0]+[random.randrange(2,p) for _ in range(20)]
inv=lambda a:pow(a,p-2,p)
rk=lambda w:sum(map(int,w))
@lru_cache(None)
def down(w):
    if w=='':return ()
    if w[0]=='1':return (w[1:],)
    v=w[1:]; return ('1'+v,)+tuple('2'+u for u in down(v))
@lru_cache(None)
def s(w):
    if w=='':return 1
    v=w[1:];n=rk(v)
    if w[0]=='2':return Y[n+1]*s(v)%p
    return (X[n+1]*s(v)-sum(s('2'+u) for u in down(v)))%p
def words(n):
    return [''] if n==0 else ['1'+w for w in words(n-1)]+(['2'+w for w in words(n-2)] if n>1 else [])
@lru_cache(None)
def chains(w): return ((w,),) if w=='' else tuple(c+(w,) for u in down(w) for c in chains(u))
def suf(a,b):
    k=0
    while k<min(len(a),len(b)) and a[-1-k]==b[-1-k]:k+=1
    return a[len(a)-k:]
def gam(a,b): return s(a)*inv(s(suf(a,b)))%p
def det(M):
    M=[r[:] for r in M];d=1;n=len(M)
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i];d=-d
        d=d*M[i][i]%p;q=inv(M[i][i])
        for j in range(i+1,n):
            f=M[j][i]*q%p
            if f:M[j]=[(a-f*b)%p for a,b in zip(M[j],M[i])]
    return d%p
def run(w):
    N=rk(w);C=chains(w);ix={c:i for i,c in enumerate(C)};d=len(C)
    op=[None]*N
    for k in range(1,N):
        L=[]
        for c in C:
            r=[]
            if c[k+1]=='2'+c[k-1]:
                for u in set(['1'+c[k-1]]+['2'+t for t in down(c[k-1])]):
                    r.append((ix[c[:k]+(u,)+c[k+1:]],s(u)*inv(s(c[k-1]))%p))
            L.append(r)
        op[k]=L
    def act(k,v):
        o=[0]*d
        for i,a in enumerate(v):
            if a:
                for j,b in op[k][i]:o[j]=(o[j]+a*b)%p
        return tuple(o)
    # e_S: 2 occupying ranks r+1,r+2 <-> E_{r+1}
    es=[];r=0
    for ch in reversed(w):
        if ch=='2':es.append(r+1)
        r+=int(ch)
    v=tuple(random.randrange(p) for _ in range(d))
    for k in es:v=act(k,v)
    assert any(v)
    def line(v):
        q=inv(next(a for a in v if a));return tuple(a*q%p for a in v)
    basis=[(v,())];seen={line(v)};fr=basis[:]
    while fr:
        nf=[]
        for u,D in fr:
            for k in range(1,N):
                z=act(k,u)
                if any(z) and line(z) not in seen:
                    seen.add(line(z));nf.append((z,(k,)+D))
        basis+=nf;fr=nf
        if len(basis)>d:return 'too many',len(basis),d
    if len(basis)!=d:return 'few',len(basis),d
    piv=next(i for i,a in enumerate(v) if a);q=inv(v[piv]);G=[]
    for _,D in basis:
        row=[]
        for u,_ in basis:
            z=u
            for k in D:z=act(k,z)
            for k in es:z=act(k,z)
            row.append(z[piv]*q%p)
        G.append(row)
    rhs=1
    for c in C:
        for a,b in zip(c,c[1:]):rhs=rhs*gam(a,b)%p
    dt=det(G);return dt==rhs, (dt+rhs)%p==0,d
for N in range(1,int(sys.argv[1])+1):
    print(N,[(w,)+tuple(run(w)) for w in words(N)],flush=True)
