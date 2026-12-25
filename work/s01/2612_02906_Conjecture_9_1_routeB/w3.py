# exact c(W_m, S^lambda), m=3: rank of Seminormal/orthogonal rep of F(g)=<g e_p,e_p><g e_q,e_q>
import numpy as np, itertools, sys
from kron import parts, G
m=int(sys.argv[1]); N=m*(m+1)//2
def Nn(k): return k*(k+1)//2
p={};q={}
for i in range(1,m+1):
    for j in range(1,m+2-i): p[(i,j)]=Nn(m-i)+j-1; q[(i,j)]=Nn(m-i)+m+1-i-j
def cols(t): return [[t[(i,j)] for i in range(1,m+2-j)] for j in range(1,m+1)]
def row(t):
    r=[0]*N
    for (i,j),x in t.items(): r[x]=i
    return tuple(r)
def sgn(pp): 
    s=1;pp=list(pp)
    for i in range(len(pp)):
        while pp[i]!=i: j=pp[i];pp[i],pp[j]=pp[j],pp[i];s=-s
    return s
def poly(t):  # dict tabloid(row function)->coef
    r=row(t); out={}
    cs=cols(t)
    for ch in itertools.product(*[list(itertools.permutations(range(len(c)))) for c in cs]):
        rr=[0]*N; s=1
        for c,h in zip(cs,ch):
            s*=sgn(h)
            for a,b in enumerate(h): rr[c[b]]=r[c[a]]
        out[tuple(rr)]=s
    return out
ep,eq=poly(p),poly(q)
# orthogonal form
def syt(lam):
    if sum(lam)==0: return [()]
    o=[]
    for i in range(len(lam)):
        if lam[i]>(lam[i+1] if i+1<len(lam) else 0):
            l=list(lam);l[i]-=1
            o+= [t+(i,) for t in syt(tuple(l))]
    return o
def gens(lam):
    T=syt(lam);ix={t:i for i,t in enumerate(T)};L=[]
    def content(t,k): return sum(1 for a in t[:k] if a==t[k])-t[k]
    for k in range(N-1):
        M=np.zeros((len(T),)*2)
        for t,i in ix.items():
            d=content(t,k+1)-content(t,k); M[i,i]=1/d
            u=list(t);u[k],u[k+1]=u[k+1],u[k];u=tuple(u)
            if u in ix and u!=t: M[ix[u],i]=np.sqrt(1-1/d**2)
        L.append(M)
    return L
# F(g)
perms=list(itertools.permutations(range(N)))
F={}
def coef(e,g):
    s=0
    for r,c in e.items():
        rr=[0]*N
        for x in range(N): rr[g[x]]=r[x]
        s+=c*e.get(tuple(rr),0)
    return s
for g in perms:
    a=coef(ep,g)
    if a:
        b=coef(eq,g)
        if b: F[g]=a*b
print(len(F))
def word(g): # reduced word: g = s_{k1} s_{k2}...
    g=list(g);w=[]
    done=False
    while not done:
        done=True
        for i in range(N-1):
            if g[i]>g[i+1]: g[i],g[i+1]=g[i+1],g[i];w.append(i);done=False
    return w[::-1]
g_,f_=G(m)
for lam in parts(N):
    L=gens(lam);d=L[0].shape[0];M=np.zeros((d,d))
    for g,c in F.items():
        X=np.eye(d)
        for k in word(g): X=X@L[k]
        M+=c*X
    print(lam,'w',np.linalg.matrix_rank(M,tol=1e-6),'g',g_[lam],'f',f_[lam])
