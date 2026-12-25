"""Independent check from the literal definitions of arXiv:2502.00777.
Elements are matrices of the geometric representation reduced mod p=10^6+... with sqrt2, sqrt5 in F_p
(p does not divide |W|, so reduction is faithful).  Length = BFS distance.
IP(w) = {u : u^2=1, u!=1, l(u)+l(u^-1 w)=l(w)}, A(w) = maximisers, prefix and suffix versions."""
import numpy as np
from collections import Counter
p=next(q for q in range(1000001,2000000,2) if q%5==1 and q%8==1 and all(q%d for d in range(3,1500,2)))
def sq(a): return next(x for x in range(p) if x*x%p==a)
s2,s5=sq(2),sq(5); inv2=(p+1)//2
c2={2:0,3:1,4:s2,5:(1+s5)*inv2%p}   # 2cos(pi/m) (some Galois conjugate, faithful as well)
def group(n,edges):
    m=[[1 if i==j else 2 for j in range(n)] for i in range(n)]
    for i,j,k in edges: m[i][j]=m[j][i]=k
    S=[]
    for i in range(n):
        A=np.eye(n,dtype=np.int64)
        for j in range(n): A[i,j]=(p-1) if i==j else c2[m[i][j]]
        S.append(A)
    for i in range(n):
        for j in range(n):
            X=S[i]@S[j]%p;Y=np.eye(n,dtype=np.int64);k=0
            while True:
                Y=Y@X%p;k+=1
                if (Y==np.eye(n)).all(): break
            assert k==m[i][j]
    E=np.eye(n,dtype=np.int64);idx={E.tobytes():0};L=[E];ln=[0];wd=[()]
    a=0
    while a<len(L):
        for i in range(n):
            X=L[a]@S[i]%p;b=X.tobytes()
            if b not in idx: idx[b]=len(L);L.append(X);ln.append(ln[a]+1);wd.append(wd[a]+(i,))
        a+=1
    return S,np.array(L),idx,np.array(ln),wd
def run(name,n,edges,order,suffix=False,words=()):
    S,L,idx,ln,wd=group(n,edges);N=len(L);assert N==order
    # right mult table by generators, then left mult by involution u: u*w from w's word
    R=np.array([[idx[(L[a]@s%p).tobytes()] for s in S] for a in range(N)])
    par=np.zeros(N,int);last=np.zeros(N,int)
    for a in range(1,N): last[a]=wd[a][-1]
    for a in range(1,N): par[a]=R[a,last[a]]
    invs=[a for a in range(1,N) if ((L[a]@L[a]%p)==np.eye(n)).all()]
    inv=np.zeros(N,int)
    for a in range(N):
        x=0
        for i in reversed(wd[a]): x=R[x,i]
        inv[a]=x
    best=np.zeros(N,int);cnt=np.zeros(N,int);anc=np.zeros(N,int);nxt=np.zeros(N,int)
    lv=[np.where(ln==d)[0] for d in range(ln.max()+1)]
    for u in invs:
        T=np.zeros(N,int);T[0]=u
        for v in lv[1:]: T[v]=R[T[par[v]],last[v]]
        if suffix: T=inv[T[inv]]          # w*u = (u*w^-1)^-1
        ok=ln[u]+ln[T]==ln
        up=ok&(ln[u]>best);eq=ok&(ln[u]==best)
        cnt[up]=1;cnt[eq]+=1;best[up]=ln[u];anc[up]=u;nxt[up]=T[up]
    il=np.zeros(N,int)
    for a in range(1,N): il[a]=il[nxt[a]]+1
    print(name,'suffix' if suffix else 'prefix','|W|',N,'rank',n,'|A(w)|!=1:',int((cnt[1:]!=1).sum()),'inv.length',sorted(Counter(il.tolist()).items()),flush=True)
    for w in words:
        x=0
        for i in w: x=R[x,i]
        dec=[];y=x
        while y: dec.append(wd[anc[y]]);y=nxt[y]
        print('  ',w,'length',ln[x],'decomposition',dec)
path=lambda n,sp={}:[(i,i+1,sp.get(i,3)) for i in range(n-1)]
run('A6',6,path(6),5040,words=[(5,2,1,0,3,4)]); run('A6',6,path(6),5040,True,words=[(5,2,1,0,3,4)])
for s in (False,True):
    run('H3',3,path(3,{1:5}),120,s,[(1,2,1,2,0,1,2)]);run('F4',4,path(4,{1:4}),1152,s,[(0,2,1,3,2,1,0)])
    run('H4',4,path(4,{0:5}),14400,s);run('E6',6,path(5)+[(2,5,3)],51840,s)
