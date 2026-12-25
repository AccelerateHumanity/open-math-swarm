# Test: is every P^(m)-free family independent in Lambda^r V / Lambda^r U, U generic, codim U = r(m-1)?
import random,sys,itertools
from itertools import combinations
import numpy as np
p=2147483629 if False else 1000003
def det(M):
    M=[r[:] for r in M];n=len(M);d=1
    for i in range(n):
        k=next((k for k in range(i,n) if M[k][i]%p),None)
        if k is None:return 0
        if k!=i:M[i],M[k]=M[k],M[i];d=-d
        d=d*M[i][i]%p;inv=pow(M[i][i],-1,p)
        for k in range(i+1,n):
            f=M[k][i]*inv%p
            if f:M[k]=[(a-f*b)%p for a,b in zip(M[k],M[i])]
    return d%p
def rank(A):
    A=np.array(A,dtype=np.int64)%p;r=0
    for c in range(A.shape[1]):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0:continue
        k=r+nz[0];A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,p)%p
        f=A[r+1:,c].copy();A[r+1:]=(A[r+1:]-np.outer(f,A[r])%p)%p
        r+=1
        if r==A.shape[0]:break
    return r
def cliques(n,r,m,P):
    out=[]
    for A in combinations(range(n),r*m):
        es=[]
        for j in range(m):
            es.append(tuple(A[i*m+(j if P[i]=='+' else m-1-j)] for i in range(r)))
        out.append(es)
    return out
if __name__=="__main__":
    n,r,m,P,trials=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5])
    c=r*(m-1)
    S=list(combinations(range(n),r));idx={s:i for i,s in enumerate(S)}
    g=[[random.randrange(p) for _ in range(n)] for _ in range(n)]
    T=[t for t in S if t[0]<c]
    vec={s:[det([[g[a][b] for b in t] for a in s]) for t in T] for s in S}
    cl=[[idx[e] for e in C] for C in cliques(n,r,m,P)]
    inc=[[] for _ in S]
    for k,C in enumerate(cl):
        for e in C:inc[e].append(k)
    best=0
    from collections import Counter
    st=Counter()
    for _ in range(trials):
        o=list(range(len(S)));random.shuffle(o)
        if _%2: # biased start: exact by weights
            w=[random.random() for _ in range(n)];o.sort(key=lambda i:sum(w[x] for x in S[i])+random.random()*.3)
        cnt=[0]*len(cl);G=[]
        for e in o:
            if all(cnt[k]<m-1 for k in inc[e]):
                G.append(e)
                for k in inc[e]:cnt[k]+=1
        rk=rank([vec[S[e]] for e in G])
        st[(len(G),rk)]+=1
    print(n,r,m,P,"bound",len(T),sorted(st.items()), "ALL INDEP" if all(a==b for a,b in st) else "DEPENDENT FOUND")
