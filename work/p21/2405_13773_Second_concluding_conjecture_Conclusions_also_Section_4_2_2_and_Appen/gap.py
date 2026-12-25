# For points on stdin: metric-optimality over P_BCR (dual certificate) and largest integrality gap (cutting planes on Steiner trees).
import sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack,csr_matrix
def steiner(n,t,C):
    # Dreyfus-Wagner on metric C; returns cost and edge list
    full=(1<<t)-1;INF=1e18;D=[[INF]*n for _ in range(full+1)];B=[[None]*n for _ in range(full+1)]
    for s in range(1,full+1):
        if s&(s-1)==0:
            k=s.bit_length()-1
            for v in range(n): D[s][v]=C[k][v];B[s][v]=('e',k)
            continue
        M=[INF]*n;Bm=[None]*n
        for v in range(n):
            a=(s-1)&s
            while a:
                if a<s^a: break
                x=D[a][v]+D[s^a][v]
                if x<M[v]-1e-12: M[v]=x;Bm[v]=a
                a=(a-1)&s
        for v in range(n):
            u=min(range(n),key=lambda u:M[u]+C[u][v]);D[s][v]=M[u]+C[u][v];B[s][v]=('m',u,Bm[u])
    es=set()
    def go(s,v):
        b=B[s][v]
        if b[0]=='e':
            if b[1]!=v: es.add((min(b[1],v),max(b[1],v)))
        else:
            if b[1]!=v: es.add((min(b[1],v),max(b[1],v)))
            go(b[2],b[1]);go(s^b[2],b[1])
    go(full,0);return D[full][0],es
def build(n,t,S):
    T=(1<<t)-1;E={e:i for i,e in enumerate(itertools.combinations(range(n),2))};m=len(E);ei=lambda i,j:E[min(i,j),max(i,j)]
    tight=[W for W in range(2,1<<n,2) if W&T and sum((W>>v&1) and not W>>u&1 for u,v in S)==2]
    N=m+len(tight);A=[];Q=[]
    for i,j in E:
        for k in range(n):
            if k not in(i,j):
                r=np.zeros(N);r[ei(i,j)]=1;r[ei(i,k)]-=1;r[ei(k,j)]-=1;A.append(r)
    SS=set(S)
    for i in range(n):
        for j in range(1,n):
            if i!=j:
                r=np.zeros(N);r[ei(i,j)]=-1
                for k,W in enumerate(tight):
                    if W>>j&1 and not W>>i&1:r[m+k]=1
                (Q if (i,j) in SS else A).append(r)
    return E,ei,tight,np.array(A),np.array(Q)
def gap(n,t,S):
    E,ei,tight,A,Q=build(n,t,S);m=len(E);N=A.shape[1];obj=np.zeros(N)
    for u,v in S: obj[ei(u,v)]+=.5
    cuts=[]
    for it in range(400):
        AA=np.vstack([A]+cuts) if cuts else A;b=np.r_[np.zeros(len(A)),-np.ones(len(cuts))]
        if not cuts: b=np.zeros(len(A));AA=np.vstack([A,-np.r_[np.ones(m),np.zeros(N-m)]]);b=np.r_[b,-1]
        r=linprog(obj,A_ub=csr_matrix(AA),b_ub=b,A_eq=csr_matrix(Q),b_eq=np.zeros(len(Q)),method='highs')
        if r.status: return None
        C=[[0 if i==j else r.x[ei(i,j)] for j in range(n)] for i in range(n)];v,es=steiner(n,t,C)
        if cuts and v>1-1e-7: return 1/r.fun
        row=np.zeros(N)
        for e in es: row[E[e]]=-1
        cuts.append(row[None])
if __name__=="__main__":
    for L in sys.stdin:
        h,b=L.split(':');n,t=map(int,h.split());S=[tuple(map(int,a.split(',')))for a in b.split()]
        print(gap(n,t,S),L.strip(),flush=True)
