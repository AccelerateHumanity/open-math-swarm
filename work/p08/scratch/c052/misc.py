import numpy as np, itertools, collections, sys
# Conjecture 2: R - (1.5 sqrt(rk)+1-3sqrt2/2) on structured graphs
def marg(A):
    d=A.sum(1); R=(A/np.sqrt(np.outer(d,d))).sum()/2; r=np.linalg.matrix_rank(A); return R-(1.5*r**.5+1-1.5*2**.5),R,r
def join(a,H):
    k=len(H);A=np.ones((a+k,a+k))-np.eye(a+k);A[a:,a:]=H;return A
def disj(H,k):return np.kron(np.eye(k),H)
K=lambda m:np.ones((m,m))-np.eye(m)
P3=np.array([[0,1,0],[1,0,1],[0,1,0.]]);P4=np.diag(np.ones(3),1);P4=P4+P4.T
best=[]
for nm,H in [("K2",K(2)),("K3",K(3)),("P4",P4),("P3",P3),("K1",np.zeros((1,1)))]:
    for k in range(1,60):
        for a in range(1,9):
            best.append((marg(join(a,disj(H,k))),nm,k,a))
for k in range(1,30):   # coronas, spiders, clique with pendants on some
    for p in range(0,k+1):
        A=np.zeros((k+p,k+p));A[:k,:k]=K(k)
        for i in range(p):A[i,k+i]=A[k+i,i]=1
        if k+p>1:best.append((marg(A),"Kpend",k,p))
    A=np.zeros((2*k+1,2*k+1))
    for i in range(k):
        A[0,1+2*i]=A[1+2*i,0]=A[1+2*i,2+2*i]=A[2+2*i,1+2*i]=1
    best.append((marg(A),"spider",k,0))
best.sort(key=lambda t:t[0][0]);print("Conj2 smallest margins");[print(b) for b in best[:14]]
def av(p,pat):
    k=len(pat);n=len(p)
    o=sorted(range(4),key=lambda i:pat[i])
    for c in itertools.combinations(p,4):
        if c[o[0]]<c[o[1]]<c[o[2]]<c[o[3]]:return False
    return True
stats={"first":lambda p:p[0],"last":lambda p:p[-1],"LRmax":lambda p:tuple(sorted(x for i,x in enumerate(p) if x==max(p[:i+1]))),
"LRmin":lambda p:tuple(x for i,x in enumerate(p) if x==min(p[:i+1])),"RLmax":lambda p:tuple(x for i,x in enumerate(p) if x==max(p[i:])),
"RLmin":lambda p:tuple(x for i,x in enumerate(p) if x==min(p[i:])),
"Asctop":lambda p:tuple(sorted(b for a,b in zip(p,p[1:]) if a<b)),"Desbot":lambda p:tuple(sorted(b for a,b in zip(p,p[1:]) if a>b)),
"Peak":lambda p:tuple(sorted(p[i] for i in range(1,len(p)-1) if p[i-1]<p[i]>p[i+1])),"pos_n":lambda p:p.index(max(p)),"pos_1":lambda p:p.index(1),"none":lambda p:0}
N=int(sys.argv[1]);D=lambda p:tuple(sorted(a for a,b in zip(p,p[1:]) if a>b))
import functools
S={}
def grow(pat,N):
    L=[(1,)];out={1:L}
    for n in range(2,N+1):
        M=[]
        for p in L:
            for i in range(n):
                q=p[:i]+(n,)+p[i:]
                if av(q,pat):M.append(q)
        L=M;out[n]=L
    return out
for a,b in [((2,3,1,4),(3,1,2,4)),((2,4,3,1),(3,1,4,2)),((2,4,3,1),(3,2,4,1)),((2,4,3,1),(4,1,3,2))]:
    for x in (a,b):
        if x not in S:S[x]=grow(x,N)
    good=dict.fromkeys(stats,True)
    for n in range(1,N+1):
        for s,f in stats.items():
            if good[s] is True and collections.Counter((D(p),f(p)) for p in S[a][n])!=collections.Counter((D(p),f(p)) for p in S[b][n]):good[s]="fails n=%d"%n
    print(a,b,good)
