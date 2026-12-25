# Numerical test (GF(2)) of the two lemmas and of the theorem on random filtrations with vertices appearing over time.
import random, itertools, sys
from math import prod
def bars(n,m,K,kmax):
    """K(t,s): is simplex s in the complex at time t.  returns number of nonzero-length bars of reduced homology per degree"""
    ent={}
    for r in range(0,kmax+3):
        for s in itertools.combinations(range(n),r):
            for t in range(m):
                if K(t,s): ent[s]=t; break
    order=sorted(ent,key=lambda s:(ent[s],len(s),s)); idx={s:i for i,s in enumerate(order)}
    low={}; paired=set(); cnt=[0]*(kmax+1); pos=[]
    for i,s in enumerate(order):
        c=set(idx[s[:a]+s[a+1:]] for a in range(len(s)))
        while c and max(c) in low: c^=low[max(c)]
        if c:
            j=max(c); low[j]=c; paired.add(j)
            d=len(order[j])-1
            if 0<=d<=kmax and ent[order[j]]<ent[s]: cnt[d]+=1
        else: pos.append(i)
    for i in pos:
        d=len(order[i])-1
        if i not in paired and 0<=d<=kmax: cnt[d]+=1
    return cnt
INF=99
def cx(app,T):  # flag filtration from vertex times and edge times
    return lambda t,s: all(app[v]<=t for v in s) and all(T[a][b]<=t for a,b in itertools.combinations(s,2))
def turan(n,r):
    return prod(len(range(i,n,r))-1 for i in range(r)) if n>=r else 0
random.seed(1); best={}
for it in range(int(sys.argv[1])):
    n=random.randint(2,8); m=random.randint(1,14)
    app=[random.choice([0,0,random.randrange(m)]) for _ in range(n)]
    T=[[INF]*n for _ in range(n)]
    cls=[random.randrange(random.randint(1,n)) for _ in range(n)]
    for a,b in itertools.combinations(range(n),2):
        e=random.randrange(m) if random.random()<.8 else INF
        if cls[a]==cls[b]: e=max(e,random.randrange(m))
        T[a][b]=T[b][a]=INF if e==INF else max(e,app[a],app[b])
    u,v=0,1; T[u][v]=T[v][u]=INF
    def twin(a,b): # b becomes a twin of a
        A=app[:]; A[b]=A[a]; S=[r[:] for r in T]
        for w in range(n):
            if w not in(a,b): S[b][w]=S[w][b]=S[a][w]
        return A,S
    X=bars(n,m,cx(app,T),3); U=bars(n,m,cx(*twin(u,v)),3); W=bars(n,m,cx(*twin(v,u)),3)
    for k in range(4):
        assert X[k]<=max(U[k],W[k]),(app,T)
        assert X[k]<=turan(n,k+1),(app,T)
        best[n,k]=max(best.get((n,k),0),U[k],W[k],X[k])
print("ok",{q:(b,turan(q[0],q[1]+1)) for q,b in sorted(best.items())})
