# independent check of F1-F4: class invariants = ranks of p(D)^k, p monic of degree<=n (irreducible)
import numpy as np, itertools, sys
rng=np.random.default_rng(5)
def rank(M,q):
    M=M.copy()%q;r=0;n=len(M)
    for c in range(n):
        p=[i for i in range(r,n) if M[i,c]]
        if not p: continue
        M[[r,p[0]]]=M[[p[0],r]]; M[r]=M[r]*pow(int(M[r,c]),-1,q)%q
        for i in range(n):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%q
        r+=1
    return r
def inv(M,q):
    n=len(M);A=np.hstack([M%q,np.eye(n,dtype=int)]);
    for c in range(n):
        p=[i for i in range(c,n) if A[i,c]]
        if not p: return None
        A[[c,p[0]]]=A[[p[0],c]];A[c]=A[c]*pow(int(A[c,c]),-1,q)%q
        for i in range(n):
            if i!=c and A[i,c]:A[i]=(A[i]-A[i,c]*A[c])%q
    return A[:,n:]
def det(M,q):
    n=len(M);s=0
    for p in itertools.permutations(range(n)):
        sg=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));t=sg
        for i in range(n):t*=int(M[i,p[i]])
        s+=t
    return s%q
def mul(a,b,q):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%q
    return tuple(r)
def irr(n,q):
    mon={d:[t+(1,) for t in itertools.product(range(q),repeat=d)] for d in range(1,n+1)}
    red={mul(a,b,q) for d in range(1,n) for e in range(1,n-d+1) for a in mon[d] for b in mon[e]}
    return [p for d in mon for p in mon[d] if p not in red and p!=(0,1)]
def ev(p,M,q):
    R=np.zeros_like(M)
    for c in reversed(p): R=(R@M+c*np.eye(len(M),dtype=int))%q
    return R
def parts(n,m=None):
    m=m or n
    if n==0: yield ();return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def comp(p,q):
    d=len(p)-1;M=np.zeros((d,d),int)
    for i in range(d-1):M[i+1,i]=1
    for i in range(d):M[i,d-1]=-p[i]%q
    return M
def reps(n,q):   # direct sums of companion(p^k)
    P=irr(n,q);out=[]
    def rec(i,left,bl):
        if left==0: out.append(bl);return
        if i==len(P):return
        d=len(P[i])-1
        for m in range(left//d+1):
            for pt in parts(m):
                b=[]
                for k in pt:
                    f=(1,)
                    for _ in range(k): f=mul(f,P[i],q)
                    b.append(comp(f,q))
                rec(i+1,left-m*d,bl+b)
    rec(0,n,[])
    R=[]
    for bl in out:
        M=np.zeros((n,n),int);o=0
        for b in bl:M[o:o+len(b),o:o+len(b)]=b;o+=len(b)
        R.append(M)
    return R
def free(M,q): return all(rank(M-x*np.eye(len(M),dtype=int),q)==len(M) for x in range(q))
def pool(n,q,d,N):
    L=[]
    while len(L)<N:
        B=rng.integers(0,q,(n,n))
        if free(B,q) and det(B,q)==d%q: L.append((B,inv(B,q)))
    return L
for n,q,sl,ds in [(3,2,0,[1]),(4,2,0,[1]),(5,2,0,[1]),(2,3,0,[1,-1]),(3,3,0,[1,-1]),(4,3,1,[1])]:
    R=[D for D in reps(n,q)]; tot=len(R)
    if sl:R=[D for D in R if det(D,q)==1]
    for d in ds:
        Bs=pool(n,q,d,1500);bad=[]
        for D in R:
            if not any(free(Bi@D%q,q) for B,Bi in Bs): bad.append(D.tolist())
        print(n,q,'det B',d,'classes',len(R),'of',tot,'bad',bad,flush=True)
