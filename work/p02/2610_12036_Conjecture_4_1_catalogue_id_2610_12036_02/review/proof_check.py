"""Independent recheck (own code; standard rigidity matrix rows p_i-p_j, prime 2^31-1).
A nonzero minor mod p at one point proves generic independence in characteristic 0."""
import itertools, random
import numpy as np
P=2**31-1; rnd=random.Random(20261225)
def left_null(rows):            # basis of {c : c*R=0} mod P
    R=np.array(rows,dtype=np.int64)%P; m,k=R.shape
    A=np.concatenate([R,np.eye(m,dtype=np.int64)],1); r=0
    for c in range(k):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        q=r+nz[0]
        if q!=r: A[[r,q]]=A[[q,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        f=A[r+1:,c].copy()
        A[r+1:]=(A[r+1:]-f[:,None]*A[r][None,:]%P)%P
        r+=1
        if r==m: break
    return A[r:,k:]
def rows(edges,n,d,p):
    out=[]
    for i,j in edges:
        v=[0]*(d*n)
        for k in range(d): v[d*i+k]=(p[i][k]-p[j][k])%P; v[d*j+k]=(p[j][k]-p[i][k])%P
        out.append(v)
    return out
E_=lambda a,b:(min(a,b),max(a,b))
def G(s):
    N=2*s;A,B=N,N+1
    e={E_(i,i+1) for i in range(N-1)}
    e|={E_(A,i) for i in range(N) if i%2==0 or i==N-1}|{E_(B,i) for i in range(N) if i%2==1 or i==0}
    return e
def cone(g,n0,k): return set(g)|{E_(i,j) for j in range(n0,n0+k) for i in range(j)}
def nb(e,x): return {a+b-x for a,b in e if x in(a,b)}
def twin(e,v,w): return {f for f in e if w not in f}|{E_(w,y) for y in nb(e,v)}
def degs(e,n): return sorted(len(nb(e,x)) for x in range(n))
def induced(e,n):
    adj=[0]*n
    for a,b in e: adj[a]|=1<<b; adj[b]|=1<<a
    c=[0]*(1<<n)
    for Y in range(1,1<<n):
        l=(Y&-Y).bit_length()-1; Z=Y&(Y-1); c[Y]=c[Z]+bin(adj[l]&Z).count('1')
    return c
for s in range(4,9):            # Lemma 3 and sparsity of T0, all vertex sets
    n=2*s+2; g=G(s); assert len(g)==4*s+1
    c=induced(g,n); t=induced(twin(g,1,4),n)
    for Y in range(1<<n):
        k=bin(Y).count('1')
        if 4<=k<n: assert c[Y]<=2*k-4
        if k>=2: assert t[Y]<=2*k-3
print("counts ok for s=4..8",flush=True)
for d in range(2,7):            # exchanges and twin directly in R_d
    for s in range(4,8 if d<4 else 6):
        n0=2*s+2;n=d+2*s;e=cone(G(s),n0,d-2); assert len(e)==d*n-d*(d+1)//2
        D=degs(e,n); assert all(b-a!=1 for a in D for b in D)
        p=[[rnd.randrange(P) for _ in range(d)] for _ in range(n)]
        L=sorted(e); assert len(left_null(rows(L,n,d,p)))==0
        non=[g for g in itertools.combinations(range(n),2) if g not in e]
        for g in non:           # E+g has a single stress, nonzero on every edge <=> all E-f+g independent
            K=left_null(rows(L+[g],n,d,p)); assert K.shape[0]==1 and (K[0]!=0).all()
            for f in L[:]:
                assert degs((e-{f})|{g},n)!=D
        T=twin(e,1,4); assert len(left_null(rows(sorted(T),n,d,p)))==0 and degs(T,n)!=D
        assert 4 not in nb(e,1) and len(nb(e,4))==d+1
        print("d",d,"s",s,"n",n,"ok",len(non),"non-edges; |T| =",len(T),"rank",len(L),flush=True)
# sanity test of the obstruction lemma in the genuine family R_d: random circuits D
cnt=0
for d in (2,3):
    for _ in range(400):
        n=rnd.randrange(d+3,d+8)
        p=[[rnd.randrange(P) for _ in range(d)] for _ in range(n+1)]
        al=list(itertools.combinations(range(n),2)); rnd.shuffle(al)
        cur=[]
        for f in al:
            K=left_null(rows(cur+[f],n+1,d,p))
            if len(K): D={x for x,c in zip(cur+[f],K[0]) if c}; break
            cur.append(f)
        V=sorted({x for f in D for x in f})
        for v in V:
            for w in V:
                if v!=w and E_(v,w) not in D and len(nb(D,w))==d+1:
                    Dp={f for f in D if w not in f}|{E_(n,y) for y in nb(D,v)}
                    assert len(left_null(rows(sorted(Dp),n+1,d,p)))>0; cnt+=1
print("obstruction lemma tested on",cnt,"(circuit,v,w) triples in R_2,R_3: ok")
