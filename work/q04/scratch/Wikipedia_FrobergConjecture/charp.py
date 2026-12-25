# Random-forms test of Froberg's conjecture over GF(p^k), small characteristic.
import numpy as np, itertools, random, sys
from math import comb
def make_field(p,k,poly):  # poly: list of coeffs of monic irreducible of degree k (low->high, length k)
    q=p**k
    # elements as ints base p; find primitive element by brute force
    def mul(a,b):
        A=[(a//p**i)%p for i in range(k)]; B=[(b//p**i)%p for i in range(k)]
        C=[0]*(2*k-1)
        for i in range(k):
            for j in range(k): C[i+j]=(C[i+j]+A[i]*B[j])%p
        for d in range(2*k-2,k-1,-1):
            c=C[d]; C[d]=0
            for i in range(k): C[d-k+i]=(C[d-k+i]-c*poly[i])%p
        return sum(C[i]*p**i for i in range(k))
    M=np.zeros((q,q),dtype=np.int32)
    for a in range(q):
        for b in range(q): M[a,b]=mul(a,b)
    # addition table
    Ad=np.zeros((q,q),dtype=np.int32)
    for a in range(q):
        A=[(a//p**i)%p for i in range(k)]
        for b in range(q):
            B=[(b//p**i)%p for i in range(k)]
            Ad[a,b]=sum(((A[i]+B[i])%p)*p**i for i in range(k))
    neg=np.array([sum(((-((a//p**i)%p))%p)*p**i for i in range(k)) for a in range(q)],dtype=np.int32)
    inv=np.zeros(q,dtype=np.int32)
    for a in range(1,q): inv[a]=int(np.where(M[a]==1)[0][0])
    return q,M,Ad,neg,inv
def rank(Mat,F):
    q,M,Ad,neg,inv=F
    A=Mat.copy(); r=0; rows,cols=A.shape
    for c in range(cols):
        piv=None
        for i in range(r,rows):
            if A[i,c]: piv=i;break
        if piv is None: continue
        A[[r,piv]]=A[[piv,r]]
        A[r]=M[inv[A[r,c]]][A[r]]
        f=A[:,c].copy(); f[r]=0
        nz=np.nonzero(f)[0]
        if len(nz):
            sub=M[neg[f[nz]][:,None],A[r][None,:]]
            A[nz]=Ad[A[nz],sub]
        r+=1
        if r==rows: break
    return r
def monos(n,d): return [m for m in itertools.product(range(d+1),repeat=n) if sum(m)==d]
def froberg(n,ds,T):
    c=[0]*(T+1); c[0]=1
    ser=[comb(n+t-1,t) for t in range(T+1)]
    for d in ds:
        ser=[ser[t]-(ser[t-d] if t>=d else 0) for t in range(T+1)]
    out=[];ok=True
    for t in range(T+1):
        if ser[t]<=0: ok=False
        out.append(ser[t] if ok else 0)
    return out
def test(n,ds,T,F):
    q=F[0]
    fs=[{m:random.randrange(q) for m in monos(n,d)} for d in ds]
    res=[]
    for t in range(T+1):
        mt=monos(n,t); idx={m:i for i,m in enumerate(mt)}
        rows=[]
        for f,d in zip(fs,ds):
            if t<d: continue
            for u in monos(n,t-d):
                row=np.zeros(len(mt),dtype=np.int32)
                for m,c in f.items(): row[idx[tuple(a+b for a,b in zip(m,u))]]=c
                rows.append(row)
        rk=rank(np.array(rows),F) if rows else 0
        res.append(len(mt)-rk)
    return res
fields={2:(2,8,[1,0,1,1,1,0,0,0]),3:(3,5,[1,2,0,0,0])}  # x^8+x^4+x^3+x^2+1 ; x^5+2x+1
random.seed(1)
for p in [2,3]:
    pp,k,poly=fields[p]; F=make_field(pp,k,poly)
    # sanity: field? check inv exists
    for n in [3,4]:
        for r in range(n+1,n+4):
            for ds in itertools.combinations_with_replacement(range(1,5 if n==3 else 4),r):
                if all(d==1 for d in ds): continue
                T=sum(ds)+2
                if comb(n+T-1,T)>400: T=max(t for t in range(T+1) if comb(n+t-1,t)<=400)
                exp=froberg(n,ds,T)
                got=[test(n,ds,T,F) for _ in range(2)]
                bad=[g for g in got if g!=exp]
                if len(bad)==2: print("FAIL?",p,n,ds,exp,got,flush=True)
        print("done",p,n,flush=True)
