# test second half (G2): H={d>=k}, a=|H|<k ; topk(L2) <= sum_H(d+1)+2e_LL+(k-a)+sum_{top k-a in rest} d
# L2 = L_HH(+edges, -nonedges) + L_HL + 2 L_LL ; variant c: H completed
import numpy as np, random, sys
rng=np.random.default_rng(int(sys.argv[1])); 
def test(A,k):
    n=len(A); d=A.sum(0); h=d>=k; a=h.sum()
    if a>=k: return None
    W=A*1.0
    ll=np.outer(~h,~h); hh=np.outer(h,h)
    W[ll]*=2
    res=[]
    base=d[h].sum()+a+A[ll].sum()+(k-a)+np.sort(d[~h])[::-1][:k-a].sum()
    for v in (0,1):
        U=W.copy()
        if v==0: U[hh]=2*A[hh]-1; b=base
        else: U[hh]=1; b=base+ (a*(a-1)-A[hh].sum())
        np.fill_diagonal(U,0)
        L=np.diag(U.sum(0))-U
        res.append(b-np.linalg.eigvalsh(L)[::-1][:k].sum())
    d2=np.sort(d)[::-1]
    L=np.diag(d)-A
    res.append(d.sum()/2+k/2+np.minimum(d2[:k],k).sum()/2-np.linalg.eigvalsh(L*1.0)[::-1][:k].sum())
    return res
def rnd(n):
    t=rng.integers(4)
    if t==0: p=rng.random(); M=rng.random((n,n))<p
    elif t==1:
        w=rng.random(n)**rng.choice([1,2,4]); M=rng.random((n,n))<np.outer(w,w)*rng.choice([1,2,5])
    else:
        b=rng.integers(0,rng.integers(2,5),n); Q=rng.random((5,5))
        if t==3: Q=(Q>.5)*1.0
        Q=np.triu(Q)+np.triu(Q,1).T
        M=rng.random((n,n))<Q[np.ix_(b,b)]
    M=np.triu(M,1); return (M|M.T).astype(int)
mn=[9,9,9]
import time; T=time.time(); c=0
while time.time()-T<float(sys.argv[2]):
    n=int(rng.integers(3,15)); A=rnd(n)
    for k in range(1,n):
        r=test(A,k)
        if r is None: continue
        c+=1
        for i in range(3):
            if r[i]<mn[i]-1e-6: mn[i]=r[i]; print(i,r[i],'n',n,'k',k,'deg',sorted(A.sum(0))[::-1],A.tolist() if n<8 else '',flush=True)
        if r[0]<-1e-6 : # climb edges flips worst
            pass
print(c,mn)
