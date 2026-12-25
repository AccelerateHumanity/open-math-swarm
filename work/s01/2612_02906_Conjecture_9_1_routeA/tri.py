import random,itertools,sys
import numpy as np
p=2**31-1
def rank(M):
    M=np.array(M,dtype=object)%p if False else np.array(M,dtype=np.int64)%p
    r=0;R,C=M.shape
    for c in range(C):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        f=M[r+1:,c].copy(); idx=np.nonzero(f)[0]
        if len(idx): M[r+1+idx]=(M[r+1+idx]-(f[idx,None]*M[r][None,:])%p)%p
        r+=1
        if r==R: break
    return r
def tri(u,v):  # lists of sets; exists orders so that c_a meets d_b only if a<=b
    n=len(u); E=[[bool(a&b) for b in v] for a in u]
    # unique perfect matching / peel: find d meeting only one remaining c (d_1 inside c_1)
    U=set(range(n));V=set(range(n))
    while V:
        for b in V:
            s=[a for a in U if E[a][b]]
            if len(s)<=1:
                a=s[0] if s else next(iter(U)); U.discard(a);V.discard(b);break
        else: return False
    return True
def ev(cols,pt):
    r=1
    for d in cols:
        d=sorted(d)
        for i in range(len(d)):
            for j in range(i): r=r*(pt[d[i]]-pt[d[j]])%p
    return r
def rnd(n):
    N=n*(n+1)//2;l=list(range(N));random.shuffle(l);o=[]
    for k in range(n,0,-1): o.append(frozenset(l[:k]));l=l[k:]
    return o
dims={2:2,3:16,4:768}
for n in (2,3,4):
    N=n*(n+1)//2; dim=dims[n]
    u=[];s=0
    for k in range(n,0,-1): u.append(frozenset(range(s,s+k)));s+=k
    vs=set();tries=0
    while len(vs)<dim*2 and tries<(3000 if n<4 else 400000):
        v=rnd(n);tries+=1
        if tri(u,v): vs.add(tuple(v))
    pts=[[random.randrange(p) for _ in range(N)] for _ in range(dim+10)]
    print(n,'tri v found',len(vs),'of',tries,'rank',rank([[ev(v,q) for q in pts] for v in vs]),'dim',dim,flush=True)
