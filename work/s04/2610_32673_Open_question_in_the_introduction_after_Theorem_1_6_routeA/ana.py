import sys,numpy as np
p=int(sys.argv[1]);lab=[];S=None
for f in sys.argv[2:]:
    for L in open(f):
        a=L.split()
        if a[0]=='N': pass
        elif a[0]=='B': lab.append(L[2:].strip())
        else:
            if S is None or True: 
                S=S or {}; k=tuple(map(int,a[:3]));S[k]=(S.get(k,0)+int(a[3]))%p
N=len(lab);T=np.zeros((N,N,N),dtype=np.int64)
for (k,i,j),v in (S or {}).items(): T[i,j,k]+=v;T[j,i,k]-=v
T%=p
def br(U,V): # rows
    X=np.tensordot(U,T,(1,0))%p      # u,j,k
    return (np.einsum('ujk,vj->uvk',X,V,optimize=True)%p).reshape(-1,N)
def rref(M):
    M=M[np.any(M,axis=1)]%p
    if len(M): M=np.unique(M,axis=0)
    r=0
    for c in range(N):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0];M[[r,i]]=M[[i,r]];M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        o=np.nonzero(M[:,c])[0];o=o[o!=r];M[o]=(M[o]-np.outer(M[o,c],M[r]))%p
        r+=1
        if r==len(M):break
    return M[:r]
rng=np.random.default_rng(1)
for _ in range(200):
    a,b,c=[rng.integers(0,p,(1,N)) for _ in range(3)]
    assert not ((br(a,br(b,c))+br(b,br(c,a))+br(c,br(a,b)))%p).any()
L=np.eye(N,dtype=np.int64);d=[N]
while len(L):
    L=rref(br(L,L));d.append(len(L))
    if d[-1]==d[-2]:break
L2=np.eye(N,dtype=np.int64);I=L2;e=[N]
while len(L2):
    L2=rref(br(I,L2));e.append(len(L2))
    if e[-1]==e[-2]:break
print("p",p,"derived",d,"SOLVABLE" if d[-1]==0 else "NOT SOLVABLE","lower central",e)
np.savez(sys.argv[2]+".npz",T=T,L=L,lab=np.array(lab))
