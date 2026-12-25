# brute check of Theorem 5 steps: classes of S met by D_mu*C, via full enumeration of D_mu (all v,f), invariants = char poly up to cube-root scaling
import numpy as np, itertools
for q in (4,5,7,13):
    if q==4: continue
    R=[l for l in range(1,q) if pow(l,3,q)==1]; d=len(R); cubes=sorted({pow(a,3,q) for a in range(1,q)})
    V=np.array(list(itertools.product(range(q),repeat=3)))
    def D(mu):
        L=[]
        for f in V:
            nz=[i for i in range(3) if f[i]]
            if not nz or f[nz[0]]!=1: continue
            vs=V[((V@f)%q==(mu-1)%q)&V.any(1)]
            L.append((np.eye(3,dtype=int)+np.einsum('ni,j->nij',vs,f))%q)
        return np.concatenate(L)
    def cls(M):
        t=np.trace(M,axis1=1,axis2=2)%q
        e=sum(M[:,i,i]*M[:,j,j]-M[:,i,j]*M[:,j,i] for i,j in((0,1),(0,2),(1,2)))%q
        dt=(M[:,0,0]*(M[:,1,1]*M[:,2,2]-M[:,1,2]*M[:,2,1])-M[:,0,1]*(M[:,1,0]*M[:,2,2]-M[:,1,2]*M[:,2,0])+M[:,0,2]*(M[:,1,0]*M[:,2,1]-M[:,1,1]*M[:,2,0]))%q
        S=set(zip(t.tolist(),e.tolist(),dt.tolist()))
        # normalise det mod (F*)^3 scaling: canonical min over all scalings
        return S,{min((a*l%q,b*l*l%q,c*pow(l,3,q)%q) for l in range(1,q)) for a,b,c in S}
    Dm={m:D(m) for m in cubes}
    # nonregular C
    res={}
    for r in cubes:
        c=np.eye(3,dtype=int); c[0]=[r,1,0]
        sets={m:cls(c@Dm[m]%q)[1] for m in cubes}
        res[r]=(min(map(len,sets.values())),max((len(sets[a]&sets[b]) for a in cubes for b in cubes if a<b),default=0),min((len(sets[a]|sets[b]) for a in cubes for b in cubes if a<b),default=0))
    mn=min(x[0] for x in res.values()); print(q,d,'(ii) min classes',mn,'>= q/d',q/d,'max shared',max(x[1] for x in res.values()),'min union',min(x[2] for x in res.values()),'>=',2*q/d-d)
    # regular C: all companion matrices with cube det
    w=10**9
    for t in range(q):
        for e in range(q):
            for dd in cubes:
                c=np.array([[0,0,dd],[1,0,-e],[0,1,t]])%q
                for m in cubes[:2]:
                    S,K=cls(c@Dm[m]%q); assert len(S)>=q*q-1; w=min(w,len(K))
    print(q,'(i) min',w,'>=',(q*q-1)/3,'t0',(q-1)//d+1)
