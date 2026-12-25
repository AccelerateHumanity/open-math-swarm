# Numerical test of every step of the proof (Lemmas 1-3, Springer step) on small twisted types.
import numpy as np, itertools, sys
def cox(n,edges):
    M=np.full((n,n),2); np.fill_diagonal(M,1)
    for i,j,m in edges: M[i,j]=M[j,i]=m
    return M
A=lambda n:cox(n,[(i,i+1,3) for i in range(n-1)])
Dn=lambda n:cox(n,[(i,i+1,3) for i in range(n-2)]+[(n-3,n-1,3)])
types={ 'A2':(A(2),[0,1]),'2A2':(A(2),[1,0]),'2A3':(A(3),[2,1,0]),'2A4':(A(4),[3,2,1,0]),'2A5':(A(5),[4,3,2,1,0]),
 'A4':(A(4),[0,1,2,3]),'D4':(Dn(4),[0,1,2,3]),'2D4':(Dn(4),[0,1,3,2]),'3D4':(Dn(4),[2,1,3,0]),'2D5':(Dn(5),[0,1,2,4,3]),
 '2B2':(cox(2,[(0,1,4)]),[1,0]),'2G2':(cox(2,[(0,1,6)]),[1,0]),'2I5':(cox(2,[(0,1,5)]),[1,0]),'2F4':(cox(4,[(0,1,3),(1,2,4),(2,3,3)]),[3,2,1,0]),
 'H3':(cox(3,[(0,1,5),(1,2,3)]),[0,1,2]),'2A2xA2':(cox(4,[(0,1,3),(2,3,3)]),[2,3,0,1]),'4(A2xA2)':(cox(4,[(0,1,3),(2,3,3)]),[2,3,1,0])}
rng=np.random.default_rng(1)
def run(name):
    M,perm=types[name]; n=len(M)
    G=-np.cos(np.pi/M); L=np.linalg.cholesky(G)      # rows of L = unit simple roots, orthonormal coords
    S=[np.eye(n)-2*np.outer(L[i],L[i]) for i in range(n)]
    dl=np.linalg.solve(L,L[perm]).T                  # dl @ L[i] = L[perm[i]]
    assert np.allclose(dl@dl.T,np.eye(n))
    key=lambda X:tuple(np.round(X,5).ravel()+0.0)
    W={key(np.eye(n)):np.eye(n)}; fr=[np.eye(n)]
    while fr:
        nf=[]
        for w in fr:
            for s in S:
                x=w@s;k=key(x)
                if k not in W: W[k]=x; nf.append(x)
        fr=nf
    els=list(W.values())
    roots={}
    for w in els:
        for r in L: roots.setdefault(key(w@r),w@r)
    R=np.array(list(roots.values())); co=np.linalg.solve(L.T,R.T).T
    P=R[co.min(axis=1)>-1e-6]; N=len(P); rho=P.sum(0)
    ln=lambda x:int((P@(x@rho)<-1e-9).sum())
    # length of x in W<delta>: number of positive roots alpha with alpha(x rho)<0 (x rho in xC)
    out=[]
    for d in range(2,2*N+1):
        if 2*N%d: continue
        good=[]; sg=np.linalg.matrix_power(dl,d)
        for c in els:
            if ln(c)*d!=2*N: continue
            w=c@dl
            if not np.allclose(np.linalg.matrix_power(w,d),sg): continue
            if all(ln(np.linalg.matrix_power(w,i))==i*ln(c) for i in range(1,d//2+1)): good.append((c,w))
        if not good: continue
        m=1
        while not np.allclose(np.linalg.matrix_power(sg,m),np.eye(n)): m+=1
        pr=sum(np.linalg.matrix_power(sg,i) for i in range(m))/m
        z=np.exp(2j*np.pi/d); test=good if len(good)<40 else [good[i] for i in rng.choice(len(good),40,False)]
        worst=9
        for c,w in test:
            # random point of C fixed by sigma: positive combination of fundamental coweights
            fw=np.linalg.inv(L); p=pr@(fw@rng.uniform(.2,2,n)); assert (L@p>0).all()
            if d%2==0: p=p-np.linalg.matrix_power(w,d//2)@p; tau=w; K=d
            else: tau=-np.linalg.matrix_power(w.T,(d-1)//2); K=2*d
            assert (L@p>0).all()
            assert np.allclose(np.linalg.matrix_power(tau,K//2)@p,-p)
            nodes=[p]; 
            for _ in range(K): nodes.append(tau@nodes[-1])
            nodes=np.array(nodes); assert np.allclose(nodes[K],p); assert np.allclose(nodes[K//d],w@p)
            q=60; grid=np.concatenate([nodes[j]+(nodes[j+1]-nodes[j])*np.arange(q)[:,None]/q for j in range(K)])
            T=len(grid); H=T//2; f=grid@P.T
            for a in range(N):                          # Lemma 1: exactly one zero per half period
                g=f[:H+1,a]; g=np.sign(g[np.abs(g)>1e-9]); assert (g[1:]!=g[:-1]).sum()==1
            r=np.arange(H); ker=np.exp(-2j*np.pi*r/T)
            ext=np.concatenate([f,f])
            U=np.array([ext[t+1:t+H].sum(0)+0*ext[t] for t in range(T)])/T
            F=np.array([(ext[t:t+H]*ker[:,None]).sum(0) for t in range(T)])/T
            for s in (0,.1,.3,.5,.7,.9,1): worst=min(worst,np.abs((1-s)*(f-1j*U)+s*F).min())
            v=(grid[:H]*ker[:,None]).sum(0); assert np.allclose(w@v,z*v); assert np.abs(P@v).min()>1e-6
        # Springer: all w conjugate under W
        w0=good[0][1]; cl={key(g@w0@g.T) for g in els}; assert all(key(w) in cl for _,w in good)
        out.append((d,len(good),round(float(worst),4)))
    print(name,'|W|',len(els),'(d,#good,min|.|):',out,flush=True)
for t in (sys.argv[1:] or types): run(t)
