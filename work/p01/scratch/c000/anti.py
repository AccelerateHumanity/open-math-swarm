# refine d(C,tetrahedron) by sequential LP: variables = vertices of T (in C) and lambda; many random starts
import numpy as np, sys
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
def setup(V):
    h=ConvexHull(V); return np.unique(np.round(h.equations,10),axis=0)
def ratio(T,V):
    M=np.vstack([T.T,np.ones(len(T))]); L=np.linalg.inv(M)@np.vstack([V.T,np.ones(len(V))])
    return 1+(-L).max(axis=1).sum(),L,np.linalg.inv(M)
def slp(V,H,T,it=60):
    n=V.shape[1]; r,L,W=ratio(T,V); tr=.3
    for _ in range(it):
        # vars dT (n+1,n), s (n+1). lambda_j(x) changes by -sum_i lambda_i(x) W[j,:n].dT_i
        N=(n+1)*n; A=[];b=[]
        for j in range(n+1):
            for v in range(len(V)):
                row=np.zeros(N+n+1)
                for i in range(n+1): row[i*n:i*n+n]=L[i,v]*W[j,:n]
                row[N+j]=-1; A.append(row); b.append(L[j,v])
        for i in range(n+1):
            for h in H:
                row=np.zeros(N+n+1); row[i*n:i*n+n]=h[:n]; A.append(row); b.append(max(0,-h[n]-h[:n]@T[i]))
        res=linprog(np.r_[np.zeros(N),np.ones(n+1)],A_ub=np.array(A),b_ub=b,bounds=[(-tr,tr)]*N+[(None,None)]*(n+1),method='highs')
        if res.status!=0: break
        T2=T+res.x[:N].reshape(n+1,n)
        try: r2,L2,W2=ratio(T2,V)
        except np.linalg.LinAlgError: r2=1e9
        if r2<r-1e-11: 
            g=r-r2; T,r,L,W=T2,r2,L2,W2; tr*=1.5
            if g<1e-10: break
        else:
            tr*=.3
            if tr<1e-8: break
    return r,T
def dist(V,starts=60,seed=0):
    V=np.asarray(V,float); V=V-V.mean(0); H=setup(V); rg=np.random.default_rng(seed); n=V.shape[1]; best=(1e9,None); allr=[]
    for _ in range(starts):
        c=[]
        for _ in range(40):
            T=rg.dirichlet(np.full(len(V),.25),n+1)@V
            if abs(np.linalg.det(np.c_[T,np.ones(n+1)]))>1e-3: c.append((ratio(T,V)[0],T))
        r=slp(V,H,min(c,key=lambda t:t[0])[1]); allr.append(r[0])
        if r[0]<best[0]: best=r
    return best[0],best[1],np.sort(allr)
def anti(r,tw=np.pi/4,k=4):
    a=2*np.pi*np.arange(k)/k; return np.r_[np.c_[np.cos(a),np.sin(a),0*a],np.c_[r*np.cos(a+tw),r*np.sin(a+tw),0*a+1]]
if __name__=='__main__':
    print('cube',dist([(a,b,c) for a in(1,-1) for b in(1,-1) for c in(1,-1)],20)[0])
    f=[(0.9813,-0.0106,-0.0043),(0.0100,0.9832,-0.0212),(-0.9466,-0.0344,-0.0093),(-0.0101,-1.0471,-0.0202),(0.7203,0.7407,0.9875),(-0.6111,0.7359,1.0001),(-0.6911,-0.7130,0.9821),(0.6408,-0.7458,0.9991)]
    d=dist(f,150); print('found',d[0],d[2][:8],flush=True)
    for r in (.7,.8,.9,.95,1,1.0): print('anti4 r',r,dist(anti(r),60)[0],flush=True)
    for tw in (.6,.5,.4,.3): print('twist',tw,dist(anti(1,tw),60)[0],flush=True)
