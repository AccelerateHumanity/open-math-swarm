# min sum t_i : simplex with 2n vertices, n affine functions F (rows in [0,1], hitting 0 and 1),
# covered by planks |f_i - c_i| <= t_i/2.  Covering <=> for every sign vector s there is a weight
# vector l_s in the simplex with sum_i l_si (s_i (F_ik - c_i) - t_i/2) <= 0 at every vertex k.
import numpy as np, sys, itertools, time
from scipy.optimize import minimize
n=int(sys.argv[1]); T=float(sys.argv[2]); seed=int(sys.argv[3])
rng=np.random.default_rng(seed)
N=2*n; S=np.array(list(itertools.product([1,-1],repeat=n)),float); m=len(S)
mask=np.ones((n,N),bool)
for i in range(n): mask[i,2*i]=mask[i,2*i+1]=False
base=np.zeros((n,N))
for i in range(n): base[i,2*i+1]=1
idx=np.argwhere(mask); nf=len(idx); nv=nf+2*n+m*n
def unpack(x):
    F=base.copy(); F[mask]=x[:nf]
    return F,x[nf:nf+n],x[nf+n:nf+2*n],x[nf+2*n:].reshape(m,n)
def con(x):
    F,c,t,L=unpack(x)
    G=S[:,:,None]*(F-c[:,None])[None]-t[None,:,None]/2
    return -(L[:,:,None]*G).sum(1).ravel()
pos=-np.ones((n,N),int)
for q,(i,k) in enumerate(idx): pos[i,k]=q
sI,kI=np.meshgrid(np.arange(m),np.arange(N),indexing='ij')
def jac(x):
    F,c,t,L=unpack(x)
    G=S[:,:,None]*(F-c[:,None])[None]-t[None,:,None]/2
    J=np.zeros((m,N,nv))
    for i in range(n):
        for k in range(N):
            if pos[i,k]>=0: J[:,k,pos[i,k]]-=L[:,i]*S[:,i]
        J[:,:,nf+i]+=(L[:,i]*S[:,i])[:,None]
        J[:,:,nf+n+i]+=(L[:,i]/2)[:,None]
        J[sI,kI,nf+2*n+sI*n+i]-=G[:,i,:]
    return J.reshape(m*N,nv)
Aeq=np.zeros((m,nv))
for s in range(m): Aeq[s,nf+2*n+s*n:nf+2*n+(s+1)*n]=1
g=np.zeros(nv); g[nf+n:nf+2*n]=1
cons=[dict(type='ineq',fun=con,jac=jac),dict(type='eq',fun=lambda x:Aeq@x-1,jac=lambda x:Aeq)]
t0=time.time(); vals=[]; best=9
while time.time()-t0<T:
    F0=rng.beta(*( [(1,1),(.3,.3),(.2,.6),(3,3)][rng.integers(4)]),size=nf)
    x=np.concatenate([F0,rng.uniform(.2,.8,n),rng.dirichlet(np.ones(n)),rng.dirichlet(np.ones(n)*rng.choice([.3,1,5]),size=m).ravel()])
    r=minimize(lambda x:x[nf+n:nf+2*n].sum(),x,jac=lambda x:g,constraints=cons,bounds=[(0,1)]*nv,method='SLSQP',options=dict(maxiter=400,ftol=1e-11))
    viol=max(0,-con(r.x).min())
    if viol<1e-7:
        vals.append(r.fun)
        if r.fun<best:
            best=r.fun; np.save(sys.argv[4]+f'/best_{n}_{seed}.npy',r.x)
v=np.array(vals); print(n,seed,'ok runs',len(v),'min',v.min(),'n<1-1e-6:',(v<1-1e-6).sum(),'near1:',(abs(v-1)<1e-5).sum(),'quant',np.quantile(v,[.1,.5,.9]))
