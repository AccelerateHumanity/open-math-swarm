# search: f(u,t) even in t on unit disc, f = a*(-log(1-u^2-t^2)) + poly(u,t^2), SC with constant 1.
# maximise third derivative of F(u,v)=f(u,|v|) at (0,t0) in direction s*(1,kt,k) with second derivative fixed = 1
import numpy as np, sys
from scipy.optimize import linprog
deg=int(sys.argv[1]) if len(sys.argv)>1 else 8
def mono(i,j,u,t):
    # derivatives of u^i t^j : uu ut tt uuu uut utt ttt, t, tu
    def d(n,k,x):
        if k>n: return np.zeros_like(x)
        c=1.
        for a in range(k): c*=n-a
        return c*x**(n-k)
    return [d(i,a,u)*d(j,b,t) for a,b in ((2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3),(0,1),(1,1))]
def lg(u,t):
    w=1-u*u-t*t
    return [2/w+4*u*u/w**2,4*u*t/w**2,2/w+4*t*t/w**2,
      12*u/w**2+16*u**3/w**3, 4*t/w**2+16*u*u*t/w**3, 4*u/w**2+16*u*t*t/w**3, 12*t/w**2+16*t**3/w**3, 2*t/w, 4*u*t/w**2]
B=[(i,j) for i in range(deg+1) for j in range(0,deg+1,2) if i+j<=deg and i+j>=2]
def table(u,t):
    return np.array([lg(u,t)]+[mono(i,j,u,t) for i,j in B])  # nb x 9 x npts
def pts(nr,na,rm=0.999):
    r=rm*np.sin(np.linspace(0,np.pi/2,nr)); a=np.linspace(0,np.pi,na)
    R,A=np.meshgrid(r,a); return (R*np.cos(A)).ravel(),(R*np.sin(A)).ravel()
def rows(U,T,nth):
    tb=table(U,T); th=np.linspace(0,np.pi,nth,endpoint=False)
    c,s=np.cos(th),np.sin(th)
    H=tb[:,0,:,None]*c*c+2*tb[:,1,:,None]*c*s+tb[:,2,:,None]*s*s
    K=tb[:,3,:,None]*c**3+3*tb[:,4,:,None]*c*c*s+3*tb[:,5,:,None]*c*s*s+tb[:,6,:,None]*s**3
    n=len(tb); return H.reshape(n,-1).T,K.reshape(n,-1).T
def target(t0,kt,k,s):
    tb=table(np.array([0.]),np.array([t0]))[:,:,0]
    q=tb[:,7]/t0; qu=tb[:,8]/t0; qt=(tb[:,2]-q)/t0
    N=s*s*(tb[:,0]+2*kt*tb[:,1]+kt*kt*tb[:,2]+k*k*q)
    C=s**3*(tb[:,3]+3*kt*tb[:,4]+3*kt**2*tb[:,5]+kt**3*tb[:,6]+3*k*k*(qu+kt*qt))
    return N,C
def solve(H,K,t0,kt,k,s,iters=25,c0=None,verbose=False):
    n=H.shape[1]; N,C=target(t0,kt,k,s)
    c=np.zeros(n) if c0 is None else c0
    if c0 is None:
        c[0]=max(1.0,1/N[0])
    val=None
    sc=np.abs(K).max(0)+1
    for it in range(iters):
        h=np.maximum(H@c,1e-9)
        w=h**-1.5            # normalised rows:  +-K c <= 2 h^1.5+3 h^.5 (H c - h)
        rhs=-np.ones(len(h)); 
        L=3*h[:,None]**-1*H
        A1=(K*w[:,None]-L); A2=(-K*w[:,None]-L)
        # restrict to relevant rows
        A=np.vstack([A1,A2]); b=np.concatenate([rhs,rhs])
        act=A@c>-1-1.3 if it else np.ones(len(b),bool)
        act=np.ones(len(b),bool) if act.sum()<50 else act
        for rep in range(8):
            r=linprog(-C,A_ub=A[act],b_ub=b[act],A_eq=N[None],b_eq=[1.0],bounds=[(1,None)]+[(-1e5,1e5)]*(n-1),method='highs')
            if r.status!=0: return val,c
            viol=(A@r.x-b>1e-7)&~act
            if not viol.any(): break
            act|=viol
        c=r.x; v=-r.fun/2
        if verbose: print(it,v,act.sum(),flush=True)
        if val is not None and abs(v-val)<1e-5: val=v;break
        val=v
    return val,c
if __name__=="__main__":
    U,T=pts(16,21); H,K=rows(U,T,24); print(H.shape,flush=True)
    rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    best=0
    import time; t1=time.time()
    while time.time()-t1<float(sys.argv[3]) :
        t0=rng.uniform(.02,.7); kt=rng.choice([0,rng.normal()*.5]); k=np.exp(rng.normal()*.5+.3); s=np.exp(rng.uniform(-3,-.2))
        v,c=solve(H,K,t0,kt,k,s,iters=8)
        if v and v>best-.02:
            print(round(v,5),t0,kt,k,s,round(time.time()-t1),flush=True)
            if v>best: best=v; np.savez(f"best{deg}_{sys.argv[2]}.npz",c=c,p=[t0,kt,k,s],v=v)
