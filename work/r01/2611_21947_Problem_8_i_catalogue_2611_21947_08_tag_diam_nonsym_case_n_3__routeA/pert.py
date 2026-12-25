# near a symmetric polytope M: maximise slope (d-n)/eps over displacements of its vertices / added boundary points
import sys,time,itertools;from dt import *
nm=sys.argv[1];eps=float(sys.argv[2]);seed=int(sys.argv[3]);T=float(sys.argv[4]);extra=int(sys.argv[5])
rng=np.random.default_rng(seed);t0=time.time()
def cube(n):return np.array(list(itertools.product([-1,1],repeat=n)),float)
def cr(n):return np.concatenate([np.eye(n),-np.eye(n)])
def bip(P):return np.concatenate([np.c_[P,0*P[:,:1]],[[0]*P.shape[1]+[1],[0]*P.shape[1]+[-1]]])
def pr(P):return np.concatenate([np.c_[P,0*P[:,:1]+1],np.c_[P,0*P[:,:1]-1]])
hx=np.array([[np.cos(np.pi*k/3),np.sin(np.pi*k/3)] for k in range(6)])
M=dict(sq=cube(2),hex=hx,cube=cube(3),oct=cr(3),hexbi=bip(hx),hexpr=pr(hx),cubo=np.array([p for p in itertools.product([-1,0,1],repeat=3) if sum(map(abs,p))==2],float),c4=cube(4),cr4=cr(4),bc3=bip(cube(3)),po3=pr(cr(3)))[nm]
n=M.shape[1];_,F=hull(M)
def f(w,s=40):
    try:return (d(w,s,seed=int(rng.integers(1<<30)))-n)/eps
    except Exception:return -99
def bd(k):
    x=rng.normal(size=(k,n));return x/((x@F[:,:-1].T)/F[:,-1]).max(1)[:,None]
top=0
while time.time()-t0<T:
    W=np.concatenate([M,bd(extra)]) if extra else M
    x=rng.normal(size=W.shape);b=f(W+eps*x);s=.5;fail=0
    while s>1e-2 and time.time()-t0<T:
        u=x+s*rng.normal(size=x.shape)*(rng.random((len(x),1))<rng.choice([.2,.5,1]));u=np.clip(u,-3,3);v=f(W+eps*u)
        if v>b and (v:=min(v,f(W+eps*u,80)))>b:b,x=v,u;s*=1.3;fail=0
        else:
            fail+=1
            if fail%8==0:s*=.8
    b=f(W+eps*x,300)
    if b>top:top=b;print(nm,eps,extra,'slope',round(b,4),np.round(np.c_[W,x],3).tolist(),flush=True)
print(nm,extra,'done',top)
