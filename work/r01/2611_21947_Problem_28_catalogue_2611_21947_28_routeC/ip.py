# original problem, polar/bilinear form, IPOPT: min sum 2/(a_i+b_i) s.t. lam_v.(v*y)<=1 for the 2n points y
import casadi as ca,numpy as np,sys,itertools,time
from scipy.optimize import linprog
n=int(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));T=float(sys.argv[3])
V=np.array(list(itertools.product([1,-1],repeat=n)));N=2**n
L=ca.MX.sym('L',N,n);Y=ca.MX.sym('Y',n,2*n) # col 2i: max pt, 2i+1: min pt
W=ca.vertcat(*[Y[i,2*i]-Y[i,2*i+1] for i in range(n)])
obj=ca.sum1(2/W)
con=ca.mtimes(L*ca.DM(V),Y)
g=ca.vertcat(ca.reshape(con,-1,1),ca.sum2(L),ca.vertcat(*[Y[i,2*i] for i in range(n)]),ca.vertcat(*[-Y[i,2*i+1] for i in range(n)]))
m=N*2*n
S=ca.nlpsol('S','ipopt',dict(x=ca.vertcat(ca.reshape(L,-1,1),ca.reshape(Y,-1,1)),f=obj,g=g),{'ipopt.print_level':0,'print_time':0,'ipopt.max_iter':600,'ipopt.tol':1e-9,'ipopt.sb':'yes'})
def exact(Lv): # exact LP value for given lambdas
    Lv=np.maximum(Lv,0);Lv/=Lv.sum(1)[:,None];A=Lv*V;s=0
    for i in range(n):
        c=np.zeros(n);c[i]=1
        r1=linprog(-c,A_ub=A,b_ub=np.ones(N),bounds=[(None,None)]*n);r2=linprog(c,A_ub=A,b_ub=np.ones(N),bounds=[(None,None)]*n)
        if r1.status==3 or r2.status==3: continue
        s+=2/(-r1.fun-r2.fun)
    return s
best=9;vals=[];wm=[];t0=time.time()
while time.time()-t0<T:
    L0=rng.dirichlet(np.ones(n)*rng.choice([.15,.5,2]),size=N)
    Y0=np.zeros((n,2*n))+rng.normal(size=(n,2*n))*rng.choice([.1,1,3])
    for i in range(n):Y0[i,2*i]=1+rng.exponential();Y0[i,2*i+1]=-1-rng.exponential()
    r=S(x0=np.concatenate([L0.T.reshape(-1),Y0.T.reshape(-1)]),lbx=np.concatenate([np.zeros(N*n),-1e3*np.ones(2*n*n)]),ubx=np.concatenate([np.ones(N*n),1e3*np.ones(2*n*n)]),lbg=np.concatenate([-1e9*np.ones(m),np.ones(N),np.ones(2*n)]),ubg=np.concatenate([np.ones(m),np.ones(N),1e9*np.ones(2*n)]))
    x=np.array(r['x']).ravel();Lv=x[:N*n].reshape(n,N).T;v=exact(Lv);vals.append(v)
    Yv=x[N*n:].reshape(2*n,n);wm.append(max(Yv[2*i,i]-Yv[2*i+1,i] for i in range(n)))
    if v<best-1e-12:best=v;np.save(f'/root/lab/tmp/p28_{n}.npy',x)
vals=np.array(vals);print(n,'runs',len(vals),'min %.10f'%vals.min(),'<1-1e-6:',(vals<1-1e-6).sum(),'at 1 (1e-5):',(abs(vals-1)<1e-5).sum(),'max width<100 at min:',sum((abs(vals-1)<1e-5)&(np.array(wm)<100)),'q',np.quantile(vals,[.1,.5,.9]).round(4))
