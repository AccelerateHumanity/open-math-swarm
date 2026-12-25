import numpy as np, sys, itertools
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation as R
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
def numjac(f,x,h=1e-6):
    f0=f(x); J=np.empty((len(f0),len(x)))
    for i in range(len(x)):
        y=x.copy(); y[i]+=h; z=x.copy(); z[i]-=h; J[:,i]=(f(y)-f(z))/(2*h)
    return J
def solve(obj,gobj,g,x0,it=200):
    try:
        o=minimize(obj,x0,jac=gobj,constraints=[dict(type='ineq',fun=g,jac=lambda x:numjac(g,x))],method='SLSQP',options=dict(maxiter=it,ftol=1e-11))
        return (o.fun,o.x) if g(o.x).min()>-1e-7 else (99,None)
    except Exception: return (99,None)
def bary(V):
    n=V.shape[1]; B=np.linalg.inv(np.hstack([np.ones((n+1,1)),V])); return B[1:].T
S=np.array(list(itertools.product((1,-1),repeat=3)),float)
def P30(V,starts=60):
    # orthoplex half axes 1/s_i (outer, L=1): vars rot3,logr3,t3,m4 ; min sum m
    u=bary(V)
    def g(x):
        U=R.from_rotvec(x[:3]).as_matrix(); r=np.exp(x[3:6]); m=x[9:13]
        a=u@U.T*r; p=(V@U.T-x[6:9])/r
        return np.r_[(m[:,None]-a).ravel(),(m[:,None]+a).ravel(),(1-p@S.T).ravel()]
    ob=lambda x:x[9:13].sum(); go=np.r_[np.zeros(9),np.ones(4)]
    vals=[]
    for _ in range(starts):
        x=np.r_[rng.normal(size=3)*1.5,rng.normal(size=3)*.7+np.log(np.abs(V).max()*2),V.mean(0),np.zeros(4)]
        U=R.from_rotvec(x[:3]).as_matrix(); x[9:13]=np.abs(u@U.T*np.exp(x[3:6])).max(1)
        vals.append(solve(ob,lambda x:go,g,x)[0])
    return min(vals)
if sys.argv[1]=='30':
    T=[[[-4,0,0],[4,0,0],[2,1,0],[-2,-1,1]],[[-4,0,0],[4,0,0],[1,2,1],[-1,-2,1]],[[-4,0,0],[4,0,0],[2,2,1],[-2,-2,1]],[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]]
    for V in T: print('P30',V,P30(np.array(V,float)),flush=True)
    for _ in range(8): print('rand',P30(rng.normal(size=(4,3))),flush=True)
if sys.argv[1]=='28':
    n=int(sys.argv[3]); C=np.array(list(itertools.product((0,1),repeat=n)),float); s=2*C-1; N=2**n
    # pts P[i,0/1] ; a[v]>=0 sum 1 ; s*a.(p-v)<=0 ; width_i = P[i,1,i]-P[i,0,i]
    k=2*n*n
    def split(x): return x[:k].reshape(n,2,n),x[k:].reshape(N,n)
    def ob(x):
        P,_=split(x); w=np.array([P[i,1,i]-P[i,0,i] for i in range(n)]); return (1/w).sum()
    def go(x):
        P,_=split(x); G=np.zeros((n,2,n))
        for i in range(n):
            w=P[i,1,i]-P[i,0,i]; G[i,1,i]=-1/w**2; G[i,0,i]=1/w**2
        return np.r_[G.ravel(),np.zeros(N*n)]
    def g(x):
        P,a=split(x); Q=P.reshape(-1,n); b=a*s
        return np.r_[((b*C).sum(1)[:,None]-b@Q.T).ravel(),[P[i,1,i]-P[i,0,i]-1 for i in range(n)]]
    def jg(x):
        P,a=split(x); Q=P.reshape(-1,n); b=a*s; M=2*n
        J=np.zeros((N*M+n,len(x)))
        for v in range(N):
            for q in range(M):
                J[v*M+q,q*n:q*n+n]=-b[v]; J[v*M+q,k+v*n:k+v*n+n]=s[v]*(C[v]-Q[q])
        for i in range(n):
            J[N*M+i,i*2*n+n+i]=1; J[N*M+i,i*2*n+i]=-1
        return J
    A=np.zeros((N,k+N*n))
    for v in range(N): A[v,k+v*n:k+v*n+n]=1
    best=9
    for tr in range(int(sys.argv[4])):
        a=rng.dirichlet(np.ones(n)*rng.choice([.3,1,3]),size=N); P=.5+rng.normal(size=(n,2,n))*.3
        for i in range(n): P[i,1,i]=1.2;P[i,0,i]=-.2
        x0=np.r_[P.ravel(),a.ravel()]
        o=minimize(ob,x0,jac=go,bounds=[(-50,50)]*k+[(0,1)]*(N*n),constraints=[dict(type='ineq',fun=g,jac=jg),dict(type='eq',fun=lambda x:A@x-1,jac=lambda x:A)],method='SLSQP',options=dict(maxiter=300,ftol=1e-10))
        if g(o.x).min()>-1e-7 and abs(A@o.x-1).max()<1e-7 and o.fun<best-1e-6:
            best=o.fun; print(n,tr,best,flush=True); xb=o.x
    P,a=split(xb); print(np.round(P,3)); print(np.round(a,3))
if sys.argv[1]=='sym':
    # d_ctr(T,M), M=conv(+-pk) in R^3. T=A^{-1}: vars W 4x3 vertices (sum 0), M subset T, T subset L M.
    def dctr(p,starts=40):
        from scipy.spatial import ConvexHull
        Q=np.vstack([p,-p]); H=np.unique(np.round(-ConvexHull(Q).equations[:,:3]/ConvexHull(Q).equations[:,3:],9),axis=0)
        # vars: y (4x3 functionals), c: T={c_j+y_j.x>=0}, sum c=1,sum y=0 ; vertices from inverse
        def g(x):
            Y=np.vstack([x[:9].reshape(3,3),-x[:9].reshape(3,3).sum(0)]); c=np.r_[x[9:12],1-x[9:12].sum()]
            B=np.hstack([c[:,None],Y]); V=np.linalg.inv(B.T)[:,1:] if abs(np.linalg.det(B))>1e-9 else np.ones((4,3))*1e3
            return np.r_[(c[:,None]-Y@Q.T).ravel(),(x[12]-V@H.T).ravel()]
        go=np.r_[np.zeros(12),1]
        vs=[]
        for _ in range(starts):
            V=rng.normal(size=(4,3)); V-=V.mean(0); y=bary(V); y/=(4*np.abs(y@p.T).max())*1.01
            c=np.ones(4)/4; B=np.hstack([c[:,None],y]); VV=np.linalg.inv(B.T)[:,1:]
            x=np.r_[y[:3].ravel(),c[:3],(VV@H.T).max()+.01]
            r=solve(lambda x:x[12],lambda x:go,g,x,300); vs.append(r[0])
        vs.sort(); return vs[0],vs[1],vs[3],len(H)
    def run(name,p): print(name,dctr(np.array(p,float)),flush=True)
    run('cube',[[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1]])
    run('octa',np.eye(3))
    a=(1+5**.5)/2; run('icosa',[[0,1,a],[0,1,-a],[1,a,0],[1,-a,0],[a,0,1],[a,0,-1]])
    for k in (4,4,4,4,5,5,5,6,6,8): run('rand%d'%k,rng.normal(size=(k,3)))
    for k in (4,5): run('int%d'%k,rng.integers(-2,3,size=(k,3)))
