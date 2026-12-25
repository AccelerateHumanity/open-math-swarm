"""Independent numerical/symbolic checks of the steps of solution.lean."""
import numpy as np, sympy as sp
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
# 1. symbolic identities
e,h,g,t,s,G=sp.symbols('e h g t s G')
tau=e*(h-g)/(2*(1+e))
print('ellipsoid identity',sp.simplify((1+e)*(t-tau)**2-t**2-(e*h*g+e**2*(h-g)**2/4/(1+e)-e*(h-t)*(t+g)))==0)
# s*h*(s*h-(1+s)G) <= (s*h-(1+s)G/2)^2, difference a square
print('square identity',sp.simplify((s*h-(1+s)*G/2)**2-s*h*(s*h-(1+s)*G)-((1+s)*G/2)**2)==0)
# 2. contact duality, Loewner width, inner ball
def lowner(V,tol=1e-9,it=200000):   # Khachiyan with away steps
    N,d=V.shape;Q=np.c_[V,np.ones(N)].T;u=np.ones(N)/N
    for _ in range(it):
        M=np.einsum('ij,ji->i',Q.T@np.linalg.inv(Q*u@Q.T),Q)
        j=M.argmax();up=M[j]-d-1
        act=np.where(u>1e-14)[0];i=act[M[act].argmin()];dn=d+1-M[i]
        if max(up,dn)<tol:break
        if up>=dn: st=up/((d+1)*(M[j]-1));u*=1-st;u[j]+=st
        else:
            st=min(dn/((d+1)*abs(M[i]-1)) if M[i]>1 else 1e9,u[i]/(1-u[i]));u*=1+st;u[i]-=st
    c=V.T@u;S=(V.T*u@V-np.outer(c,c))*d
    L=np.linalg.cholesky(np.linalg.inv(S)).T
    W=(V-c)@L.T;return W/np.linalg.norm(W,axis=1).max()
wd=[];wb=[];wh=[]
for trial in range(24):
    n=int(rng.integers(2,5));N=int(rng.integers(n+1,n+6))
    V=rng.normal(size=(N,n)); V=lowner(V)
    H=ConvexHull(V).equations;A=H[:,:-1];b=-H[:,-1]   # A y<=b, |A_i|=1
    # q=1/s: A(p+q(p-x))<=b; put P=(1+q)p, linear in (P,q)
    hm=(A@V.T).min(1)
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[A,-hm],b_ub=b,bounds=[(None,None)]*n+[(0,None)])
    q=r.x[-1];as_=1/q;p=r.x[:n]/(1+q)
    # dual: g_i affine >=0 on V, sum g_i=1, maximise sum g_i(x_i)
    m=n+1;X=np.c_[V,np.ones(N)];c=-X.reshape(-1)
    Aub=np.zeros((N*N,N*m))
    for i in range(N):Aub[i*N:(i+1)*N,i*m:(i+1)*m]=-X
    Aeq=np.hstack([np.eye(m)]*N);beq=np.r_[np.zeros(n),1]
    r2=linprog(c,A_ub=Aub,b_ub=np.zeros(N*N),A_eq=Aeq,b_eq=beq,bounds=(None,None))
    wd.append(abs(-r2.fun-(1+as_)))
    rho=(1+as_)/(2*as_)
    wb.append((b-A@(rho*p)).min()*np.sqrt(n*as_))
    U=np.r_[A,rng.normal(size=(20000,n))];U/=np.linalg.norm(U,axis=1)[:,None]
    T=U@V.T;wh.append((T.max(1)*-T.min(1)).min()*n)
print('max |dual-(1+s)|',max(wd));print('min n*h*g (>=1)',min(wh));print('min inradius*sqrt(ns) (>=1)',min(wb))
# 3. simplex_image: extreme admissible data; polytopes of all y=(g_l(y)), y>=0,sum<=1
worst=[9,9,9]
for _ in range(20000):
    k=int(rng.integers(1,25));c=rng.choice([1,.25,.05,.001]);ta=c/(4*k)
    B=ta*rng.integers(0,2,size=(k,k+1)).astype(float)
    for j in range(k): B[j,j+1]=0;B[j,j+1]=rng.choice([c,1-B[:,j+1].sum()])
    M=B[:,1:]-B[:,:1]
    Y=np.c_[np.zeros(k),np.eye(k)]     # vertices of {y>=0,sum<=1}: contains every possible value
    W=np.linalg.solve(M,Y-B[:,:1])
    worst[0]=min(worst[0],(W.min()+5/(k*c))*k*c);worst[1]=min(worst[1],(8/c-abs(W).sum(0).max())*c)
    worst[2]=min(worst[2],(13/c-(W+5/(k*c)).sum(0).max())*c)
print('step 5 slacks (>=0)',worst)
# 4. arithmetic of the counting step
import math
ok=True
for al in [1,.9,.7,.5]:
    c=al*al/4;k0=math.ceil(18/c**2)
    for k in [k0,k0+1,2*k0,10*k0]:
        n=k**4;ok&=2*c*n>=1 and (k+1)*(2*math.floor(4*k/c)+1)<=c*n
print('counting',ok)
