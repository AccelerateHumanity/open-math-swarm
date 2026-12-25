# T maximal-volume simplex, points y_i in C with L_i(y_i)=-1 (all m_i=1), |minors(Y)|<=1 up to order vol.
# rho = size of the largest copy of -T in conv(T u Y).  Maximise n/rho over Y (upper bound for d(C,T)).
import numpy as np, sys, itertools
from scipy.optimize import linprog
n=int(sys.argv[1]); vol=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); N=n+1; T=int(sys.argv[4])
I0=np.eye(N)
def rho(Y):
    P=np.vstack([I0,Y]); K=2*N; nv=N+1+N*K; Ae=np.zeros((N*N+N,nv)); be=np.zeros(N*N+N); r=0
    for k in range(N):
        for j in range(N):   # sum_l w_kl P_lj = v_j - rho d_jk
            Ae[r,N+1+k*K:N+1+k*K+K]=P[:,j]; Ae[r,j]=-1; Ae[r,N]=float(j==k); r+=1
        Ae[r,N+1+k*K:N+1+k*K+K]=1; be[r]=1; r+=1
    c=np.zeros(nv); c[N]=-1
    R=linprog(c,A_eq=Ae,b_eq=be,bounds=[(None,None)]*N+[(0,None)]*(1+N*K),method='highs')
    return R.x[N]
subs={k:list(itertools.combinations(range(N),k)) for k in range(2,N+1)}
def feas(Y):
    if np.abs(Y).max()>1+1e-9: return False
    for k in range(2,min(vol,N)+1):
        S=np.array(subs[k]); M=Y[S[:,None,:,None],S[None,:,None,:]]
        if np.abs(np.linalg.det(M)).max()>1+1e-9: return False
    return True
def start(integer):
    while 1:
        Y=np.zeros((N,N))
        for i in range(N):
            o=[j for j in range(N) if j!=i]; Y[i,i]=-1
            if integer:
                while 1:
                    q=rng.integers(-1,2,size=n)
                    if q.sum()==2: break
            else: q=2*rng.dirichlet(np.ones(n))
            Y[i,o]=q
        if feas(Y): return Y
best=0
for t in range(T):
    Y=start(t%2==0); f=n/rho(Y); s=.3
    while s>1e-3:
        ok=0
        for _ in range(50):
            Z=Y.copy(); i=rng.integers(N); o=[j for j in range(N) if j!=i]
            d=rng.normal(size=n)*(rng.random(n)<.6); z=np.clip(Z[i,o]+s*d,-1,1)
            for _ in range(20):
                z=np.clip(z+(2-z.sum())/n,-1,1)
            if abs(z.sum()-2)>1e-9: continue
            Z[i,o]=z
            if not feas(Z): continue
            g=n/rho(Z)
            if g>f+1e-12: ok+=1; Y,f=Z,g
        if ok<3: s*=.5
    if f>best+1e-6: best=f; print(t,f); print(np.round(Y,3),flush=True)
