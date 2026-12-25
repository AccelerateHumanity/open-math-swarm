"""Independent numerical checks for the proof of radius(M^n) < sqrt(n).
(1) identities/inequalities used in the steps, on random data;
(2) n=2 end to end: K_eps = conv(B u (1+eps)C), estimated distance to random symmetric polygons.
A numerical sanity check, not part of the proof."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
# --- (1a) |w|^2 bound, w = T^{-T}u, T=I+tA ; |Tx|^2 bound
bad=0
for _ in range(20000):
    n=rng.integers(2,7); A=rng.normal(size=(n,n)); a=np.linalg.norm(A,2); t=rng.uniform(0,.5)/a
    T=np.eye(n)+t*A; u=rng.normal(size=n); u*=rng.uniform()**.3/np.linalg.norm(u)
    w=np.linalg.solve(T.T,u)
    bad+= w@w > u@u-2*t*(u@A@u)+8*t*t*a*a+1e-10
    bad+= (T@u)@(T@u) > u@u+2*t*(u@A@u)+t*t*a*a+1e-10
print("perturbation bound violations",bad)
# --- (1b) Loewner step: determinant >1 with the Lean choice of delta
bad=0
for _ in range(20000):
    n=int(rng.integers(1,9)); k=n*(1+rng.exponential()); d=(k-n)/(k*n)
    bad+= not (0<d<1 and (1+d*(k-1))*(1-d)**(n-1)>1)
print("determinant violations",bad)
# --- (1c) rigidity on the known good pairs (basis, cube vertices), n=2..6, after random rotations
for n in range(2,7):
    Q=np.linalg.qr(rng.normal(size=(n,n)))[0]
    X=Q.T; V=np.array(np.meshgrid(*[[-1,1]]*n)).reshape(n,-1).T/np.sqrt(n)@Q.T
    G1=X.T@X/n; G2=V.T@V/len(V)
    print(n,"hulls meet at I/n:",np.allclose(G1,np.eye(n)/n) and np.allclose(G2,np.eye(n)/n),
          "all <x,t>^2=1/n:",np.allclose((X@V.T)**2,1/n))
# --- (2) n=2. A good pair is (within +-) an orthonormal basis and the basis turned by 45 degrees,
# so W = {e1,e2}; caps |<w,y>| >= m, with 1/sqrt2 < m < 1.
th=np.linspace(0,np.pi,721)[:-1]; U=np.c_[np.cos(th),np.sin(th)]
m=0.9   # angular gap from caps to the diagonals 19.2 deg: need (1+eps)cos(19.2deg)<=1, eps<=0.058
capang=th[(np.abs(np.cos(th))>=m)|(np.abs(np.sin(th))>=m)]
Cpts=np.c_[np.cos(capang),np.sin(capang)]
def Kpts(e): return np.r_[U,(1+e)*Cpts]           # +- understood
def dist(K,P):
    """min over linear T of the ratio, L = conv(+-P). gauge via facets."""
    P=np.asarray(P)
    from scipy.spatial import ConvexHull
    h=ConvexHull(np.r_[P,-P]); N=h.equations[:,:2]/(-h.equations[:,2:3])  # L={N x<=1}
    hk=ConvexHull(np.r_[K,-K]); NK=hk.equations[:,:2]/(-hk.equations[:,2:3])
    def f(x):
        T=x.reshape(2,2)
        if abs(np.linalg.det(T))<1e-6: return 1e3
        r1=np.max(NK@T@P.T)                 # T L in r1 K
        r2=np.max(N@np.linalg.solve(T,K.T)) # K in r2 T L
        return r1*r2
    best=9
    # Loewner position of L (minimal ellipsoid by Khachiyan iteration), then all rotations, then local search
    p=np.ones(len(P))/len(P)
    for _ in range(20000):
        g=np.einsum("ij,jk,ik->i",P,np.linalg.inv(P.T@(P*p[:,None])),P); p=p*g/2
    E=np.linalg.cholesky(np.linalg.inv(P.T@(P*p[:,None]))/2).T   # |E x|<=1 on P
    rots=[np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]])@E for a in np.arange(0,np.pi,np.pi/360)]
    rots.sort(key=lambda T:f(T.ravel()))
    best=f(rots[0].ravel())
    for T in rots[:3]:
        best=min(best,minimize(f,T.ravel(),method="Nelder-Mead",options=dict(maxiter=800)).fun)
    return best
tests=[("square",[[1,0],[0,1]]),("hexagon",[[np.cos(a),np.sin(a)] for a in (0,np.pi/3,2*np.pi/3)]),
       ("octagon",[[np.cos(a),np.sin(a)] for a in np.arange(4)*np.pi/4]),("disc",U[::24])]
for i in range(60): tests.append((f"random{i}",rng.normal(size=(rng.integers(2,6),2))))
for e in (0.0,0.01,0.03,0.05):
    r=[(dist(Kpts(e),P),nm) for nm,P in tests]
    print("eps",e,"max distance over tests",max(r),"sqrt2/(1+eps)",2**.5/(1+e))
    print("   ",[(nm,round(v,4)) for v,nm in r[:4]])
