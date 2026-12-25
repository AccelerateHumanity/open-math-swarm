"""Local test of Step 3 of the write-up, n=3,4,5, for a random symmetric smooth body M (h=|v|+sum c_k (a_k.v)^4/|v|^3).
Finds critical simplices x_i = grad h(nu_i) (maxima AND saddles of the volume) by Newton's method, builds beta, gamma,
sets K_eps locally (h+eps*<gamma_i,.> near +-nu_i), then minimises F=sum h_eps(-nu_i) near +S and near -S and compares
(F-n)/eps^2 with the claimed lower bound 2*sum_ij<nu_i,beta_j><nu_j,beta_i>."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def nus(x):
    m,n=x.shape; return np.linalg.inv(np.hstack([x,np.ones((m,1))])).T[:, :n]
def body(n):
    A=rng.normal(size=(6,n)); A/=np.linalg.norm(A,axis=1)[:,None]; c=rng.uniform(-.1,.1,6)
    def h(v): r=np.linalg.norm(v); return r+c@(A@v)**4/r**3
    def dh(v): r=np.linalg.norm(v); s=A@v; return v/r+(4*c*s**3)@A/r**3-3*(c@s**4)*v/r**5
    def Hh(v):
        e=1e-5; return np.array([(dh(v+e*d)-dh(v-e*d))/(2*e) for d in np.eye(n)])
    return h,dh,Hh
def data(x,Hh):
    m,n=x.shape; nu=nus(x); N=np.zeros((m*n,m*n)); H=N.copy()
    for i in range(m):
        H[i*n:i*n+n,i*n:i*n+n]=Hh(nu[i])
        for j in range(m): N[i*n:i*n+n,j*n:j*n+n]=-np.outer(nu[j],nu[i])
    return nu,N,H
for n in (3,4,5):
    m=n+1; h,dh,Hh=body(n); found=[]
    for trial in range(400):
        x=np.linalg.svd(np.eye(m)-1/m)[0][:, :n]; x=x/np.linalg.norm(x,axis=1)[:,None]@np.linalg.qr(rng.normal(size=(n,n)))[0]
        for it in range(60):
            nu,N,H=data(x,Hh); r=(x-np.array([dh(v) for v in nu])).ravel()
            st=np.linalg.lstsq(np.eye(m*n)-H@N,r,rcond=None)[0]; st*=min(1,.3/np.linalg.norm(st)); x=x-st.reshape(m,n)
            if np.linalg.norm(r)<1e-11: break
        else: continue
        vol=abs(np.linalg.det(x[1:]-x[0]))
        if any(abs(vol-f)<1e-8 for f,_ in found): continue
        found.append((vol,x))
        if len(found)==4: break
    for vol,x in found:
        nu,N,H=data(x,Hh); B=np.eye(m*n)-H@N
        a=np.zeros((m,m)); 
        for i,s in zip(range(4),(1,-1,1,-1)): j=(i+1)%4; a[i,j]=a[j,i]=s
        beta=np.linalg.lstsq(nu,a,rcond=None)[0].T   # <nu_i,beta_j>=a_ij
        assert abs(nu@beta.T-a).max()<1e-9
        b=beta.ravel()*.3; gam=(b-H@N@b).reshape(m,n); C=-2*b@N@b
        # signature of B on the tangent spaces: number of negative eigenvalues of N relative to H^-1 above 1
        ev=np.sort(np.linalg.eigvals(H@N).real)[::-1]; idx=(ev>1).sum()
        out=[]
        for sg in (1,-1):
            for eps in (1e-3,1e-4,2e-5):
                def F(z):
                    u=z.reshape(m,n); X=np.array([dh(u[i])+eps*gam[i] for i in range(m)])
                    try: V=nus(X)
                    except np.linalg.LinAlgError: return 9e9
                    # h_eps(-V_i)=h(V_i)-eps<gam_i,V_i>
                    return sum(h(V[i])-eps*gam[i]@V[i] for i in range(m))
                r=minimize(F,sg*nu.ravel()/np.linalg.norm(nu[0]),method='BFGS',options={'gtol':1e-10})
                # stationary value: critical simplices of M that are saddles need a local constrained search
                out.append((round(float((r.fun-n)/eps**2),3),round(float(np.linalg.norm(nus(np.array([dh(q) for q in r.x.reshape(m,n)]))-sg*nu)/eps),1)))
        print(f'n={n} vol={vol:.5f} saddle-index={idx} cond(B)={np.linalg.cond(B):.1f} bound={C:.4f}  +S {out[:3]}  -S {out[3:]}')
