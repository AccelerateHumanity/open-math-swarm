# P=R+Q orthogonal projections killing 1; rho=diag R, theta=diag Q, pi=rho+theta/2; al=pi_i+pi_j-2P_ij; w=min(al,2-al)
# T : sum w^2 >= sum (dpi^2+th th)  (equivalent to N4) ; Z1: sum w z >= 1/2 sum(z^2+dpi^2+th th), z level function
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,s):
    X=X-X.mean(0);Qq,_=np.linalg.qr(X);n=len(X);Q=Qq[:,:s]@Qq[:,:s].T;R=Qq[:,s:]@Qq[:,s:].T
    P=Q+R;th=np.diag(Q);rh=np.diag(R);pi=rh+th/2;p=rh+th;k=X.shape[1];t=k-s
    al=pi[:,None]+pi[None]-2*P; w=np.minimum(abs(al),abs(2-al));of=1-np.eye(n)
    dp=pi[:,None]-pi[None];tt=np.outer(th,th);g=dp**2+tt
    N4=k*(t+1)-(np.maximum(al-1,0)*of).sum()
    T=(w*w*of).sum()-(g*of).sum()
    lo=np.maximum.outer(rh,rh);hi=np.minimum.outer(p,p)
    z=np.where(hi>lo,(th[:,None]+th[None])/2,abs(dp))
    z2=np.sqrt(g); z3=np.maximum(abs(dp),(th[:,None]+th[None])/2)
    f=lambda z:((w*z-(z*z+g)/2)*of).sum()
    return dict(T=T,chk=N4*4-T,z1=f(z),z2=f(z2),z3=f(z3))
X=rng.normal(size=(7,4));print(val(X,2))
for key in ['T','z1','z2','z3']:
    W={};T0=time.time()
    while time.time()-T0<float(sys.argv[2]):
        n=rng.integers(3,11);k=rng.integers(1,n);t=rng.integers(0,min(k,4)+1);s=k-t
        X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,s)[key];h=.3
        for it in range(800):
            Y=X+h*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,s)[key]
            if c<=b:X,b=Y,c
            else:h=max(h*.98,1e-4)
        if b<W.get((s,t),9):W[s,t]=b
    print(key,{(int(a),int(b)):round(float(v),4) for (a,b),v in sorted(W.items())},flush=True)
