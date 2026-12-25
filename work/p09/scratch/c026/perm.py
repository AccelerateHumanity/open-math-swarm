# 2605.25274 Conj A.1: 3x3 Gaussian-integer B of simple type; exact perm(B x J_n) against the predicted dominant term
import numpy as np,random,time
from math import factorial,lgamma,log,pi
import cmath
rng=np.random.default_rng(11);random.seed(11);m=3;J=np.ones((3,3))/3
def crit(B):
    sols=[]
    for _ in range(150):
        v=(rng.normal(size=3)+1j*rng.normal(size=3))*np.exp(rng.normal());w=1/(B.T@v)
        w/=1;v0=None
        for it in range(80):
            # unknowns v,w ; F=v*(Bw)-1, w*(B^T v)-1 ; min-norm Newton (gauge freedom)
            Bw=B@w;Bv=B.T@v;F=np.r_[v*Bw-1,w*Bv-1]
            Jm=np.block([[np.diag(Bw),v[:,None]*B],[w[:,None]*B.T,np.diag(Bv)]])
            try:d=np.linalg.lstsq(Jm,-F,rcond=1e-11)[0]
            except Exception:break
            t=min(1,2*np.linalg.norm(np.r_[v,w])/(np.linalg.norm(d)+1e-30));v=v+t*d[:3];w=w+t*d[3:]
            if not np.all(np.isfinite(v)):break
            if np.linalg.norm(F)<1e-12:break
        else:continue
        if not np.all(np.isfinite(v)) or np.linalg.norm(F)>1e-10:continue
        Z=np.outer(v,w)
        if all(np.linalg.norm(Z-Y)>1e-6 for Y in sols):sols.append(Z)
    return sols
def coef(B,n):
    # exact coefficient of y1^n y2^n y3^n in prod_r (sum_s b_rs y_s)^n, Gaussian ints
    f=[factorial(i) for i in range(n+1)]
    P=[]
    for r in range(3):
        pw=[[(1,0)] for _ in range(3)]
        for s in range(3):
            a,b=int(B[r,s].real),int(B[r,s].imag)
            for _ in range(n):x,y=pw[s][-1];pw[s].append((x*a-y*b,x*b+y*a))
        D={}
        for i in range(n+1):
            for j in range(n+1-i):
                c=f[n]//(f[i]*f[j]*f[n-i-j]);g=(c,0)
                for q in (pw[0][i],pw[1][j],pw[2][n-i-j]):g=(g[0]*q[0]-g[1]*q[1],g[0]*q[1]+g[1]*q[0])
                D[i,j]=g
        P.append(D)
    re=im=0
    for (i,j),(a,b) in P[0].items():
        for (k,l),(c,d) in P[1].items():
            u,v=n-i-k,n-j-l
            if u>=0 and v>=0 and u+v<=n:
                e,g=P[2][u,v];x=a*c-b*d;y=a*d+b*c;re+=x*e-y*g;im+=x*g+y*e
    return re,im
def big(z): # log of gaussian integer
    re,im=z;s=max(abs(re),abs(im)).bit_length()-60;s=max(s,0)
    return cmath.log(complex(re>>s,im>>s))+s*log(2) if (re or im) else -1e9
t0=time.time();cnt=0;tot=0
while time.time()-t0<330:
    B=rng.integers(-4,5,(3,3))+1j*rng.integers(-4,5,(3,3));tot+=1
    if np.any(B==0):continue
    S=crit(B)
    if len(S)<6:continue
    W=[1/(Z[0,0]*Z[1,1]*Z[2,2]) for Z in S];o=np.argsort([-abs(x) for x in W])
    if abs(W[o[1]])>0.75*abs(W[o[0]]):continue
    T=B*S[o[0]];R=np.block([[np.eye(3)+J/2,T-J/2],[T.T-J/2,np.eye(3)+J/2]])
    if np.linalg.eigvalsh(R.real+0.0).min()<=1e-3:continue
    cnt+=1;out=[]
    lam=np.linalg.eigvals(R)
    for n in (8,14):
        l=big(coef(B,n))+3*lgamma(n+1)-lgamma(3*n+1)
        p=0.5*log(2)-3*n*log(3)+n*cmath.log(W[o[0]])-sum(0.5*cmath.log(x) for x in lam)
        out.append(cmath.exp(l-p))
    if max(abs(z-1) for z in out)>0.3:print('CHECK',B.tolist(),[abs(x) for x in np.array(W)[o]],out,len(S),flush=True)
print('tested simple type',cnt,'of',tot)
