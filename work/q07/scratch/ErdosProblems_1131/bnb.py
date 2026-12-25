# Branch and bound: I(x)=tr K(x)^{-1} >= 2 tr B - tr(B^2 K(x)) for every symmetric B. nodes cos(theta), endpoints fixed.
import numpy as np, sys, time
n=int(sys.argv[1]); thr=float(sys.argv[2]); star=np.array(eval(sys.argv[3])); r0=float(sys.argv[4]); d=n-2
mm=np.arange(n); wt=mm+.5
# Legendre in cos-multiples: P_m(cos t)=sum_k c[m,k] cos(k t)
from numpy.polynomial import legendre as Lg, chebyshev as Ch
c=np.zeros((n,n))
for m in range(n):
    q=Ch.poly2cheb(Lg.leg2poly([0]*m+[1])); c[m,:len(q)]=q
k=np.arange(n)
def P(t):  # t (...): returns values, first and second derivatives (...,n)
    a=t[...,None]*k; C=np.cos(a); S=np.sin(a)
    return C@c.T, -(S*k)@c.T, -(C*k*k)@c.T
def bound(lo,hi):
    N=len(lo); ce=(lo+hi)/2; r=(hi-lo)/2*(1+1e-12)+1e-15
    th=np.concatenate([np.zeros((N,1)),ce,np.full((N,1),np.pi)],1); R=np.concatenate([np.zeros((N,1)),r,np.zeros((N,1))],1)
    p0,p1,p2=P(th); T=lambda A,B:np.einsum('aim,ajm,m->aij',A,B,wt,optimize=True)
    K=T(p0,p0);K1=T(p1,p0);K2=T(p2,p0);K11=T(p1,p1)
    e0=mm*R[...,None];e1=mm**2*R[...,None];e2=mm**3*R[...,None]
    a0,a1,a2=abs(p0),abs(p1),abs(p2)
    # perturbation enclosures: |uv-(uv)_c| <= |u|dv+du|v|+du dv
    E2=T(e2,a0)+T(a2,e0)+T(e2,e0); E11=T(e1,a1)+T(a1,e1)+T(e1,e1)
    w,V=np.linalg.eigh(K); best=np.full(N,-np.inf); sc=np.zeros((N,n))
    for eps in (0,.03,.1,.3,1.):
        b=1/np.maximum(w+eps,1e-2); B=np.einsum('aim,am,ajm->aij',V,b,V,optimize=True); B=(B+B.transpose(0,2,1))/2
        C=B@B
        h0=2*np.einsum('aii->a',B)-np.einsum('aij,aij->a',C,K)
        g=2*np.einsum('aij,aij->ai',C,K1)
        H=2*(abs(C*K11)+abs(C)*E11)
        di=2*np.einsum('aij,aij->ai',C,K2)+2*np.einsum('aii,aii->ai',C,K11)
        de=2*np.einsum('aij,aij->ai',abs(C),E2)+2*np.einsum('aii,aii->ai',C,E11)
        idx=np.arange(n); H[:,idx,idx]=np.maximum(di+de,0)
        s=abs(g)*R+.5*np.einsum('aij,ai,aj->ai',H,R,R)
        v=h0-s.sum(1); u=v>best; best[u]=v[u]; sc[u]=s[u]
    return best,sc[:,1:-1]
lo=np.zeros((1,d));hi=np.full((1,d),np.pi)
st=[(lo,hi)];tot=0;done=0;t0=time.time();it=0;minr=9
while st:
    lo,hi=st.pop()
    if len(lo)>20000: st.append((lo[20000:],hi[20000:]));lo,hi=lo[:20000],hi[:20000]
    # drop boxes with no point theta1<=...<=thetad, reflected half, or inside the box around the minimizer
    keep=~(lo[:,:-1]>hi[:,1:]).any(1)
    keep&=~(lo.sum(1)>d*np.pi/2+1e-9)   # reflection theta_i -> pi - theta_{d+1-i}
    keep&=~((lo>=star-r0)&(hi<=star+r0)).all(1)
    lo,hi=lo[keep],hi[keep]
    if not len(lo): continue
    v,s=bound(lo,hi); tot+=len(lo); bad=~(v>thr+1e-7); lo,hi,s=lo[bad],hi[bad],s[bad]
    if len(lo):
        minr=min(minr,(hi-lo).min()); j=s.argmax(1); i=np.arange(len(lo)); m=(lo+hi)[i,j]/2
        h2=hi.copy();h2[i,j]=m;l2=lo.copy();l2[i,j]=m
        st.append((np.concatenate([lo,l2]),np.concatenate([h2,hi])))
    it+=1
    if it%100==0: print(it,tot,sum(len(x[0]) for x in st),minr,round(time.time()-t0),flush=True)
print('DONE all boxes excluded; boxes',tot,'min width',minr,'time',time.time()-t0)
