# I(theta)=tr K^{-1} is strictly convex on |theta-star|<=r0: midpoint-radius enclosure of the Hessian on a grid of subboxes (double precision + slack)
import sys, itertools, time
import numpy as np
from numpy.polynomial import legendre as Lg, chebyshev as Ch
n=int(sys.argv[1]); star=np.array(eval(sys.argv[2])); r0=float(sys.argv[3]); S=int(sys.argv[4]); d=n-2
mm=np.arange(n); wt=mm+.5; k=np.arange(n); c=np.zeros((n,n))
for m in range(n):
    q=Ch.poly2cheb(Lg.leg2poly([0]*m+[1])); c[m,:len(q)]=q
def P(t):
    a=t[...,None]*k; C=np.cos(a); s=np.sin(a); return C@c.T,-(s*k)@c.T,-(C*k*k)@c.T
T=lambda A,B:np.einsum('aim,ajm,m->aij',A,B,wt,optimize=True)
def hess(th,r):
    """midpoint and radius of the Hessian over the cube of half-width r about th"""
    N=len(th); Rr=np.zeros((N,n)); Rr[:,1:-1]=r*(1+1e-9)
    t=np.concatenate([np.zeros((N,1)),th,np.full((N,1),np.pi)],1); p0,p1,p2=P(t); a0,a1,a2=map(abs,(p0,p1,p2))
    # |P'|<=|P'(c)|+m^2 r, |P''(x)-P''(c)|<=m^3 r etc. (Bernstein)
    e2=mm**3*Rr[...,None]; e1=a2*Rr[...,None]+mm**3*Rr[...,None]**2/2; e0=a1*Rr[...,None]+mm**2*Rr[...,None]**2/2
    e=lambda a,da,b,db:T(da,b)+T(a,db)+T(da,db)+1e-11
    K,dK=T(p0,p0),e(a0,e0,a0,e0); K1,dK1=T(p1,p0),e(a1,e1,a0,e0); K2,dK2=T(p2,p0),e(a2,e2,a0,e0); K11,dK11=T(p1,p1),e(a1,e1,a1,e1)
    R=np.linalg.inv(K); A=abs(R); F=A@dK+1e-11; q=F.sum(2).max(1); assert q.max()<.9
    dR=F@A+(q*q/(1-q)*A.max((1,2)))[:,None,None]+1e-11
    mul=lambda X,dX,Y,dY:(X@Y,abs(X)@dY+dX@abs(Y)+dX@dY)
    RG=[]
    for i in range(1,n-1):
        G=np.zeros((N,n,n)); dG=np.zeros((N,n,n))
        G[:,i,:]+=K1[:,i,:];G[:,:,i]+=K1[:,i,:];dG[:,i,:]+=dK1[:,i,:];dG[:,:,i]+=dK1[:,i,:]
        RG.append(mul(R,dR,G,dG))
    R2,dR2=mul(R,dR,R,dR); H=np.zeros((N,d,d)); dH=np.zeros((N,d,d))
    for i in range(d):
        RGR=mul(*RG[i],R,dR)          # R G_i R
        for j in range(d):
            a,b=i+1,j+1
            # tr(R Gi R Gj R)+tr(R Gj R Gi R)=2 tr((R G_j)(R G_i R))
            M,dM=RG[j]; h=2*np.einsum('aij,aji->a',M,RGR[0])
            dh=2*(np.einsum('aij,aji->a',abs(M),RGR[1])+np.einsum('aij,aji->a',dM,abs(RGR[0])+RGR[1]))
            def sub(X,dX,Y,dY):
                return 2*X*Y,2*(abs(X)*dY+dX*abs(Y)+dX*dY)
            if i==j:
                for l in range(n):
                    u,du=sub(R2[:,a,l],dR2[:,a,l],K2[:,a,l],dK2[:,a,l]); h=h-u; dh=dh+du
            u,du=sub(R2[:,a,b],dR2[:,a,b],K11[:,a,b],dK11[:,a,b]); h=h-u; dh=dh+du
            H[:,i,j]=h; dH[:,i,j]=dh
    return H,dH
if __name__=='__main__':
    I=lambda t:np.trace(np.linalg.inv(T(*[P(np.concatenate([[0],t,[np.pi]])[None])[0]]*2)[0]))
    x=star+.01; H,_=hess(x[None],0.); h=1e-4; E=np.eye(d)*h
    FD=np.array([[(I(x+E[i]+E[j])-I(x+E[i]-E[j])-I(x-E[i]+E[j])+I(x-E[i]-E[j]))/4/h/h for j in range(d)] for i in range(d)])
    print('Hessian vs finite differences, max diff',abs(FD-H[0]).max(),'eig',np.linalg.eigvalsh(H[0]))
    g=(2*np.arange(S)+1)/S-1; mn=9;tot=0;t0=time.time(); it=itertools.product(g,repeat=d)
    while True:
        ch=np.array(list(itertools.islice(it,20000)))
        if not len(ch): break
        H,dH=hess(star+r0*ch,r0/S); m=np.linalg.eigvalsh((H+H.transpose(0,2,1))/2)[:,0]-np.maximum(dH.sum(2),dH.sum(1)).max(1)
        mn=min(mn,m.min()); tot+=len(ch)
    print('n',n,'r0',r0,'subboxes',tot,'certified min eigenvalue >=',mn,'time',round(time.time()-t0))
